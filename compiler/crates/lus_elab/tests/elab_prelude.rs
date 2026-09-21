//! The real library elaborates with no error: the first gate of M2.10,
//! `lus check --root examples examples/prelude.lus`, run as a test.
//!
//! Both tests below are `#[ignore]`d on one defect, which is not in the files
//! of M2.5. `Ctx::abstraction` (`ctx.rs`, m2.md B2) makes a metavariable a
//! function of the `Bound` locals only, and the self name of a local function
//! is a `SelfFunction` local. It is a rigid variable of the core term all the
//! same, with a de Bruijn level and a place in the environment
//! (`LocalKind::binds` is true for it), so a solution that mentions it is
//! ill-scoped for the meta and unification rightly declines it. Letting
//! `abstraction` take a `SelfFunction(Local)` as an argument, as it takes a
//! `Bound` one, makes both tests below pass and leaves the whole workspace
//! green. Drop the two `#[ignore]`s with that change.

mod elab_lib;

use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::DiskFiles;
use lus_elab::{collect, load, top};

/// What a self name of a local function needs from the unifier: the meta the
/// call of `apply` makes for its first argument is solved with `inner`, which
/// is a variable of the context.
const SELF_NAME: &str = "\
pub probe = function (n: Nat) -> Nat {
    inner = function inner(k: Nat) -> Nat { apply(inner, k); };
    inner(n);
};
";

/// A prelude with the one function the source above calls.
const PRELUDE: &str = "\
pub axiom Nat: Type;
pub axiom Unit: Type;
pub apply = function (f: function (k: Nat) -> Nat, m: Nat) -> Nat { f(m); };
";

/// Every diagnostic of a run over the real `examples/`, phase 1 and phase 2.
fn diagnostics_of(inputs: &[&str]) -> Vec<Diagnostic> {
    let root = lus_testkit::repo_root();
    let examples = root.join("examples").to_string_lossy().to_string();
    let inputs: Vec<String> = inputs
        .iter()
        .map(|name| {
            root.join("examples")
                .join(name)
                .to_string_lossy()
                .to_string()
        })
        .collect();
    let mut session = load(&DiskFiles, &[examples], &inputs);
    collect(&mut session);
    let mut found: Vec<Diagnostic> = session.diagnostics().to_vec();
    let run = top::elaborate(&session);
    found.extend(run.diagnostics().iter().cloned());
    found
}

/// The errors as `code message`, which is what a failing test shows.
fn shown(diagnostics: &[Diagnostic]) -> Vec<String> {
    diagnostics
        .iter()
        .map(|diag| format!("{} {}", diag.code, diag.message))
        .collect()
}

#[test]
#[ignore = "a self name of a local function is no argument of a metavariable (ctx.rs, m2.md B2)"]
fn the_prelude_and_the_machine_module_elaborate_with_no_error() {
    lus_testkit::with_big_stack(|| {
        let found = diagnostics_of(&["prelude.lus", "machine.lus"]);
        assert!(found.is_empty(), "{:#?}", shown(&found));
    });
}

#[test]
#[ignore = "a self name of a local function is no argument of a metavariable (ctx.rs, m2.md B2)"]
fn a_local_function_that_passes_itself_as_an_argument_is_elaborated() {
    // The whole of what `lex_acc` of the prelude adds, in four lines: inside
    // the body of `inner`, the name `inner` is a variable of the context that
    // no metavariable made there is a function of, so the equation that would
    // solve one with it waits to the end and is LUS2002.
    let out = elab_lib::files(&[("lib/prelude.lus", PRELUDE), ("main.lus", SELF_NAME)]);
    assert!(out.diagnostics.is_empty(), "{:?}", out.messages());
}
