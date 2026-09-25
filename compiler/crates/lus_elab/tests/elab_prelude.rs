//! The real library elaborates with no error,
//! `lus check --root std std/prelude.lus`, run as a test.
//!
//! The second test is the defect the prelude showed first: a metavariable
//! has to be a function of the self name of a local function too, since a
//! solution may mention it.

mod elab_lib;

use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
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

/// Every diagnostic of a run over the real `std/`, phase 1 and phase 2.
fn diagnostics_of(inputs: &[&str]) -> Vec<Diagnostic> {
    let root = lus_testkit::repo_root();
    let library = root.join("std").to_string_lossy().to_string();
    let inputs: Vec<String> = inputs
        .iter()
        .map(|name| root.join("std").join(name).to_string_lossy().to_string())
        .collect();
    let mut session = load(&DiskFiles, &[("std".to_string(), library)], &inputs);
    collect(&mut session);
    let mut found: Vec<Diagnostic> = session.diagnostics().to_vec();
    let run = top::elaborate(&session);
    found.extend(run.diagnostics().iter().cloned());
    found
}

/// The disk with one file that is not on it. A test that needs the real
/// `std/` and a source of its own puts that source beside them, so the
/// silent `import prelude` finds `std/prelude.lus` and nothing of
/// `std/` is written to.
struct WithSource {
    /// Where the file of the test stands, under the directory of the roots.
    path: String,
    /// What it holds.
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

/// Every diagnostic of a run over the real `std/` and one source of the
/// test, which is the only input.
fn diagnostics_of_source(text: &str) -> Vec<Diagnostic> {
    let root = lus_testkit::repo_root();
    let library = root.join("std").to_string_lossy().to_string();
    let path = format!("{library}/one_source_of_a_test.lus");
    let files = WithSource {
        path: path.clone(),
        text: text.to_string(),
    };
    let mut session = load(&files, &[("std".to_string(), library)], &[path]);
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

/// The names the checker knows by name (`lang.md` 2.11) are found in the
/// real library: what an operator, a `decreases` and a string literal stand
/// for, each set when its module defines it.
#[test]
#[ignore = "LATER: E2"]
fn the_names_the_checker_knows_are_found_in_the_library() {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let inputs: Vec<String> = ["prelude.lus", "machine.lus", "effects.lus", "memory.lus"]
            .iter()
            .map(|name| format!("{library}/{name}"))
            .collect();
        let mut session = load(&DiskFiles, &[("std".to_string(), library)], &inputs);
        collect(&mut session);
        let run = top::elaborate(&session);
        let builtins = *run.ctx().cx().signature().builtins();
        let set = [
            ("Acc", builtins.acc_type.is_some()),
            ("acc", builtins.acc.is_some()),
            ("wf_nat", builtins.wf_nat.is_some()),
            ("wf_lex", builtins.wf_lex.is_some()),
            ("Lex", builtins.lex.is_some()),
            ("Lt", builtins.lt.is_some()),
            ("add_u64", builtins.add_u64.is_some()),
            ("sub_u64", builtins.sub_u64.is_some()),
            ("half_u64", builtins.half_u64.is_some()),
            ("lt_u64", builtins.lt_u64.is_some()),
            ("eq_u64", builtins.eq_u64.is_some()),
            ("Str", builtins.str_type.is_some()),
            ("World", builtins.host.is_some()),
            ("sym", builtins.sym.is_some()),
            ("trans", builtins.trans.is_some()),
            ("cong", builtins.cong.is_some()),
            ("cast", builtins.cast.is_some()),
            ("nat_inj", builtins.nat_inj.is_some()),
            ("Ptr", builtins.ptr.is_some()),
            ("CellPerm", builtins.cell_perm.is_some()),
            ("CellState", builtins.cell_state.is_some()),
            ("uninit", builtins.uninit.is_some()),
            ("init", builtins.init.is_some()),
            ("ArrayPerm", builtins.array_perm.is_some()),
        ];
        let missing: Vec<&str> = set
            .iter()
            .filter(|(_, found)| !found)
            .map(|(name, _)| *name)
            .collect();
        assert!(missing.is_empty(), "not found in the library: {missing:?}");
    });
}

#[test]
#[ignore = "LATER: E2"]
fn the_prelude_and_the_machine_module_elaborate_with_no_error() {
    lus_testkit::with_big_stack(|| {
        let found = diagnostics_of(&["prelude.lus", "machine.lus"]);
        assert!(found.is_empty(), "{:#?}", shown(&found));
    });
}

/// What `vec.lus` showed: the result type is unified first (`lang.md` 2.3),
/// so `append(left, take(?m, left))` meets `append(left, take(a, left))` with
/// `?m` unsolved. Both sides unfold to the `match left` of `append`; comparing
/// its branches met the same two calls under a fresh variable, for ever. Two
/// stuck `match`es of one `MatchId` are compared by their environments alone,
/// so the answer is `Stuck`, the equation waits, and the argument `eq` solves
/// `?m`.
const STUCK_ON_A_VARIABLE: &str = "\
diverges = function (T: Type, left: List(T), a: Nat, b: Nat, eq: Eq(Nat, a, b))
    -> Eq(List(T), append(left, take(a, left)), append(left, take(b, left))) {
    cong(eq, f: function (n) { append(left, take(n, left)); });
};
";

#[test]
#[ignore = "LATER: E2"]
fn a_call_stuck_on_a_variable_with_an_unknown_in_it_ends() {
    lus_testkit::with_big_stack(|| {
        let found = diagnostics_of_source(STUCK_ON_A_VARIABLE);
        assert!(found.is_empty(), "{:#?}", shown(&found));
    });
}

#[test]
#[ignore = "LATER: E2"]
fn a_local_function_that_passes_itself_as_an_argument_is_elaborated() {
    // The whole of what `lex_acc` of the prelude adds, in four lines: inside
    // the body of `inner`, the name `inner` is a variable of the context that
    // no metavariable made there is a function of, so the equation that would
    // solve one with it waits to the end and is LUS2002.
    let out = elab_lib::files(&[("lib/prelude.lus", PRELUDE), ("main.lus", SELF_NAME)]);
    assert!(out.diagnostics.is_empty(), "{:?}", out.messages());
}

/// The shape of `vec.lus:294`: three arguments by name, and the one that
/// types `item` comes after it. `none` is a constructor, so it can only be
/// read once `T` is known, and the order the writer chose must not decide
/// whether the call checks (`lang.md` 2.3).
const NAMED_OUT_OF_ORDER: &str = "\
out_of_order = function (n: Nat) -> Nat {
    empty_len = length_replicate(count: n, item: none, T: Option(Nat));
    n;
};

in_order = function (n: Nat) -> Nat {
    empty_len = length_replicate(T: Option(Nat), count: n, item: none);
    n;
};
";

#[test]
#[ignore = "LATER: E2"]
fn an_argument_by_name_waits_for_the_one_that_types_it() {
    lus_testkit::with_big_stack(|| {
        let found = diagnostics_of_source(NAMED_OUT_OF_ORDER);
        assert!(found.is_empty(), "{:#?}", shown(&found));
    });
}
