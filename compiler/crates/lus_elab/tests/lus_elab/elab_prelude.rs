//! The real library elaborates with no error,
//! `lus check --root std std/prelude.lus`, run as a test.
//!
//! The second test is the defect the prelude showed first: a metavariable
//! has to be a function of the self name of a local function too, since a
//! solution may mention it.

use crate::elab_lib;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, top};
use lus_term::library::Known;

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
/// real library: what a fuel, a cell, an address and a string literal stand
/// for, each set when its module defines it.
#[test]
fn the_names_the_checker_knows_are_found_in_the_library() {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let inputs: Vec<String> = [
            "prelude.lus",
            "fixed_integers.lus",
            "effects.lus",
            "memory.lus",
        ]
        .iter()
        .map(|name| format!("{library}/{name}"))
        .collect();
        let mut session = load(&DiskFiles, &[("std".to_string(), library)], &inputs);
        collect(&mut session);
        let run = top::elaborate(&session);
        let builtins = *run.ctx().cx().signature().builtins();
        let set = [
            ("Acc", builtins.type_con(Known::PreludeAccessible).is_some()),
            (
                "accessible",
                builtins.ctor(Known::PreludeAccessibleAccessible).is_some(),
            ),
            (
                "wf_nat",
                builtins
                    .global(Known::PreludeEveryNaturalIsAccessible)
                    .is_some(),
            ),
            (
                "Lexicographic",
                builtins.type_con(Known::PreludeLexicographic).is_some(),
            ),
            (
                "NaturalLess",
                builtins.global(Known::PreludeNaturalLess).is_some(),
            ),
            ("Text", builtins.global(Known::EffectsText).is_some()),
            ("Host", builtins.global(Known::EffectsHost).is_some()),
            ("sym", builtins.global(Known::PreludeSymmetry).is_some()),
            (
                "trans",
                builtins.global(Known::PreludeTransitivity).is_some(),
            ),
            ("cong", builtins.global(Known::PreludeCongruence).is_some()),
            ("cast", builtins.global(Known::PreludeCast).is_some()),
            (
                "equal_naturals_give_equal_unsigned",
                builtins
                    .global(Known::FixedIntegersEqualNaturalsGiveEqualUnsigned)
                    .is_some(),
            ),
            (
                "Content",
                builtins.type_con(Known::PreludeContent).is_some(),
            ),
            (
                "contents",
                builtins.global(Known::PreludeContents).is_some(),
            ),
            (
                "Uninitialized",
                builtins.ctor(Known::PreludeContentUninitialized).is_some(),
            ),
            (
                "Initialized",
                builtins.ctor(Known::PreludeContentInitialized).is_some(),
            ),
            ("Full", builtins.type_con(Known::PreludeFull).is_some()),
            ("Pointer", builtins.global(Known::MemoryPointer).is_some()),
            ("Part", builtins.type_con(Known::MemoryPart).is_some()),
            ("Access", builtins.global(Known::MemoryAccess).is_some()),
            ("read", builtins.global(Known::MemoryRead).is_some()),
            ("write", builtins.global(Known::MemoryWrite).is_some()),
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
fn the_prelude_and_the_machine_module_elaborate_with_no_error() {
    lus_testkit::with_big_stack(|| {
        let found = diagnostics_of(&["prelude.lus", "fixed_integers.lus"]);
        assert!(found.is_empty(), "{:#?}", shown(&found));
    });
}

/// What `array_list.lus` showed: the result type is unified first (`lang.md` 2.3),
/// so `append(left, take(?m, left))` meets `append(left, take(a, left))` with
/// `?m` unsolved. Both sides unfold to the `match left` of `append`; comparing
/// its branches met the same two calls under a fresh variable, for ever. Two
/// stuck `match`es of one `MatchId` are compared by their environments alone,
/// so the answer is `Stuck`, the equation waits, and the argument `equal` solves
/// `?m`.
#[test]
fn a_call_stuck_on_a_variable_with_an_unknown_in_it_ends() {
    lus_testkit::with_big_stack(|| {
        let found = diagnostics_of_source(&lus_testkit::program!(
            "a_call_stuck_on_a_variable_with_an_unknown_in_it_ends"
        ));
        assert!(found.is_empty(), "{:#?}", shown(&found));
    });
}

#[test]
fn a_local_function_that_passes_itself_as_an_argument_is_elaborated() {
    // The whole of what `lexicographic_accessible` of the prelude adds, in four lines: inside
    // the body of `inner`, its `self` is a variable of the context that
    // no metavariable made there is a function of, so the equation that would
    // solve one with it waits to the end and is LUS2002.
    let out = elab_lib::files(&lus_testkit::program_files!(
        "a_local_function_that_passes_itself_as_an_argument_is_elaborated"
    ));
    assert!(out.diagnostics.is_empty(), "{:?}", out.messages());
}

/// An argument that takes its type from where it stands comes before the
/// argument by name that types it: `.None` is written first, as `item` is
/// positional, and can only be read once `T` is known. The order of the
/// entries must not decide whether the call checks, so it is the same
/// program as one whose `item` is typed before the call (`lang.md` 2.3).
#[test]
fn an_argument_by_name_waits_for_the_one_that_types_it() {
    lus_testkit::with_big_stack(|| {
        let found = diagnostics_of_source(&lus_testkit::program!(
            "an_argument_by_name_waits_for_the_one_that_types_it"
        ));
        assert!(found.is_empty(), "{:#?}", shown(&found));
    });
}

/// The codes of the errors a file beside `std/` gives.
fn codes_of_source(text: &str) -> Vec<String> {
    lus_testkit::with_big_stack(|| {
        diagnostics_of_source(text)
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    })
}

#[test]
fn a_runtime_constructor_takes_its_runtime_field_by_name_or_pun() {
    // `Option` is a runtime callee, so `value` is named (`lang.md` 2.3).
    let by_name =
        &lus_testkit::program!("a_runtime_constructor_takes_its_runtime_field_by_name_or_pun");
    assert_eq!(codes_of_source(by_name), Vec::<String>::new());
    let pun =
        &lus_testkit::program!("a_runtime_constructor_takes_its_runtime_field_by_name_or_pun_2");
    assert_eq!(codes_of_source(pun), Vec::<String>::new());
    let bare =
        &lus_testkit::program!("a_runtime_constructor_takes_its_runtime_field_by_name_or_pun_3");
    assert_eq!(codes_of_source(bare), vec!["LUS2020"]);
}

#[test]
fn a_runtime_constructor_with_only_implicit_fields_takes_no_hole() {
    // `Decision` is a `free type`: `proof` is implicit, found or given by name, and
    // `_` in its place is "leave it out", even though no field is named
    // (`lang.md` 2.3). It is given by name where the checker would not find
    // it: no rule of 3.2 proves `append(x, []) == x` without its lemma.
    let given =
        &lus_testkit::program!("a_runtime_constructor_with_only_implicit_fields_takes_no_hole");
    assert_eq!(codes_of_source(given), Vec::<String>::new());
    // `proof = _` asks what leaving it out asks, so it is the entry that
    // leaving out gives as well (`lang.md` 2.3).
    let hole =
        &lus_testkit::program!("a_runtime_constructor_with_only_implicit_fields_takes_no_hole_2");
    assert_eq!(codes_of_source(hole), vec!["LUS2052"]);
    let bare_hole =
        &lus_testkit::program!("a_runtime_constructor_with_only_implicit_fields_takes_no_hole_3");
    assert_eq!(codes_of_source(bare_hole), vec!["LUS2020"]);
}

#[test]
fn a_label_that_nothing_mentions_is_an_error() {
    // `self` names the innermost one, so a label is for what is not
    // innermost (`lang.md` 2.2, 2.5 and 2.14).
    let function = &lus_testkit::program!("a_label_that_nothing_mentions_is_an_error");
    assert_eq!(codes_of_source(function), vec!["LUS1012"]);
    let former = &lus_testkit::program!("a_label_that_nothing_mentions_is_an_error_2");
    assert_eq!(codes_of_source(former), vec!["LUS1012"]);
    let inner = &lus_testkit::program!("a_label_that_nothing_mentions_is_an_error_3");
    assert_eq!(codes_of_source(inner), vec!["LUS1012"]);
    let used = &lus_testkit::program!("a_label_that_nothing_mentions_is_an_error_4");
    assert!(!codes_of_source(used).contains(&"LUS1012".to_string()));
}

#[test]
fn a_lambda_binds_a_left_out_binder_by_name() {
    // `y` of `below` occurs in the type of `smaller`: the lambda lists
    // `smaller` and binds `y` by name (`lang.md` 2.3).
    let text = &lus_testkit::program!("a_lambda_binds_a_left_out_binder_by_name");
    assert_eq!(codes_of_source(text), Vec::<String>::new());
    let wrong = &lus_testkit::program!("a_lambda_binds_a_left_out_binder_by_name_2");
    assert_eq!(codes_of_source(wrong), vec!["LUS2009"]);
}

#[test]
fn the_default_of_a_local_function_type_is_checked_at_the_call() {
    // A default is typed where it is written and checked against its binder
    // at each call that leaves it out; one that does not fit is LUS2022
    // there (`lang.md` 2.3).
    let text =
        &lus_testkit::program!("the_default_of_a_local_function_type_is_checked_at_the_call");
    assert_eq!(codes_of_source(text), Vec::<String>::new());
    let wrong =
        &lus_testkit::program!("the_default_of_a_local_function_type_is_checked_at_the_call_2");
    assert_eq!(codes_of_source(wrong), vec!["LUS2022"]);
}
