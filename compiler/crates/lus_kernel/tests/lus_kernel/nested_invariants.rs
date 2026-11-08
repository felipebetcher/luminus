//! Two `.Sequential` invariants open together (`lang.md` 4.8), on a program
//! written as source over the library of the repository. The one
//! instruction where both are open is at an address that each of them
//! lists. The kernel is asked about the program's own definitions, and
//! shares no code with the checker that accepted it.

use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Why;
use lus_term::ids::GlobalId;

/// What the checker reports of `text` over the library, and what the
/// kernel refuses of the program's own definitions, each with the name of
/// the definition. The kernel is asked whatever the checker said.
fn judged(name: &str, text: &str) -> (Vec<String>, Vec<(String, Why)>) {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-nested-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    let file = dir.join("main.lus");
    if let Err(error) = std::fs::write(&file, text) {
        panic!("cannot write {}: {error}", file.display());
    }
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![dir.to_string_lossy().into_owned()];
    let answer = lus_testkit::with_big_stack(|| {
        let mut session = load(&DiskFiles, &roots, &inputs);
        collect(&mut session);
        let phase_one: Vec<String> = session
            .diagnostics()
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
        let mut run = lus_elab::elaborate(&session);
        let mut said = run.diagnostics().to_vec();
        said.extend(lus_elab::passes::run(&mut run));
        let codes: Vec<String> = said.iter().map(|diag| diag.code.to_string()).collect();
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| !session.name_of(declared.module).starts_with("std"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        assert!(!own.is_empty(), "the program declares nothing");
        let ctx = run.ctx();
        let cx = ctx.cx();
        let name_of = |id: GlobalId| {
            cx.signature()
                .global(id)
                .map_or_else(String::new, |decl| ctx.text_of(decl.name))
        };
        let is_some_value = |name| ctx.text_of(name) == lus_term::term::SOME_VALUE;
        let refusals = lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &own,
            &is_some_value,
            &[],
        )
        .err()
        .unwrap_or_default()
        .iter()
        .map(|refusal| (name_of(refusal.global), refusal.why))
        .collect();
        (codes, refusals)
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// `a` is listed by both invariants: the checker and the kernel accept the
/// one instruction there.
#[test]
fn a_sequential_invariant_opens_inside_another_around_a_cell_both_list() {
    let text = &lus_testkit::program!(
        "a_sequential_invariant_opens_inside_another_around_a_cell_both_list"
    );
    assert_eq!(judged("both", text), (Vec::new(), Vec::new()), "{text}");
}

/// The one instruction at an address that one of the two does not list:
/// `b`, which only the outer one lists, and `a` where the outer one lists
/// `b` alone. The checker gives LUS4029, and the kernel refuses `read` by
/// the rule of a sequential invariant, and for nothing else.
#[test]
fn under_two_sequential_invariants_a_cell_one_of_them_does_not_list_is_refused() {
    let expected = (
        vec!["LUS4029".to_string()],
        vec![("read".to_string(), Why::Sequential)],
    );
    for tag in ["inner", "outer"] {
        let name = format!(
            "under_two_sequential_invariants_a_cell_one_of_them_does_not_list_is_refused_{tag}"
        );
        assert_eq!(
            judged(tag, &lus_testkit::program!(&name)),
            expected,
            "{name}"
        );
    }
}
