//! Two `.Sequential` invariants open together (`lang.md` 4.8), on a program
//! written as source over the library of the repository. The one
//! instruction where both are open is at an address that each of them
//! lists. The kernel is asked about the program's own definitions, and
//! shares no code with the checker that accepted it.

use lus_core::ids::GlobalId;
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Why;

/// The names of the library the program writes.
const NAMES: &str = "\
atomic = std.atomic;
invariant = std.invariant;
(Name) = std.logical;
(Pointer, Part) = std.memory;
(ThreadId, Bound, Below, Mask, Invariant, Stake) = std.invariant;
(SequentialCell, Seen, View, In) = std.atomic;
";

/// Two `.Sequential` invariants, each over one sequential cell: the outer
/// one, at level 2, holds the cell at `b` and lists `wide`, and the inner
/// one, at level 1, holds the cell at `a` and lists `a` alone. `read` opens
/// the outer one, then the inner one with the `Mask` the first `open` gave,
/// runs one `sequential_load` at `at`, and closes both.
fn under_two_sequential(wide: &str, at: &str, id: &str) -> String {
    format!(
        "{NAMES}\
Inside = function (at: Pointer(u64), id: Name) -> tracked Type {{
    (value: ghost u64, cell: SequentialCell(at, id, value))
}};

read = function (
    a: Pointer(u64), b: Pointer(u64), ida: Name, idb: Name, outer: Name, inner: Name,
    sa: Part, sb: Part, part: Part, thread: ThreadId, bound: Bound, above: Below(2, bound),
    before: View,
    wide: Invariant(outer, Inside(b, idb), .Sequential({wide}), 2),
    narrow: Invariant(inner, Inside(a, ida), .Sequential(.Prepend(a, .Nil)), 1),
    first: Stake(outer, sa), second: Stake(inner, sb),
    seen: Seen({at}, {id}, part), saw: In(before),
    mask: Mask(thread, bound),
) -> (got: u64, first, second, seen, mask) {{
    (inside = (value = far)) = invariant.open(handle = wide, above = above);
    (inside = (value = near)) = invariant.open(handle = narrow);
    (got, seen = lent, saw = here) = atomic.sequential_load(at = {at}, saw = saw);
    invariant.close(handle = narrow, inside = (value = near));
    invariant.close(handle = wide, inside = (value = far));
    atomic.at_elimination(saw = here, kept = lent);
    (got)
}};
"
    )
}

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
        let is_some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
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

/// Both lists of cells.
const BOTH: &str = ".Prepend(a, .Prepend(b, .Nil))";

/// `a` is listed by both invariants: the checker and the kernel accept the
/// one instruction there.
#[test]
fn a_sequential_invariant_opens_inside_another_around_a_cell_both_list() {
    let text = under_two_sequential(BOTH, "a", "ida");
    assert_eq!(judged("both", &text), (Vec::new(), Vec::new()), "{text}");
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
    for (tag, wide, at, id) in [
        ("inner", BOTH, "b", "idb"),
        ("outer", ".Prepend(b, .Nil)", "a", "ida"),
    ] {
        let text = under_two_sequential(wide, at, id);
        assert_eq!(judged(tag, &text), expected, "{text}");
    }
}
