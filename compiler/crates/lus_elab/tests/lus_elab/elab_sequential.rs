//! Sequential cells (`lang.md` 4.10), from source over the real `std/`: what
//! the checker accepts goes through the kernel, and each misuse is the error
//! the rules name.
//!
//! A `SequentialCell` is a token with no part, and it is objective. Only the
//! instructions over a sequential cell take one, and none of them takes an
//! order.

use lus_core::ids::GlobalId;
use lus_elab::{DiskFiles, Files, ReadError, collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The path the program of a test is read at.
const MAIN: &str = "main.lus";

/// The names of the library a test writes.
const NAMES: &str = "\
atomic = std.atomic;
invariant = std.invariant;
(Name) = std.logical;
(Pointer, Part, Access) = std.memory;
(ThreadId, Bound, Below, Mask, Invariant, Stake) = std.invariant;
(SequentialCell, Seen, View, In) = std.atomic;
";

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

/// What one program left: the code of each error of the checker, and what
/// the kernel refuses of the program's own definitions when there is none.
struct Out {
    codes: Vec<String>,
    text: String,
    kernel: Vec<String>,
}

/// Checks one program over `std/`, and then its definitions by the kernel.
fn run(text: &str) -> Out {
    let files = WithMain {
        text: format!("{NAMES}{text}"),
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
            .map(|diag| diag.code.to_string())
            .collect();
        let text = diagnostics
            .iter()
            .map(|diag| diag.message.clone())
            .collect::<Vec<String>>()
            .join("\n");
        if !codes.is_empty() {
            return Out {
                codes,
                text,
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
        Out {
            codes,
            text,
            kernel,
        }
    })
}

/// A program the checker and the kernel accept.
fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new());
}

/// A program with one error, of that code: its message.
fn refused(text: &str, code: &str) -> String {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    out.text
}

/// The binders of a function that runs one instruction on the sequential
/// cell at `at`: the cell, a part of its `Seen`, a view and the `Mask`.
const BINDERS: &str = "\
    at: Pointer(u64), id: Name, value: ghost u64, part: Part, thread: ThreadId, bound: Bound, before: View,
    cell: SequentialCell(at, id, value), seen: Seen(at, id, part), saw: In(before),
    mask: Mask(thread, bound),";

/// A load gives the state of the cell, a store by any thread leaves its
/// value, and an add gives the state and leaves the sum.
#[test]
fn the_instructions_over_a_sequential_cell_name_its_state() {
    accepted(&format!(
        "\
read = function ({BINDERS}
) -> (got: u64, same: got == value, cell, seen, mask) {{
    (got, same = read, seen = lent, saw = here) = atomic.sequential_load(at, saw = saw);
    atomic.at_elimination(saw = here, kept = lent);
    (got, same = read)
}};

write = function ({BINDERS}
) -> (cell: SequentialCell(at, id, 7), seen, mask) {{
    (seen = lent, saw = here) = atomic.sequential_store(at, value = 7, saw = saw);
    atomic.at_elimination(saw = here, kept = lent);
}};

bump = function ({BINDERS}
    small: natural(value) < 10,
) -> (old: u64, same: old == value, new: ghost u64, cell: SequentialCell(at, id, new),
      added: new == value + 1, seen, mask) {{
    (old, same = was, new = sum, updated = grew, seen = lent, saw = here) = atomic.sequential_read_modify_write(
        at,
        by = 1,
        operation = .Add,
        saw = saw,
    );
    atomic.at_elimination(saw = here, kept = lent);
    (old, same = was, new = sum, added = grew)
}};
"
    ));
}

/// A compare and exchange gives the state, and the cell holds `swapped`:
/// the value desired where it found the one expected.
#[test]
fn a_compare_and_exchange_leaves_the_state_swapped() {
    accepted(&format!(
        "\
take = function ({BINDERS}
) -> (found: u64, ok: Decision(found == 0), same: found == value,
      cell: SequentialCell(at, id, atomic.swapped(value, desired = 1, ok)), seen, mask) {{
    (found, ok, same = was, seen = lent, saw = here) = atomic.sequential_compare_exchange(
        at,
        expected = 0,
        desired = 1,
        saw = saw,
    );
    atomic.at_elimination(saw = here, kept = lent);
    (found, ok, same = was)
}};
"
    ));
}

/// An instruction that takes an order takes a `Cell`: over a sequential
/// cell there is no such token (LUS4018).
#[test]
fn an_instruction_with_an_order_is_not_written_on_a_sequential_cell() {
    let shown = refused(
        &format!(
            "\
read = function ({BINDERS}
) -> (got: u64, cell, seen, mask) {{
    (got, seen = lent, saw = here) = atomic.load(at, order = .Acquire, saw = saw);
    atomic.at_elimination(saw = here, kept = lent);
    (got)
}};
"
        ),
        "LUS4018",
    );
    assert!(shown.contains("Cell"), "{shown}");
}

/// A `SequentialCell` left at the `}` of its scope is a leak (LUS4001).
#[test]
fn a_sequential_cell_that_is_left_is_a_leak() {
    refused(
        "\
drop = tracked function (at: Pointer(u64), access: Access(at, 0)) -> (id: Name, seen: Seen(at, id, 1)) {
    (id = made) = atomic.sequential_share(at);
    (id = made)
};
",
        "LUS4001",
    );
}

/// A `SequentialCell` has no part, so an access whose content holds one is not
/// split by part (LUS4019).
#[test]
fn an_access_that_holds_a_sequential_cell_is_not_split() {
    let shown = refused(
        "\
Box = linear type (at: Pointer(u64), id: Name, value: u64) { Box(n: u64, cell: SequentialCell(at, id, value)) };

half = tracked function (
    at: Pointer(u64), id: Name, value: ghost u64,
    place: Pointer(Box(at, id, value)),
    held: ghost Box(at, id, value),
    piece: Access(place, held, 1/2),
) -> (piece) { };

both = tracked function (
    at: Pointer(u64), id: Name, value: ghost u64,
    place: Pointer(Box(at, id, value)),
    held: ghost Box(at, id, value),
    access: Access(place, held),
) -> (access) {
    half(at, place);
};
",
        "LUS4019",
    );
    assert!(
        shown.contains("the content holds a `SequentialCell`"),
        "{shown}"
    );
}

/// Two `.Sequential` invariants, each over one sequential cell: the outer
/// one, at level 2, holds the cell at `b` and lists `wide`, and the inner
/// one, at level 1, holds the cell at `a` and lists `a` alone. A function
/// opens the outer one, then the inner one with the `Mask` the first `open`
/// gave, runs one `sequential_load` at `at`, and closes both.
fn under_two_sequential(wide: &str, at: &str, id: &str) -> String {
    format!(
        "\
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

/// Both lists of cells.
const BOTH: &str = ".Prepend(a, .Prepend(b, .Nil))";

/// A `.Sequential` invariant opened inside another shares its one
/// instruction, which is at an address each of them lists (`lang.md` 4.8):
/// `a`, which both list, passes through the checker and the kernel.
#[test]
fn a_sequential_invariant_opens_inside_another_around_a_cell_both_list() {
    accepted(&under_two_sequential(BOTH, "a", "ida"));
}

/// The one instruction at an address that one of the two does not list is
/// refused where it stands (`lang.md` 4.8, LUS4029): `b`, which only the
/// outer one lists, and `a` where the outer one lists `b` alone.
#[test]
fn under_two_sequential_invariants_a_cell_one_of_them_does_not_list_is_refused() {
    for (wide, at, id) in [(BOTH, "b", "idb"), (".Prepend(b, .Nil)", "a", "ida")] {
        let shown = refused(&under_two_sequential(wide, at, id), "LUS4029");
        assert!(
            shown.contains("that is not one of the cells of the invariant"),
            "{shown}"
        );
    }
}

/// A `SequentialCell` is objective: it is the content of an invariant that any
/// thread opens, of kind `.Atomic` or `.Sequential(cells)`.
#[test]
fn a_sequential_cell_is_the_content_of_an_invariant_that_any_thread_opens() {
    for kind in [".Atomic", ".Sequential(.Prepend(at, .Nil))"] {
        accepted(&format!(
            "\
Inside = function (at: Pointer(u64), id: Name) -> tracked Type {{
    (value: ghost u64, cell: SequentialCell(at, id, value))
}};

keep = tracked function (
    at: Pointer(u64),
    id: Name,
    thread: ThreadId,
    bound: Bound,
    above: Below(1, bound),
    cell: SequentialCell(at, id, 0),
    mask: Mask(thread, bound),
) -> (name: Name, shared: Invariant(name, Inside(at, id), {kind}, 1), stake: Stake(name, 1), mask) {{
    (name = made, handle = fact) = invariant.create(
        P = function (name) {{ Inside(at, id) }},
        Left = function (name) {{ Stake(name, 1) }},
        Kept = (cell: SequentialCell(at, id, 0)),
        kind = {kind},
        level = 1,
        above = above,
        fill = function () {{ }},
    );
    (name = made, shared = fact)
}};
"
        ));
    }
}
