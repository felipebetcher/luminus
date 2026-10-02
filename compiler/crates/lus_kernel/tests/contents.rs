//! The content discipline (`lang.md` 2.10) on programs the elaborator made:
//! each is accepted as made, and a change to one twin binding in it is
//! refused, or accepted when it is the forget of a copyable content.

use std::path::PathBuf;

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Name, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{LetData, SOME_VALUE, Term};
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::{Refusal, Why};

/// `memory` as far as a cell needs it: the regions and the pointer.
const MEMORY: &str = "\
pub extern Region: 0 Type;
pub extern heap: Region;
pub extern static: Region;
pub extern Ptr: function (T: 1 Type, id: Region = heap) -> 1 Type;
pub extern stack: Region;
pub extern alloca: function (T: 1 Type, count: u64) -> (p: Ptr(Array(T, nat(count)), stack), fresh: Eq(p.deref, [.Uninit; nat(count)]));
";

/// The records and the functions the programs use.
const HEAD: &str = "\
(Ptr, static) = std.memory;

pub Node = type { pub Node(item: u64, next: u64) };
pub Held = 1 type { pub Held(item: u64) };
pub extern consume: function (h: Held) -> u64;
pub extern make: function (n: u64) -> Held;
";

/// One elaborated program: its core, the answers of the checker, and its
/// globals; the function under test is the last one written.
struct Program {
    store: TermStore,
    signature: Signature,
    info: CheckInfo,
    globals: Vec<GlobalId>,
    /// The text of each name, at its number.
    names: Vec<String>,
}

impl Program {
    fn function(&self) -> GlobalId {
        match self.globals.last() {
            Some(id) => *id,
            None => panic!("the program has no global"),
        }
    }

    fn check(&self, store: &TermStore) -> Result<(), Vec<Refusal>> {
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name: Name| {
            self.names
                .get(name.0 as usize)
                .is_some_and(|text| text == SOME_VALUE)
        };
        lus_kernel::check_named(
            store,
            &self.signature,
            &self.info,
            &self.globals,
            &some_value,
        )
    }
}

/// Elaborates `text` after the head, over the library's prelude and machine,
/// from files written to a directory of its own.
fn elaborated(name: &str, text: &str) -> Program {
    elaborated_as(name, text, true)
}

/// Elaborates `text` as [`elaborated`] does. When `passes` is false, the
/// errors of the passes are not asked to be none: the kernel is then the
/// only judge of what the passes would refuse.
fn elaborated_as(name: &str, text: &str, passes: bool) -> Program {
    let repo = lus_testkit::repo_root();
    let dir =
        std::env::temp_dir().join(format!("lus_kernel_contents_{}_{name}", std::process::id()));
    let lib = dir.join("lib");
    let written = std::fs::create_dir_all(&lib)
        .and_then(|()| std::fs::copy(repo.join("std/prelude.lus"), lib.join("prelude.lus")))
        .and_then(|_| std::fs::copy(repo.join("std/machine.lus"), lib.join("machine.lus")))
        .and_then(|_| std::fs::write(lib.join("memory.lus"), MEMORY))
        .and_then(|()| std::fs::write(dir.join("main.lus"), format!("{HEAD}{text}")));
    if let Err(error) = written {
        panic!("cannot write the program: {error}");
    }
    let roots = vec![("std".to_string(), lib.to_string_lossy().into_owned())];
    let main: PathBuf = dir.join("main.lus");
    let inputs = vec![main.to_string_lossy().into_owned()];
    let program = lus_testkit::with_big_stack(move || {
        let mut session = load(&DiskFiles, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let found = lus_elab::passes::run(&mut run);
        let found = if passes { found } else { Vec::new() };
        let errors: Vec<String> = session
            .diagnostics()
            .iter()
            .chain(run.diagnostics().iter())
            .chain(found.iter())
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(errors.is_empty(), "{errors:?}");
        let cx = run.ctx().cx();
        let store = cx.store().clone();
        let signature = cx.signature().clone();
        let info = run.check_info().clone();
        let names = run.ctx().name_texts().to_vec();
        let mut globals = Vec::new();
        for declared in run.declared() {
            globals.extend((declared.globals.0..declared.globals.1).map(GlobalId::new));
        }
        Program {
            store,
            signature,
            info,
            globals,
            names,
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
    program
}

/// The twin bindings of a global's body, in the order they stand.
fn twins(program: &Program, global: GlobalId) -> Vec<TermId> {
    let store = &program.store;
    let Some(body) = program.signature.global(global).and_then(|decl| decl.body) else {
        panic!("the global has no body");
    };
    let mut found = Vec::new();
    let mut todo = vec![body];
    while let Some(at) = todo.pop() {
        let Some(term) = store.term(at) else {
            continue;
        };
        match term {
            Term::Let(id) => {
                if let Some(data) = store.let_data(id) {
                    if data.twin_of.is_some() {
                        found.push(at);
                    }
                    todo.push(data.body);
                    todo.push(data.value);
                }
            }
            Term::Lam(_, body) => todo.push(body),
            Term::App(head, args) => {
                todo.push(head);
                todo.extend(store.terms(args).iter().copied());
            }
            _ => {}
        }
    }
    found
}

/// The store with the binding at `at` changed by `change`.
fn changed(
    program: &Program,
    at: TermId,
    change: impl Fn(&mut TermStore, LetData) -> LetData,
) -> TermStore {
    let mut store = program.store.clone();
    let Some(Term::Let(id)) = store.term(at) else {
        panic!("no binding at {at:?}");
    };
    let Some(data) = store.let_data(id) else {
        panic!("no binding data");
    };
    let data = change(&mut store, data);
    let new = store.add_let(data);
    let origin = store.origin(at).unwrap_or(Origin::CHECKER);
    assert!(store.overwrite(at, Term::Let(new), origin));
    store
}

/// `.Uninit` of the content type of a twin binding.
fn uninit(store: &mut TermStore, signature: &Signature, data: &LetData) -> TermId {
    let Some(Term::App(_, args)) = store.term(data.ty) else {
        panic!("a twin of a pointee has type `Content(T)`");
    };
    let elem = store.terms(args).first().copied().unwrap_or(data.ty);
    let Some(uninit) = signature.builtins().uninit else {
        panic!("the prelude has `.Uninit`");
    };
    let head = store.add(Term::Ctor(uninit), Origin::CHECKER);
    let range = store.add_terms(&[elem]);
    store.add(Term::App(head, range), Origin::CHECKER)
}

fn refused_with(result: Result<(), Vec<Refusal>>, global: GlobalId, why: Why) {
    match result {
        Ok(()) => panic!("the kernel said yes, and should refuse with {why:?}"),
        Err(refusals) => assert!(
            refusals
                .iter()
                .any(|refusal| refusal.global == global && refusal.why == why),
            "the kernel should refuse with {why:?}, and said {refusals:?}"
        ),
    }
}

const WRITE: &str = "\
pub f = function (p: Ptr(u64), n: u64) -> Ptr(u64) {
 mut p.deref = n;
 known: Eq(p.deref, .Init(n)) = .Refl;
 p
};
";

const WRITE_THEN_READ: &str = "\
pub f = function (p: Ptr(u64), n: u64) -> Ptr(u64) {
 mut p.deref = n;
 m = p.deref;
 p
};
";

const MOVE_THEN_WRITE: &str = "\
pub f = function (p: Ptr(Held), x: Held) -> Ptr(Held) {
 held = p.deref;
 gone = consume(h = held);
 mut p.deref = x;
 p
};
";

const ERASED_READ: &str = "\
pub f = function (p: Ptr(Held)) -> Ptr(Held) {
 known: Eq(p.deref, p.deref) = .Refl;
 p
};
";

const FIELD: &str = "\
pub f = function (p: Ptr(Node), n: u64) -> Ptr(Node) {
 mut p.item = n;
 known: Eq(p.item, n) = .Refl;
 p
};
";

const ARRAY: &str = "\
pub f = function (n: u64) -> u64 {
 buf: Array(u64, 2) = [1, 2];
 mut buf[0] = n;
 x = buf[1];
 x
};
";

const BLOCK: &str = "\
pub f = function (p: Ptr(u64), n: u64) -> Ptr(u64) {
 z: u64 = { mut p.deref = n; 4 };
 known: Eq(p.deref, .Init(n)) = .Refl;
 p
};
";

const LOOP: &str = "\
pub f = function (p: Ptr(u64), k: u64) -> Ptr(u64) {
 loop (i: u64 = 0) {
   .Yes(proof = ok) = i < k else { .No { } };
   mut p.deref = i;
   self(i = i + 1)
 };
 p
};
";

// ---- controls ------------------------------------------------------------------

#[test]
fn every_operation_the_elaborator_makes_is_followed_by_its_twin() {
    for (name, text) in [
        ("write", WRITE),
        ("write_then_read", WRITE_THEN_READ),
        ("move_then_write", MOVE_THEN_WRITE),
        ("erased_read", ERASED_READ),
        ("array", ARRAY),
        ("block", BLOCK),
    ] {
        let program = elaborated(name, text);
        assert_eq!(program.check(&program.store), Ok(()), "{name}");
    }
}

#[test]
#[ignore = "waits for a loop that carries a cell full at every turn as its value (lang.md 2.14)"]
fn a_pointer_written_at_every_turn_of_a_loop_is_given_back_full() {
    let program = elaborated("loop", LOOP);
    assert_eq!(program.check(&program.store), Ok(()));
}

#[test]
fn a_field_write_is_followed_by_the_record_with_the_field_replaced() {
    let program = elaborated("field", FIELD);
    assert_eq!(program.check(&program.store), Ok(()));
}

// ---- a twin bound to what its operation prescribes -----------------------------

#[test]
fn a_twin_not_bound_again_after_a_write_is_refused() {
    let program = elaborated("drop", WRITE);
    let f = program.function();
    let Some(&at) = twins(&program, f).first() else {
        panic!("the write binds a twin");
    };
    let store = changed(&program, at, |_, data| LetData {
        twin_of: None,
        ..data
    });
    refused_with(program.check(&store), f, Why::Twin);
}

#[test]
fn a_twin_of_a_linear_content_bound_to_uninit_is_refused() {
    let program = elaborated("to_uninit", MOVE_THEN_WRITE);
    let f = program.function();
    let found = twins(&program, f);
    // The last twin is the one after the write, `.Init(x)`.
    let Some(&at) = found.last() else {
        panic!("the write binds a twin");
    };
    let signature = program.signature.clone();
    let store = changed(&program, at, |store, data| {
        let value = uninit(store, &signature, &data);
        LetData { value, ..data }
    });
    refused_with(program.check(&store), f, Why::Twin);
}

#[test]
fn a_twin_of_a_copyable_content_bound_to_uninit_is_the_forget() {
    let program = elaborated("forget", WRITE_THEN_READ);
    let f = program.function();
    let Some(&at) = twins(&program, f).first() else {
        panic!("the write binds a twin");
    };
    let signature = program.signature.clone();
    let store = changed(&program, at, |store, data| {
        let value = uninit(store, &signature, &data);
        LetData { value, ..data }
    });
    // The forget is allowed, and then the read finds the cell empty.
    refused_with(program.check(&store), f, Why::Content);
}

// ---- a local array read and written, judged by the kernel alone -------------

// The broken programs below the passes refuse; the kernel is asked on its
// own, as it would be of a program that reached it without them.

const READ_AFTER_A_MOVE: &str = "\
pub f = function (h: Held, g: Held) -> (a: Held, rest: Array(Held, 2)) {
 buf: Array(Held, 2) = [h, g];
 a = buf[0];
 (a, rest = buf)
};
";

const WRITE_AFTER_A_MOVE: &str = "\
pub f = function (h: Held, g: Held, k: Held) -> (a: Held, rest: Array(Held, 2)) {
 buf: Array(Held, 2) = [h, g];
 a = buf[0];
 mut buf[0] = k;
 (a, rest = buf)
};
";

const WRITE_OVER_A_FULL_CELL: &str = "\
pub f = function (h: Held, g: Held, k: Held) -> Array(Held, 2) {
 buf: Array(Held, 2) = [h, g];
 mut buf[0] = k;
 buf
};
";

const WRITE_OVER_A_COPYABLE_CELL: &str = "\
pub f = function (x: u64) -> Array(u64, 2) {
 buf: Array(u64, 2) = [x, x];
 mut buf[0] = 4;
 mut buf[0] = 5;
 buf
};
";

const A_WHOLE_ARRAY_MOVED: &str = "\
pub f = function (h: Held, g: Held) -> Array(Held, 2) {
 buf: Array(Held, 2) = [h, g];
 out: Array(Held, 2) = buf;
 out
};
";

#[test]
fn a_read_of_a_whole_array_after_a_cell_of_it_moved_out_is_refused() {
    let program = elaborated_as("read_after_move", READ_AFTER_A_MOVE, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Content);
}

#[test]
fn a_read_of_a_whole_array_whose_moved_cell_was_written_again_passes() {
    let program = elaborated("write_after_move", WRITE_AFTER_A_MOVE);
    assert_eq!(program.check(&program.store), Ok(()));
}

#[test]
fn a_write_over_a_full_linear_cell_of_an_array_is_refused() {
    let program = elaborated_as("write_over_full", WRITE_OVER_A_FULL_CELL, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Content);
}

#[test]
fn a_write_over_a_full_copyable_cell_of_an_array_passes() {
    let program = elaborated("write_over_copyable", WRITE_OVER_A_COPYABLE_CELL);
    assert_eq!(program.check(&program.store), Ok(()));
}

const READ_AFTER_A_WHOLE_MOVE: &str = "\
pub f = function (h: Held, g: Held) -> (a: Held, rest: Array(Held, 2)) {
 buf: Array(Held, 2) = [h, g];
 out: Array(Held, 2) = buf;
 x = buf[0];
 (a = x, rest = out)
};
";

#[test]
fn a_cell_read_after_its_array_moved_out_whole_is_refused() {
    let program = elaborated_as("read_after_whole", READ_AFTER_A_WHOLE_MOVE, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Twin);
}

const READ_AT_AN_INDEX_WRITTEN: &str = "\
pub f = function (i: u64, small: Lt(nat(i), 3), v: u64) -> u64 {
 buf: Array(u64, 3) = [0; 3];
 mut buf[0] = 1;
 mut buf[2] = v;
 first = buf[0];
 mut buf[i] = first;
 again = buf[i];
 again
};
";

#[test]
fn a_read_of_a_cell_written_at_an_index_finds_what_was_written() {
    let program = elaborated("read_at_index", READ_AT_AN_INDEX_WRITTEN);
    assert_eq!(program.check(&program.store), Ok(()));
}

#[test]
fn a_whole_array_read_by_its_name_while_full_passes() {
    let program = elaborated("whole_moved", A_WHOLE_ARRAY_MOVED);
    assert_eq!(program.check(&program.store), Ok(()));
}

// ---- a change in a nested block, a branch or a loop reaches the cell ----------

const NESTED_BLOCK_MOVE: &str = "\
pub f = function (p: Ptr(Held)) -> (x: u64, y: u64, p2: Ptr(Held)) {
 { { a = p.deref; x = consume(h = a); }; };
 b = p.deref;
 y = consume(h = b);
 mut p.deref = make(n = 1);
 (x = 0, y, p2 = p)
};
";

const BLOCK_MOVE_WRITE_BACK: &str = "\
pub f = function (p: Ptr(Held)) -> (x: u64, y: u64, p2: Ptr(Held)) {
 x: u64 = { a = p.deref; n = consume(h = a); mut p.deref = make(n = 1); n };
 b = p.deref;
 y = consume(h = b);
 mut p.deref = make(n = 2);
 (x, y, p2 = p)
};
";

#[test]
fn a_move_in_a_nested_block_that_its_block_does_not_hand_out_is_refused() {
    let program = elaborated_as("nested_block_move", NESTED_BLOCK_MOVE, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Twin);
}

#[test]
fn a_block_that_moves_and_writes_back_hands_the_full_cell_out() {
    let program = elaborated("block_write_back", BLOCK_MOVE_WRITE_BACK);
    assert_eq!(program.check(&program.store), Ok(()));
}

const LOOP_NESTED_MOVE: &str = "\
pub f = function (p: Ptr(Held), k: u64) -> Ptr(Held) {
 loop (i: u64 = 0) {
   .Yes(proof = ok) = i < k else { .No { } };
   { a = p.deref; x = consume(h = a); };
   self(i = i + 1)
 };
 p
};
";

const LOOP_CARRIED_WRITE: &str = "\
pub f = function (p: Ptr(u64), k: u64) -> Ptr(u64) {
 loop (i: u64 = 0) {
   .Yes(proof = ok) = i < k else { .No { } };
   mut p.deref = i;
   self(i = i + 1)
 };
 mut p.deref = 0;
 p
};
";

#[test]
fn a_loop_turn_that_leaves_a_cell_from_outside_changed_and_not_carried_is_refused() {
    let program = elaborated_as("loop_nested_move", LOOP_NESTED_MOVE, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Twin);
}

#[test]
fn a_loop_that_carries_the_twin_it_changes_passes() {
    let program = elaborated("loop_carried", LOOP_CARRIED_WRITE);
    assert_eq!(program.check(&program.store), Ok(()));
}

const BRANCHES_FILL: &str = "\
pub f = function (p: Ptr(Held), c: u64) -> (y: u64, p2: Ptr(Held)) {
 a = p.deref;
 x = consume(h = a);
 match c == 0 { .Yes { mut p.deref = make(n = 1); } .No { mut p.deref = make(n = 2); } };
 b = p.deref;
 y = consume(h = b);
 mut p.deref = make(n = x);
 (y, p2 = p)
};
";

const ONE_BRANCH_MOVES: &str = "\
pub f = function (p: Ptr(Held), c: u64) -> (y: u64, p2: Ptr(Held)) {
 match c == 0 { .Yes { a = p.deref; x = consume(h = a); } .No { } };
 b = p.deref;
 y = consume(h = b);
 mut p.deref = make(n = 1);
 (y, p2 = p)
};
";

#[test]
fn a_read_after_branches_that_each_fill_the_cell_passes() {
    let program = elaborated("branches_fill", BRANCHES_FILL);
    assert_eq!(program.check(&program.store), Ok(()));
}

#[test]
fn a_read_after_a_branch_that_moves_the_content_out_is_refused() {
    let program = elaborated_as("one_branch_moves", ONE_BRANCH_MOVES, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Content);
}

// ---- what a function leaves its caller ------------------------------------------

const RETURNS_AN_EMPTY_CELL: &str = "\
pub f = function (p: Ptr(Held)) -> (x: Held, p2: Ptr(Held)) {
 x = p.deref;
 (x, p2 = p)
};
";

const RETURNS_A_REFILLED_CELL: &str = "\
pub f = function (p: Ptr(Held)) -> (x: Held, p2: Ptr(Held)) {
 x = p.deref;
 mut p.deref = make(n = 1);
 (x, p2 = p)
};
";

#[test]
fn a_pointer_given_back_to_an_empty_cell_is_refused() {
    let program = elaborated_as("returns_empty", RETURNS_AN_EMPTY_CELL, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Content);
}

#[test]
fn a_pointer_given_back_to_a_full_cell_passes() {
    let program = elaborated("returns_refilled", RETURNS_A_REFILLED_CELL);
    assert_eq!(program.check(&program.store), Ok(()));
}

const WRITER_FILLED_AGAIN: &str = "\
pub f = function (x: Mut Held) {
 a = x.deref;
 y = consume(h = a);
 mut x.deref = make(n = y);
};
";

#[test]
fn a_writer_parameter_filled_again_passes() {
    let program = elaborated("writer_filled", WRITER_FILLED_AGAIN);
    assert_eq!(program.check(&program.store), Ok(()));
}

// ---- a write to a linear field is a write to its cell ----------------------------

const FIELD_OVER_FULL: &str = "\
pub R = 1 type { pub R(a: Held, n: u64) };
pub f = function (p: Ptr(R), k: Held) -> Ptr(R) {
 mut p.a = k;
 p
};
";

const COPYABLE_FIELD_OVER_FULL: &str = "\
pub R = 1 type { pub R(a: Held, n: u64) };
pub f = function (p: Ptr(R)) -> Ptr(R) {
 mut p.n = 5;
 p
};
";

#[test]
fn a_write_over_a_full_linear_field_is_refused() {
    let program = elaborated_as("field_over_full", FIELD_OVER_FULL, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Content);
}

#[test]
fn a_write_over_a_full_copyable_field_passes() {
    let program = elaborated("copyable_field", COPYABLE_FIELD_OVER_FULL);
    assert_eq!(program.check(&program.store), Ok(()));
}

// ---- cells of an array at an index that runs --------------------------------------

const SWAP_APART: &str = "\
pub f = function (h: Held, g: Held, i: u64, j: u64, oki: Lt(nat(i), 2), okj: Lt(nat(j), 2), ne: Not(Eq(nat(i), nat(j)))) -> Array(Held, 2) {
 buf: Array(Held, 2) = [h, g];
 a = buf[i];
 b = buf[j];
 mut buf[i] = b;
 mut buf[j] = a;
 buf
};
";

const SWAP_NOT_APART: &str = "\
pub f = function (h: Held, g: Held, i: u64, j: u64, oki: Lt(nat(i), 2), okj: Lt(nat(j), 2)) -> Array(Held, 2) {
 buf: Array(Held, 2) = [h, g];
 a = buf[i];
 b = buf[j];
 mut buf[i] = b;
 mut buf[j] = a;
 buf
};
";

const MOVE_THEN_WRITE_AT_ONE_INDEX: &str = "\
pub f = function (h: Held, g: Held, i: u64, oki: Lt(nat(i), 2), k: Held) -> (x: u64, buf: Array(Held, 2)) {
 buf: Array(Held, 2) = [h, g];
 a = buf[i];
 x = consume(h = a);
 mut buf[i] = k;
 (x, buf)
};
";

#[test]
fn a_swap_at_two_indices_decided_apart_passes() {
    let program = elaborated_as("swap_apart", SWAP_APART, false);
    assert_eq!(program.check(&program.store), Ok(()));
}

#[test]
fn a_swap_at_two_indices_nothing_decides_apart_is_refused() {
    let program = elaborated_as("swap_not_apart", SWAP_NOT_APART, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Content);
}

#[test]
fn a_cell_moved_out_and_written_again_at_one_index_is_full() {
    let program = elaborated_as("move_write_one_index", MOVE_THEN_WRITE_AT_ONE_INDEX, false);
    assert_eq!(program.check(&program.store), Ok(()));
}

// ---- a stack address whose type has a count that runs ------------------------------

const STACK_RETURNED: &str = "\
(stack, alloca) = std.memory;
pub f = function (n: u64) -> Ptr(Array(u64, nat(n)), stack) {
 (p = q, fresh = fresh) = alloca(count = n, T = u64);
 q
};
";

const HEAP_ARRAY_RETURNED: &str = "\
pub f = function (n: u64, p: Ptr(Array(u64, nat(n)))) -> Ptr(Array(u64, nat(n))) {
 p
};
";

#[test]
fn a_stack_address_of_a_running_count_returned_leaves_its_frame() {
    let program = elaborated_as("stack_returned", STACK_RETURNED, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Frame);
}

#[test]
fn a_heap_address_of_a_running_count_returned_passes() {
    let program = elaborated("heap_array_returned", HEAP_ARRAY_RETURNED);
    assert_eq!(program.check(&program.store), Ok(()));
}

// ---- a call with a writer, as the elaborator makes it ------------------------------

const BUMP: &str = "\
pub bump = function (x: Mut u64) { mut x.deref = 1; };
";

const CALL_ON_A_POINTEE: &str = "\
pub f = function (p: Ptr(u64)) -> Ptr(u64) {
 bump(x = mut p.deref);
 p
};
";

const CALL_ON_A_LOCAL: &str = "\
pub f = function () -> u64 {
 y: u64 = 0;
 bump(x = mut y);
 y
};
";

const CALL_ON_A_WRITER: &str = "\
pub f = function (x: Mut u64) -> u64 {
 bump(x = mut x.deref);
 x.deref
};
";

const SWAP: &str = "\
pub swap = function (x: Mut Held, k: Held) -> Held { a = x.deref; mut x.deref = k; a };
pub f = function (p: Ptr(Held), k: Held) -> (a: Held, p2: Ptr(Held)) {
 a = swap(x = mut p.deref, k);
 (a, p2 = p)
};
";

const SWAP_ON_A_LOCAL: &str = "\
pub swap = function (x: Mut Held, k: Held) -> Held { a = x.deref; mut x.deref = k; a };
pub f = function (h: Held, k: Held) -> (a: u64, b: u64) {
 y = h;
 old = swap(x = mut y, k);
 a = consume(h = old);
 b = consume(h = y);
 (a, b)
};
";

const ONLY_A_FACT: &str = "\
pub set = function (x: Mut u64, n: u64) -> Eq(x.deref, .Init(n)) { mut x.deref = n; .Refl };
pub f = function (p: Ptr(u64)) -> Ptr(u64) {
 known = set(x = mut p.deref, n = 3);
 again: Eq(p.deref, .Init(3)) = known;
 p
};
";

const TAKE: &str = "\
pub take = function (x: Mut Held) -> (h: Held, gone: Eq(x.deref, .Uninit)) {
 a = x.deref;
 (h = a, gone = .Refl)
};
";

const TAKE_THEN_FILL: &str = "\
pub f = function (p: Ptr(Held)) -> (n: u64, p2: Ptr(Held)) {
 (h = a, gone = g) = take(x = mut p.deref);
 n = consume(h = a);
 mut p.deref = make(n);
 (n, p2 = p)
};
";

const TAKE_THEN_READ: &str = "\
pub f = function (p: Ptr(Held)) -> (n: u64, m: u64, p2: Ptr(Held)) {
 (h = a, gone = g) = take(x = mut p.deref);
 b = p.deref;
 n = consume(h = a);
 m = consume(h = b);
 mut p.deref = make(n);
 (n, m, p2 = p)
};
";

/// A program that calls `bump`, with `bump` written before it.
fn with_bump(text: &str) -> String {
    format!("{BUMP}{text}")
}

#[test]
fn a_call_with_a_writer_as_the_elaborator_makes_it_passes() {
    for (name, text) in [
        ("call_on_a_pointee", with_bump(CALL_ON_A_POINTEE)),
        ("call_on_a_local", with_bump(CALL_ON_A_LOCAL)),
        ("call_on_a_writer", with_bump(CALL_ON_A_WRITER)),
        ("swap", SWAP.to_string()),
        ("swap_on_a_local", SWAP_ON_A_LOCAL.to_string()),
    ] {
        let program = elaborated(name, &text);
        assert_eq!(program.check(&program.store), Ok(()), "{name}");
    }
}

/// The first twin binding of the function under test.
fn first_twin(program: &Program) -> TermId {
    let f = program.function();
    match twins(program, f).first() {
        Some(&at) => at,
        None => panic!("the call binds a twin"),
    }
}

#[test]
fn a_twin_after_a_call_with_a_writer_bound_to_what_it_held_is_refused() {
    let program = elaborated("call_stale", &with_bump(CALL_ON_A_POINTEE));
    let f = program.function();
    let at = first_twin(&program);
    let signature = program.signature.clone();
    let store = changed(&program, at, |store, data| {
        // Under `[p, v, full, res]`, `.Init(v)`: what the cell held on entry.
        let Some(Term::App(_, args)) = store.term(data.ty) else {
            panic!("a twin of a pointee has type `Content(T)`");
        };
        let elem = store.terms(args).first().copied().unwrap_or(data.ty);
        let Some(init) = signature.builtins().init else {
            panic!("the prelude has `.Init`");
        };
        let v = store.add(Term::Var(lus_core::ids::Ix(2)), Origin::CHECKER);
        let head = store.add(Term::Ctor(init), Origin::CHECKER);
        let range = store.add_terms(&[elem, v]);
        let before = store.add(Term::App(head, range), Origin::CHECKER);
        LetData {
            value: before,
            ..data
        }
    });
    refused_with(program.check(&store), f, Why::Twin);
}

#[test]
fn a_twin_after_a_call_with_a_writer_let_go_is_refused() {
    let program = elaborated("call_forget", &with_bump(CALL_ON_A_POINTEE));
    let f = program.function();
    let at = first_twin(&program);
    let signature = program.signature.clone();
    let store = changed(&program, at, |store, data| {
        let value = uninit(store, &signature, &data);
        LetData { value, ..data }
    });
    refused_with(program.check(&store), f, Why::Twin);
}

#[test]
fn a_call_with_a_writer_whose_twin_is_not_bound_again_is_refused() {
    let program = elaborated("call_unbound", &with_bump(CALL_ON_A_POINTEE));
    let f = program.function();
    let at = first_twin(&program);
    let store = changed(&program, at, |_, data| LetData {
        twin_of: None,
        ..data
    });
    refused_with(program.check(&store), f, Why::Twin);
}

#[test]
fn a_call_with_a_writer_whose_result_is_only_a_fact_runs() {
    let program = elaborated("only_a_fact", ONLY_A_FACT);
    assert_eq!(program.check(&program.store), Ok(()));
    // It runs, so the twin of the cell it wrote is bound again after it.
    let f = program.function();
    let at = first_twin(&program);
    let store = changed(&program, at, |_, data| LetData {
        twin_of: None,
        ..data
    });
    refused_with(program.check(&store), f, Why::Twin);
}

#[test]
fn a_writer_whose_result_states_its_cell_empty_leaves_it_so() {
    let program = elaborated("take_then_fill", &format!("{TAKE}{TAKE_THEN_FILL}"));
    assert_eq!(program.check(&program.store), Ok(()));
}

#[test]
fn a_read_of_a_cell_a_writer_left_empty_is_refused() {
    let program = elaborated_as("take_then_read", &format!("{TAKE}{TAKE_THEN_READ}"), false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Content);
}

// ---- pointers in the records a function gives back -------------------------------

const BOX: &str = "\
pub Box = 1 type { pub Box(p: Ptr(Held)) };
";

const BOX_LEFT_EMPTY: &str = "\
pub f = function (b: Box) -> (x: Held, b2: Box) {
 x = b.p.deref;
 (x, b2 = b)
};
";

const BOX_FILLED_AGAIN: &str = "\
pub f = function (b: Box) -> (x: Held, b2: Box) {
 x = b.p.deref;
 mut b.p.deref = make(n = 1);
 (x, b2 = b)
};
";

const BOX_BOUND_EMPTY: &str = "\
pub f = function (p: Ptr(Held)) -> (x: Held, s: Box) {
 x = p.deref;
 b: Box = .Box(p);
 (x, s = b)
};
";

const SLOT_STATED: &str = "\
pub Slot = 1 type { pub Slot(p: Ptr(Held), empty: Eq(p.deref, .Uninit)) };
pub f = function (p: Ptr(Held)) -> (x: Held, s: Slot) {
 x = p.deref;
 (x, s = .Slot(p, empty = .Refl))
};
";

#[test]
fn a_record_given_back_with_a_pointer_to_an_empty_cell_is_refused() {
    for (name, text) in [
        ("box_left_empty", BOX_LEFT_EMPTY),
        ("box_bound_empty", BOX_BOUND_EMPTY),
    ] {
        let program = elaborated_as(name, &format!("{BOX}{text}"), false);
        let f = program.function();
        refused_with(program.check(&program.store), f, Why::Content);
    }
}

#[test]
fn a_record_given_back_with_its_pointer_filled_again_passes() {
    let program = elaborated("box_filled_again", &format!("{BOX}{BOX_FILLED_AGAIN}"));
    assert_eq!(program.check(&program.store), Ok(()));
}

#[test]
fn a_pointer_in_a_field_whose_content_a_later_field_states_passes() {
    let program = elaborated("slot_stated", SLOT_STATED);
    assert_eq!(program.check(&program.store), Ok(()));
}

// ---- what a nested statement decided, read again at the exits around it ----------

const NESTED_BRANCHES_FILL: &str = "\
pub f = function (p: Ptr(Held), c: u64) -> (y: u64, p2: Ptr(Held)) {
 x: u64 = {
   a = p.deref;
   k = consume(h = a);
   match c == 0 { .Yes { mut p.deref = make(n = 1); } .No { mut p.deref = make(n = 2); } };
   k
 };
 (y = x, p2 = p)
};
";

const NESTED_ONE_BRANCH_FILLS: &str = "\
pub f = function (p: Ptr(Held), c: u64) -> (y: u64, p2: Ptr(Held)) {
 x: u64 = {
   a = p.deref;
   k = consume(h = a);
   match c == 0 { .Yes { mut p.deref = make(n = 1); } .No { } };
   k
 };
 (y = x, p2 = p)
};
";

#[test]
#[ignore = "waits for the core to decide a cell full after branches nested in a block that each fill it (lang.md 2.10)"]
fn branches_that_each_fill_the_cell_inside_a_block_leave_it_full() {
    let program = elaborated("nested_branches_fill", NESTED_BRANCHES_FILL);
    assert_eq!(program.check(&program.store), Ok(()));
}

#[test]
fn a_branch_that_leaves_the_cell_empty_inside_a_block_is_refused() {
    let program = elaborated_as("nested_one_branch", NESTED_ONE_BRANCH_FILLS, false);
    let f = program.function();
    refused_with(program.check(&program.store), f, Why::Content);
}
