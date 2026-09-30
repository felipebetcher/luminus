//! The content discipline (`lang.md` 2.10) on programs the elaborator made:
//! each is accepted as made, and a change to one twin binding in it is
//! refused, or accepted when it is the forget of a copyable content.

use std::path::PathBuf;

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{LetData, Term};
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::{Refusal, Why};

/// `memory` as far as a cell needs it: the regions and the pointer.
const MEMORY: &str = "\
pub extern Region: 0 Type;
pub extern heap: Region;
pub extern static: Region;
pub extern Ptr: function (T: 1 Type, id: Region = heap) -> 1 Type;
";

/// The records and the functions the programs use.
const HEAD: &str = "\
(Ptr, static) = std.memory;

pub Node = type { pub Node(item: u64, next: u64) };
pub Held = 1 type { pub Held(item: u64) };
pub extern consume: function (h: Held) -> u64;
";

/// One elaborated program: its core, the answers of the checker, and its
/// globals; the function under test is the last one written.
struct Program {
    store: TermStore,
    signature: Signature,
    info: CheckInfo,
    globals: Vec<GlobalId>,
}

impl Program {
    fn function(&self) -> GlobalId {
        match self.globals.last() {
            Some(id) => *id,
            None => panic!("the program has no global"),
        }
    }

    fn check(&self, store: &TermStore) -> Result<(), Vec<Refusal>> {
        lus_kernel::check(store, &self.signature, &self.info, &self.globals)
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
        let mut globals = Vec::new();
        for declared in run.declared() {
            globals.extend((declared.globals.0..declared.globals.1).map(GlobalId::new));
        }
        Program {
            store,
            signature,
            info,
            globals,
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
        ("loop", LOOP),
    ] {
        let program = elaborated(name, text);
        assert_eq!(program.check(&program.store), Ok(()), "{name}");
    }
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
