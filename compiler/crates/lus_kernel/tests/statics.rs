//! Cells of static memory in the kernel (`lang.md` 2.2, 2.15 and 4.2). The
//! programs are source, elaborated over the library of the repository. The
//! kernel accepts what the text allows: a cell written and read in `main`
//! through the access bound at its start, left at its `}`. Each refusal is
//! then one change made to the terms, as a checker that was wrong would
//! give them: a cell that starts with what its access does not say, an
//! access mentioned outside the start of `main`, and a call of
//! `memory.static` in a body.

use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::signature::{Signature, StaticCell};
use lus_core::store::TermStore;
use lus_core::term::Term;
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

const PRELUDE: &str = include_str!("../../../../std/prelude.lus");
const MACHINE: &str = include_str!("../../../../std/machine.lus");
const MEMORY: &str = include_str!("../../../../std/memory.lus");
const EFFECTS: &str = include_str!("../../../../std/effects.lus");

/// A cell, a function that takes its access and gives it back, three
/// functions that a test rewrites, and `main`.
const PROGRAM: &str = "\
(Host) = std.effects;
(Access, Ref) = std.memory;
memory = std.memory;

pub counter = memory.static(value = 0, T = u64);

fill = function (value: 0 u64, access: Access(counter, value)) -> (access: Access(counter, 7)) {
    mut counter.deref = 7;
};

keep = function (access: Access(counter, 0)) -> (access: Access(counter, 0)) {
    (access)
};

place = function (seed: u64) -> Ref(u64) {
    counter
};

second = function (host: Host) -> (host) {
    (host)
};

pub main = function (host: Host) -> (host) {
    before = counter.deref;
    fill();
    after = counter.deref;
};
";

/// The files of a run, held in memory.
struct Memory {
    map: MemoryFiles,
}

impl Files for Memory {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        self.map
            .get(path)
            .map(str::to_string)
            .ok_or(ReadError::NotFound)
    }

    fn identity(&self, path: &str) -> Option<String> {
        self.map.get(path)?;
        Some(memory_files::plain(path))
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let dir = memory_files::plain(dir);
        let prefix = format!("{dir}/");
        let mut found: Vec<String> = self
            .map
            .paths()
            .filter_map(|path| path.strip_prefix(prefix.as_str()))
            .filter(|rest| rest.ends_with(".lus"))
            .map(str::to_string)
            .collect();
        if found.is_empty() {
            return None;
        }
        found.sort();
        Some(found)
    }
}

/// The global of `main.lus` with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

/// What the kernel refuses of the program, each definition by its name
/// with the reason, once `change` has rewritten its terms. The elaborator
/// and the passes over the core accept the program as it is written.
fn kernel_says(change: Change) -> Vec<(String, Why)> {
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/effects.lus", EFFECTS),
        ("main.lus", PROGRAM),
    ]);
    let roots = vec![("std".to_string(), "lib".to_string())];
    let inputs = vec!["main.lus".to_string()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&Memory { map }, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let mut diagnostics = session.diagnostics().to_vec();
        diagnostics.extend(run.diagnostics().iter().cloned());
        diagnostics.extend(lus_elab::passes::run(&mut run));
        let shown: Vec<String> = diagnostics
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(shown.is_empty(), "{}", shown.join("\n"));
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        let name_of = |id: GlobalId| {
            cx.signature()
                .global(id)
                .map_or_else(String::new, |decl| ctx.text_of(decl.name))
        };
        let main = session.module_by_name("main");
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| Some(declared.module) == main)
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let find = |name: &str| {
            own.iter()
                .copied()
                .find(|id| name_of(*id) == name)
                .unwrap_or_else(|| panic!("no `{name}` in the program"))
        };
        let mut store = cx.store().clone();
        let mut signature = cx.signature().clone();
        change(&mut store, &mut signature, &find);
        let some_value = |name| ctx.text_of(name) == "self";
        // `main` is the definition of that name (`lang.md` 4.2).
        let mains = [find("main")];
        let answer = lus_kernel::check_program(
            &store,
            &signature,
            run.check_info(),
            &globals,
            &some_value,
            &mains,
        );
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .filter(|refusal| own.contains(&refusal.global))
            .map(|refusal| (name_of(refusal.global), refusal.why))
            .collect()
    })
}

/// What the definition `counter` made.
fn cell_of(signature: &Signature, counter: GlobalId) -> StaticCell {
    *signature
        .static_cell(counter)
        .expect("`counter` is a cell of static memory")
}

/// Replaces the body of the function `name` by `body`, under its binders.
fn rewrite(store: &mut TermStore, signature: &Signature, name: GlobalId, body: TermId) {
    let whole = signature
        .global(name)
        .and_then(|decl| decl.body)
        .expect("the function has a body");
    let Some(Term::Lam(telescope, _)) = store.term(whole) else {
        panic!("the function is no lambda");
    };
    assert!(store.overwrite(whole, Term::Lam(telescope, body), Origin::CHECKER));
}

/// The cell is read and written in `main` through the access bound at its
/// start, a function takes that access and gives it back, and `main`
/// leaves it at its `}`: nothing is refused.
#[test]
fn a_cell_used_through_its_access_is_accepted() {
    assert_eq!(kernel_says(&|_, _, _| {}), Vec::new());
}

/// The access says what the cell starts with. A cell that starts with
/// another value has an access the kernel does not read as its own.
#[test]
fn a_cell_that_starts_with_what_its_access_does_not_say_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let counter = find("counter");
        let mut cell = cell_of(signature, counter);
        let one = match store.term(cell.value) {
            Some(Term::Integer(ty, _)) => Term::Integer(ty, 1),
            Some(Term::U64(_)) => Term::U64(1),
            other => panic!("the cell starts with {other:?}, which is no literal"),
        };
        cell.value = store.add(one, Origin::CHECKER);
        signature.set_static(counter, cell).expect("the cell");
    });
    assert_eq!(refused, vec![("counter".to_string(), Why::Static)]);
}

/// What the cell starts with has the type the cell holds.
#[test]
fn a_cell_that_starts_with_a_value_of_another_type_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let counter = find("counter");
        let mut cell = cell_of(signature, counter);
        // A closed number of the checker, which is no `u64`.
        let three = store.add_nat(3u32.into());
        cell.value = store.add(Term::Nat(three), Origin::CHECKER);
        signature.set_static(counter, cell).expect("the cell");
    });
    assert_eq!(refused, vec![("counter".to_string(), Why::Mismatch)]);
}

/// The access is in scope in `main` and nowhere else: a function that
/// mentions it would hold a second access to the one cell.
#[test]
fn the_access_mentioned_outside_the_start_of_main_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let keep = find("keep");
        let access = cell_of(signature, find("counter")).access;
        let ty = signature.global(keep).expect("the function").ty;
        let Some(Term::Pi(_, result, _)) = store.term(ty) else {
            panic!("the function has a function type");
        };
        let token = store.add(Term::Global(access), Origin::CHECKER);
        let fields = store.add_terms(&[token]);
        let body = store.add(Term::Tuple(result, fields), Origin::CHECKER);
        rewrite(store, signature, keep, body);
    });
    assert_eq!(refused, vec![("keep".to_string(), Why::Static)]);
}

/// The call of `memory.static` stands as the value of a definition at the
/// top level, which is the cell: no body holds one.
#[test]
fn a_call_of_static_in_a_body_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let place = find("place");
        let cell = cell_of(signature, find("counter"));
        let maker = signature
            .builtins()
            .static_cell
            .expect("the library declares `static`");
        let head = store.add(Term::Global(maker), Origin::CHECKER);
        let args = store.add_terms(&[cell.ty, cell.value]);
        let body = store.add(Term::App(head, args), Origin::CHECKER);
        rewrite(store, signature, place, body);
    });
    assert_eq!(refused, vec![("place".to_string(), Why::Static)]);
}

/// The access is bound at the start of `main` and of no other function: a
/// second function of the type of `main` that starts as `main` does would
/// hold a second access to the one cell.
#[test]
fn the_access_bound_by_a_second_function_of_the_type_of_main_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let whole = signature
            .global(find("main"))
            .and_then(|decl| decl.body)
            .expect("`main` has a body");
        let Some(Term::Lam(_, body)) = store.term(whole) else {
            panic!("`main` is no lambda");
        };
        rewrite(store, signature, find("second"), body);
    });
    assert_eq!(refused, vec![("second".to_string(), Why::Static)]);
}
