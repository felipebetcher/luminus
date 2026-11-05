//! Cells of static memory in the kernel (`lang.md` 2.2, 2.15 and 4.2). The
//! programs are source, elaborated over the library of the repository. The
//! kernel accepts what the text allows: a cell written and read in `main`
//! through the access bound at its start, left at its `}`. Each refusal is
//! then one change made to the terms, as a checker that was wrong would
//! give them: a cell that starts with what its access does not say, an
//! access mentioned outside the start of `main`, and a call of
//! `memory.static` in a body.

use lus_core::ids::{GlobalId, Ix, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::{Signature, StaticCell};
use lus_core::store::TermStore;
use lus_core::term::{Term, Written};
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

const PRELUDE: &str = include_str!("../../../../../std/prelude.lus");
const MACHINE: &str = include_str!("../../../../../std/machine.lus");
const MEMORY: &str = include_str!("../../../../../std/memory.lus");
const GHOST: &str = include_str!("../../../../../std/logical.lus");
const EFFECTS: &str = include_str!("../../../../../std/effects.lus");

/// A cell, a function that takes its access and gives it back, three
/// functions that a test rewrites, and `main`.
const PROGRAM: &str = "\
(Event, Host, Blocking) = std.effects;
(Access, Pointer) = std.memory;
memory = std.memory;

public counter = memory.static(value = 0, T = u64);

fill = function (value: ghost u64, access: Access(counter, value)) -> (access: Access(counter, 7)) {
    mutable counter.dereference = 7;
};

keep = function (access: Access(counter, 0)) -> (access: Access(counter, 0)) {
    (access)
};

place = function (seed: u64) -> Pointer(u64) {
    counter
};

second = function (may: ghost Blocking, host: Host(.Nil)) -> (host: Host(_)) {
    (host)
};

public main = function (host: Host(.Nil)) -> (host: Host(_)) {
    before = counter.dereference;
    fill();
    after = counter.dereference;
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
    kernel_says_of(PROGRAM, &[], change)
}

/// The same of the program `text`, where the checker says exactly the
/// codes `said` and the kernel is asked all the same, as it would be by a
/// checker that did not say them.
fn kernel_says_of(text: &str, said: &[&str], change: Change) -> Vec<(String, Why)> {
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/logical.lus", GHOST),
        ("lib/effects.lus", EFFECTS),
        ("main.lus", text),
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
        let codes: Vec<String> = diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect();
        assert_eq!(codes, said, "{}", shown.join("\n"));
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
    assert!(store.overwrite_shared(whole, Term::Lam(telescope, body), Origin::CHECKER));
}

/// The cell is read and written in `main` through the access bound at its
/// start, a function takes that access and gives it back, and `main`
/// Writes `token` for both sides of the equation that is the type of the
/// field `same` of the one constructor of the former `name`, as a checker
/// that was wrong would give it.
fn mention_in_former(
    store: &mut TermStore,
    signature: &Signature,
    name: GlobalId,
    token: GlobalId,
) {
    let body = signature
        .global(name)
        .and_then(|decl| decl.body)
        .expect("the former has a body");
    let Some(Term::TypeCon(former)) = store.term(body) else {
        panic!("the global is no former");
    };
    let ctor = signature.type_con(former).expect("the former").ctors[0];
    let fields = signature.ctor(ctor).expect("the constructor").fields;
    let same = store.telescope(fields).expect("the fields")[1].ty;
    let Some(Term::App(head, args)) = store.term(same) else {
        panic!("the field is no equation");
    };
    let of = store.terms(args)[0];
    let token = store.add(Term::Global(token), Origin::CHECKER);
    let args = store.add_terms(&[of, token, token]);
    assert!(store.overwrite_shared(same, Term::App(head, args), Origin::CHECKER));
}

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
            .global(Known::MemoryStatic)
            .expect("the library declares `static`");
        let head = store.add(Term::Global(maker), Origin::CHECKER);
        let args = store.add_terms(&[cell.ty, cell.value]);
        let body = store.add(Term::App(head, args), Origin::CHECKER);
        rewrite(store, signature, place, body);
    });
    assert_eq!(refused, vec![("place".to_string(), Why::Static)]);
}

/// The access is bound at the start of `main` and of no other function:
/// a second function of the type of `main` that starts as `main` does
/// would hold a second access to the one cell. `main` binds its `Blocking` first, from nothing;
/// `second` takes one held at `ghost`, which is no resource, so the copy binds
/// that one at `ghost` and goes on to what is named here.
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
        let Some(Term::Let(first)) = store.term(body) else {
            panic!("`main` starts with no binding");
        };
        let mut data = store.let_data(first).expect("the binding");
        // `may`, the first parameter of `second`, past `host`, bound at `ghost`.
        data.value = store.add(Term::Var(Ix(1)), Origin::CHECKER);
        data.written = Written::Ghost;
        let binding = store.add_let(data);
        let body = store.add(Term::Let(binding), Origin::CHECKER);
        rewrite(store, signature, find("second"), body);
    });
    assert_eq!(refused, vec![("second".to_string(), Why::Static)]);
}

/// A record in a cell, a table that is a constant, and the address of an
/// element of the table.
const PLACES: &str = "\
(Event, Host) = std.effects;
(Access, Pointer) = std.memory;
memory = std.memory;

public Pair = type { Pair(left: u64, right: u64) };
public cell = memory.static(value = .Pair(left = 5, right = 6), T = Pair);
public table: Array(u64, 4) = [1, 2, 4, 8];

public element = function () -> Pointer(u64) {
    table[3].pointer
};
";

/// `main` writes a field of the cell through its address: the access is
/// cut, and the shell and the accesses to the fields are left.
const LEAVES_INSIDE: &str = "\
public main = function (host: Host(.Nil)) -> (host: Host(_)) {
    at = cell.left.pointer;
    mutable at.dereference = 9;
};
";

/// `main` is given a record that is in no cell of static memory, and cuts
/// the access to it the same way.
const LEAVES_OUTSIDE: &str = "\
external give: function () -> (at: Pointer(Pair), access: Access(at, .Pair(left = 1, right = 2)));

public main = function (host: Host(.Nil)) -> (host: Host(_)) {
    (at) = give();
    mutable at.left = 9;
};
";

/// `main` is given a cell that is no cell of static memory, and keeps the
/// access to it.
const LEAVES_A_CELL_OUTSIDE: &str = "\
external give: function () -> (at: Pointer(u64), access: Access(at, 7));

public main = function (host: Host(.Nil)) -> (host: Host(_)) {
    (at) = give();
};
";

/// The first call of `at_cell` in `term`, in the order of the text.
fn element_address(store: &TermStore, signature: &Signature, term: TermId) -> Option<TermId> {
    let node = store.term(term)?;
    if let Term::App(head, _) = node
        && let Some(Term::Global(called)) = store.term(head)
        && Some(called) == signature.builtins().global(Known::MemoryAtCell)
    {
        return Some(term);
    }
    let parts = match node {
        Term::Let(id) => {
            let data = store.let_data(id)?;
            vec![data.value, data.body]
        }
        Term::Lam(_, body) => vec![body],
        other => store.flat_parts(other)?,
    };
    parts
        .into_iter()
        .find_map(|part| element_address(store, signature, part))
}

/// Sets the index of the element address in the body of `element`.
fn set_index(store: &mut TermStore, signature: &Signature, element: GlobalId, index: u32) {
    let whole = signature
        .global(element)
        .and_then(|decl| decl.body)
        .expect("the function has a body");
    let at = element_address(store, signature, whole).expect("the body has an element address");
    let Some(Term::App(head, args)) = store.term(at) else {
        panic!("the address is no call");
    };
    let &[ty, length, array, old] = store.terms(args) else {
        panic!("`at_cell` takes four arguments");
    };
    assert!(matches!(store.term(old), Some(Term::Nat(_))));
    let number = store.add_nat(index.into());
    let number = store.add(Term::Nat(number), Origin::CHECKER);
    let args = store.add_terms(&[ty, length, array, number]);
    assert!(store.overwrite_shared(at, Term::App(head, args), Origin::CHECKER));
}

/// What the kernel says of the element address with that index.
fn element_at(index: u32) -> Vec<(String, Why)> {
    let text = format!("{PLACES}{LEAVES_INSIDE}");
    kernel_says_of(&text, &[], &move |store, signature, find| {
        set_index(store, signature, find("element"), index);
    })
}

/// The address of an element at a number inside the array is a value form
/// (`lang.md` 2.15): `at_cell` names it and nothing runs.
#[test]
fn an_element_address_inside_the_array_is_accepted() {
    assert_eq!(element_at(0), Vec::new());
    assert_eq!(element_at(3), Vec::new());
}

/// The length names no element: `index` owes an index below it, so that
/// no address inside a `Pointer` wraps (`lang.md` 2.10). The term is then a
/// call of `at_cell`, which is erased and does not run.
#[test]
fn an_element_address_at_the_end_or_past_it_is_refused() {
    assert_eq!(element_at(4), vec![("element".to_string(), Why::ErasedUse)]);
    assert_eq!(element_at(5), vec![("element".to_string(), Why::ErasedUse)]);
    assert_eq!(
        element_at(1000),
        vec![("element".to_string(), Why::ErasedUse)]
    );
}

/// The shell of a record in a cell of static memory, and the accesses to
/// its fields, are at addresses inside the cell: `main` may leave them
/// (`lang.md` 4.2).
#[test]
fn the_pieces_of_a_static_cell_are_left_by_main() {
    let text = format!("{PLACES}{LEAVES_INSIDE}");
    assert_eq!(kernel_says_of(&text, &[], &|_, _, _| {}), Vec::new());
}

/// The same pieces of a record that is in no cell of static memory are
/// not left: the checker says so, and the kernel says so too.
#[test]
fn the_pieces_of_a_record_outside_static_memory_are_not_left_by_main() {
    let text = format!("{PLACES}{LEAVES_OUTSIDE}");
    assert_eq!(
        kernel_says_of(&text, &["LUS4001"], &|_, _, _| {}),
        vec![("main".to_string(), Why::Marks)]
    );
}

/// Nor is the whole access to a cell that is no cell of static memory.
#[test]
fn an_access_outside_static_memory_is_not_left_by_main() {
    let text = format!("{PLACES}{LEAVES_A_CELL_OUTSIDE}");
    assert_eq!(
        kernel_says_of(&text, &["LUS4001"], &|_, _, _| {}),
        vec![("main".to_string(), Why::Marks)]
    );
}

/// No type mentions the access either: it stands at the start of `main`
/// and nowhere else (`lang.md` 4.2).
#[test]
fn the_access_mentioned_in_a_type_is_refused() {
    let text = format!(
        "{PROGRAM}\nSame = ghost type {{ Same(held: ghost Access(counter, 0), same: held == held) }};\n"
    );
    assert_eq!(kernel_says_of(&text, &[], &|_, _, _| {}), Vec::new());
    let refused = kernel_says_of(&text, &[], &|store, signature, find| {
        let access = cell_of(signature, find("counter")).access;
        mention_in_former(store, signature, find("Same"), access);
    });
    assert_eq!(refused, vec![("Same".to_string(), Why::Static)]);
}

/// A cell of static memory that holds a value used once, written in `main`.
/// `taken` says whether `main` takes it out again before its `}`.
fn holds_a_ticket(taken: bool) -> String {
    let end = match taken {
        true => "    .Ticket = slot.dereference;\n",
        false => "",
    };
    format!(
        "\
(Event, Host) = std.effects;
memory = std.memory;

public Ticket = linear type {{ public Ticket(number: u64) }};

public slot = memory.static(value = .Ticket(number = 0), T = Ticket);

public main = function (host: Host(.Nil)) -> (host: Host(_)) {{
    .Ticket = slot.dereference;
    mutable slot.dereference = .Ticket(number = 7);
{end}}};
"
    )
}

/// A cell of static memory does not end, so what it holds at the `}` of
/// `main` stays there: a value used once left in it would be dropped. The
/// checker says LUS4006, and the kernel refuses it too (`lang.md` 4.2).
#[test]
fn a_value_used_once_left_in_a_static_cell_by_main_is_refused() {
    assert_eq!(
        kernel_says_of(&holds_a_ticket(false), &["LUS4006"], &|_, _, _| {}),
        vec![("main".to_string(), Why::Dies)]
    );
}

/// Taken out before the `}`, the cell ends `main` empty, and `main` may
/// leave its access.
#[test]
fn a_static_cell_emptied_by_main_is_left() {
    assert_eq!(
        kernel_says_of(&holds_a_ticket(true), &[], &|_, _, _| {}),
        Vec::new()
    );
}
