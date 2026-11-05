//! What the kernel reads of an open invariant inside a branch, and of the
//! size of a thread, on programs written as source over the library of the
//! repository.
//!
//! A branch reads the kind of an `Opened` as its `match` refines it
//! (`lang.md` 2.6): the rule of an atomic invariant (4.8) holds where the
//! kind is `.Atomic` there, and not where it is `.Local(thread)`. The cell
//! of a local is made and ended in the frame, which runs, so it is refused
//! while an `.Atomic` invariant is open (4.8, 2.10).
//!
//! A `Thread(R)` is the address of a block, one word by the table of
//! section 5, so it is held where a value in the program is: in a local, a
//! field of a record and an argument (3.3).
//!
//! The checker refuses a wrong program first, so each refusal is a program
//! it accepts, with one change made to its terms as a checker that was
//! wrong would give them.

use lus_core::children::children;
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::Term;
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Why;
use num_bigint::BigUint;

/// The global of the program with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

/// What the kernel refuses of the definitions named in `names`, of `text`
/// over the library of the repository, once `change` has rewritten its
/// terms. The elaborator and the passes over the core accept the program as
/// it is written.
fn kernel_says(name: &str, text: &str, names: &[&str], change: Change) -> Vec<(String, Why)> {
    kernel_says_past(name, text, names, change, &[])
}

/// [`kernel_says`], where the elaborator or the passes over the core may
/// report the codes `past` and still write the core the kernel is asked of.
fn kernel_says_past(
    name: &str,
    text: &str,
    names: &[&str],
    change: Change,
    past: &[&str],
) -> Vec<(String, Why)> {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-open-branches-{name}-{}", std::process::id()));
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
        let mut run = lus_elab::elaborate(&session);
        let mut said = session.diagnostics().to_vec();
        said.extend(run.diagnostics().iter().cloned());
        said.extend(lus_elab::passes::run(&mut run));
        let said: Vec<String> = said
            .iter()
            .filter(|diag| !past.contains(&diag.code.to_string().as_str()))
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(said.is_empty(), "{}", said.join("\n"));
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
        let find = |wanted: &str| {
            run.definitions()
                .iter()
                .map(|defined| defined.global)
                .find(|id| name_of(*id) == wanted)
                .unwrap_or_else(|| panic!("no `{wanted}` in the program"))
        };
        let mut store = cx.store().clone();
        let mut signature = cx.signature().clone();
        change(&mut store, &mut signature, &find);
        let some_value = |name| ctx.text_of(name) == "self";
        let answer = lus_kernel::check_program(
            &store,
            &signature,
            run.check_info(),
            &globals,
            &some_value,
            &[],
        );
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .map(|refusal| (name_of(refusal.global), refusal.why))
            .filter(|(name, _)| names.contains(&name.as_str()))
            .collect()
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// The body of the definition `id`.
fn body_of(signature: &Signature, id: GlobalId) -> TermId {
    signature
        .global(id)
        .and_then(|decl| decl.body)
        .expect("the definition has a body")
}

/// The first term under `term` that `wanted` picks, in the order of the
/// children of each node.
fn first_under(
    store: &TermStore,
    signature: &Signature,
    term: TermId,
    wanted: &dyn Fn(Term) -> bool,
) -> Option<TermId> {
    let node = store.term(term)?;
    if wanted(node) {
        return Some(term);
    }
    children(store, signature, node)
        .ok()?
        .into_iter()
        .find_map(|child| first_under(store, signature, child.term, wanted))
}

// ---- the kind of an `Opened` in a branch ------------------------------------------

/// What the programs of an invariant name of the library, the content of
/// the invariant, which holds an atomic cell, and `pick`, whose value is
/// `.Local` under `.Yes` and `.Atomic` under `.No`.
const INVARIANT: &str = "\
atomic = std.atomic;
invariant = std.invariant;
(Name) = std.logical;
(Pointer) = std.memory;
(ThreadId, Bound, Below, Mask, Kind, Invariant, Stake, Runs, Owed) = std.invariant;
(Phase, Write, Cell, Seen) = std.atomic;

Flag = free type { Yes, No };

pick = function (flag: Flag, thread: ThreadId) -> Kind {
    match flag {
        .Yes { .Local(thread) }
        .No { .Atomic }
    }
};

Held = function (at: Pointer(u64), id: Name, rule: function (value: u64) -> Phase) -> tracked Type {
    (value: ghost u64, w: Write, cell: Cell(at, id, rule, value, w))
};
";

/// The binders of a function that opens an invariant of the kind `kind`
/// over an atomic cell, and gives back what it took. What `open` and
/// `close` owe of the kind is a binder, so the same call stands whatever
/// the kind computes to.
fn binders(kind: &str) -> String {
    format!(
        "\x20   at: Pointer(u64),\n\
         \x20   id: Name,\n\
         \x20   rule: function (value: u64) -> Phase,\n\
         \x20   name: Name,\n\
         \x20   thread: ThreadId,\n\
         \x20   bound: Bound,\n\
         \x20   shared: Invariant(name, Held(at, id, rule), {kind}, 1),\n\
         \x20   above: Below(1, bound),\n\
         \x20   runs: Runs({kind}, thread),\n\
         \x20   objective: Owed({kind}, Objective(Held(at, id, rule))),\n\
         \x20   stake: Stake(name, _),\n\
         \x20   seen: Seen(at, id, _),\n\
         \x20   mask: Mask(thread, bound),\n"
    )
}

/// Two loads of the cell while the invariant is open.
const TWO_LOADS: &str = "\
            (saw = start) = atomic.in_none();
            invariant.open(handle = shared, above = above, runs = runs);
            (got = first, saw = here) = atomic.load(at, order = .Relaxed, saw = start);
            atomic.at_elimination(saw = here);
            (got = second, saw = there) = atomic.load(at, order = .Relaxed, saw = here);
            invariant.close(handle = shared, objective = objective);
            atomic.at_elimination(saw = there);
";

/// One load of the cell while the invariant is open.
const ONE_LOAD: &str = "\
            (saw = start) = atomic.in_none();
            invariant.open(handle = shared, above = above, runs = runs);
            (got = first, saw = here) = atomic.load(at, order = .Relaxed, saw = start);
            invariant.close(handle = shared, objective = objective);
            atomic.at_elimination(saw = here);
";

/// `twice` opens the invariant of the kind `pick(flag, thread)` in each
/// branch of a `match flag`: two loads under `.Yes`, one under `.No`.
fn picked() -> String {
    format!(
        "{INVARIANT}\n\
         twice = function (\n\
         \x20   flag: Flag,\n\
         {}\
         ) -> (stake, seen, mask) {{\n\
         \x20   match flag {{\n\
         \x20       .Yes {{\n{TWO_LOADS}\x20       }}\n\
         \x20       .No {{\n{ONE_LOAD}\x20       }}\n\
         \x20   }}\n\
         }};\n",
        binders("pick(flag, thread)")
    )
}

/// Swaps the bodies of the two branches of the first `match` in the body of
/// `id`. Neither branch binds a field, and each holds one hypothesis, so
/// each body reads the same variables in the other branch.
fn swap_branches(store: &mut TermStore, signature: &Signature, id: GlobalId) {
    let body = body_of(signature, id);
    let at = first_under(store, signature, body, &|node| {
        matches!(node, Term::Match(_))
    })
    .expect("a match");
    let Some(Term::Match(matched)) = store.term(at) else {
        unreachable!("the term is a match");
    };
    let data = store.match_data(matched).expect("the match");
    let branches = store.branches(data.branches).to_vec();
    let [yes, no] = branches.as_slice() else {
        panic!("two branches");
    };
    let (first, second) = (yes.body, no.body);
    let (one, other) = (
        store.term(first).expect("a body"),
        store.term(second).expect("a body"),
    );
    assert!(store.overwrite_shared(first, other, Origin::CHECKER));
    assert!(store.overwrite_shared(second, one, Origin::CHECKER));
}

#[test]
fn the_kind_of_an_opened_is_read_where_a_branch_refines_it() {
    // `lang.md` 2.6, 4.8: under `.Yes` the kind is `pick(.Yes, thread)`,
    // `.Local(thread)`, and the `Opened` is held across two loads. Under
    // `.No` it is `.Atomic`, which admits one.
    let text = picked();
    let names = ["twice"];
    assert_eq!(
        kernel_says("picked", &text, &names, &|_, _, _| {}),
        Vec::new()
    );
    let swapped = kernel_says("swapped", &text, &names, &|store, signature, find| {
        swap_branches(store, signature, find("twice"));
    });
    assert_eq!(swapped, vec![("twice".to_string(), Why::Atomic)]);
}

// ---- the cell of a local while an invariant is open ------------------------------

/// `under` makes the cell of a local while the invariant of the kind
/// `owner(thread)` is open, and `after` makes it after the close. `owner`
/// is `.Local(thread)`; `anyone` is `.Atomic`.
fn framed() -> String {
    let opened = "\
\x20   (saw = start) = atomic.in_none();
\x20   invariant.open(handle = shared, above = above, runs = runs);
\x20   (got = first, saw = here) = atomic.load(at, order = .Relaxed, saw = start);
";
    let closed = "\
\x20   invariant.close(handle = shared, objective = objective);
\x20   atomic.at_elimination(saw = here);
";
    let cell = "\
\x20   copy: u64 = first;
\x20   spot = copy.pointer;
";
    let kinds = "\
owner = function (thread: ThreadId) -> Kind { .Local(thread) };
anyone = function (thread: ThreadId) -> Kind { .Atomic };
";
    let binders = binders("owner(thread)");
    format!(
        "{INVARIANT}{kinds}\n\
         under = function (\n{binders}) -> (stake, seen, mask) {{\n{opened}{cell}{closed}}};\n\
         after = function (\n{binders}) -> (stake, seen, mask) {{\n{opened}{closed}{cell}}};\n"
    )
}

/// Makes the body of the definition `from` the body of `to`.
fn same_body(store: &mut TermStore, signature: &Signature, from: GlobalId, to: GlobalId) {
    let given = store.term(body_of(signature, to)).expect("the body");
    assert!(store.overwrite_shared(body_of(signature, from), given, Origin::CHECKER));
}

#[test]
fn the_cell_of_a_local_is_refused_while_an_atomic_invariant_is_open() {
    // `lang.md` 4.8, 2.10: the cell of a local is made in the frame, which
    // runs. A `.Local` invariant admits it while it is open; an `.Atomic`
    // one admits it only after the close.
    let text = framed();
    let names = ["under", "after"];
    assert_eq!(
        kernel_says("framed", &text, &names, &|_, _, _| {}),
        Vec::new()
    );
    let atomic = kernel_says("framed-atomic", &text, &names, &|store, signature, find| {
        same_body(store, signature, find("owner"), find("anyone"));
    });
    assert_eq!(atomic, vec![("under".to_string(), Why::Atomic)]);
}

// ---- a thread held where a value is -----------------------------------------------

/// A `Thread(u64)` in an argument, in a local, in a local with an address
/// and in a field of a record, and what the table of section 5 gives its
/// size.
const THREADS: &str = "\
(Thread, join) = std.threads;
(Event, Host, Blocking) = std.effects;
(size) = std.memory;

Pair = linear type { public Pair(thread: Thread(u64), count: u64) };

hold = function (thread: Thread(u64), count: u64) -> Pair {
    kept: Thread(u64) = thread;
    .Pair(thread = kept, count)
};

parked = function (thread: Thread(u64), done: List(Event), host: Host(done), may: Blocking)
    -> (may, host: Host(append(_, done)), result: u64) {
    slot: Thread(u64) = thread;
    spot = slot.pointer;
    (result = got) = join(thread = slot);
    (result = got)
};

ends = function (pair: Pair, done: List(Event), host: Host(done), may: Blocking)
    -> (may, host: Host(append(_, done)), result: u64) {
    .Pair(thread = made, count = n) = pair;
    (result = got) = join(thread = made);
    (result = got)
};

word = function () -> size(Thread(u64)) == 8 { .Reflexivity };
paired = function () -> size(Pair) == 16 { .Reflexivity };
maybe = function () -> size(Option(Thread(u64))) == 8 { .Reflexivity };
laid = function () -> layout(Thread(u64)) == .Scalar(.Address, 8, 8) { .Reflexivity };
";

#[test]
fn a_thread_is_held_in_an_argument_a_local_and_a_field() {
    // `lang.md` 3.3, section 5: a `Thread(R)` is a declared type of the
    // backend's table, one word aligned to the word, so the cell of a local
    // holds one and a record of one and a `u64` is two words. `Option` of
    // one is one word: zero for `.None`.
    let names = ["hold", "parked", "ends", "word", "paired", "maybe", "laid"];
    assert_eq!(
        kernel_says("threads", THREADS, &names, &|_, _, _| {}),
        Vec::new()
    );
}

/// Makes the first number `from` in the type of the definition `id` the
/// number `to`.
fn renumbered(store: &mut TermStore, signature: &Signature, id: GlobalId, from: u32, to: u32) {
    let ty = signature.global(id).expect("declared").ty;
    let from = BigUint::from(from);
    let at = first_under(
        store,
        signature,
        ty,
        &|node| matches!(node, Term::Nat(number) if store.nat(number) == Some(&from)),
    )
    .expect("the number");
    let number = store.add_nat(BigUint::from(to));
    assert!(store.overwrite_shared(at, Term::Nat(number), Origin::CHECKER));
}

#[test]
fn the_size_of_a_thread_is_the_word_of_the_table() {
    // `lang.md` section 5: the table gives a `Thread(R)` eight bytes, so
    // `.Reflexivity` proves no other size of it, nor of a record that holds one.
    for (name, from, to) in [("word", 8, 4), ("paired", 16, 12), ("maybe", 8, 16)] {
        let refused = kernel_says(name, THREADS, &[name], &|store, signature, find| {
            renumbered(store, signature, find(name), from, to);
        });
        assert_eq!(refused, vec![(name.to_string(), Why::Mismatch)], "{name}");
    }
}
