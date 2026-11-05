//! The orders an atomic instruction admits (`lang.md` 4.10): a load releases
//! nothing, a store acquires nothing. An order is a key (2.15), so one that
//! rests on a key of the definition the call stands in is judged where that
//! definition is called, at each value its callers give.
//!
//! The programs are `examples/flag.lus` and forms of it. The checker refuses
//! a wrong order first, so each refusal is a program it accepts, with one
//! order changed in its terms as a checker that was wrong would give it.

use lus_core::ids::{CtorId, GlobalId, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::Term;
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Why;

/// The global of the program with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &Signature, Find) + Sync);

/// What the kernel refuses of the definitions named in `names`, of `text`
/// over the library of the repository, once `change` has rewritten its
/// terms. The elaborator and the passes over the core accept the program as
/// it is written.
fn kernel_says(name: &str, text: &str, names: &[&str], change: Change) -> Vec<(String, Why)> {
    kernel_given(name, text, names, None, change)
}

/// [`kernel_says`], with the kernel given the definitions of `given` alone
/// where it is set, and every one of the run where it is not.
fn kernel_given(
    name: &str,
    text: &str,
    names: &[&str],
    given: Option<&[&str]>,
    change: Change,
) -> Vec<(String, Why)> {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-orders-{name}-{}", std::process::id()));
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
        // The library comes first, so the program's own definition of a
        // name is the last one.
        let find = |wanted: &str| {
            run.definitions()
                .iter()
                .map(|defined| defined.global)
                .rfind(|id| name_of(*id) == wanted)
                .unwrap_or_else(|| panic!("no `{wanted}` in the program"))
        };
        let globals: Vec<GlobalId> = match given {
            Some(given) => given.iter().map(|wanted| find(wanted)).collect(),
            None => globals,
        };
        let mut store = cx.store().clone();
        change(&mut store, cx.signature(), &find);
        let some_value = |name| ctx.text_of(name) == "self";
        let mains = [find("main")];
        let answer = lus_kernel::check_program(
            &store,
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &mains,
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

/// The text of `examples/flag.lus`.
fn flag() -> String {
    let path = lus_testkit::repo_root().join("examples/flag.lus");
    std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()))
}

/// `text` with `from` written as `to`, once.
fn edited(text: &str, from: &str, to: &str) -> String {
    assert_eq!(text.matches(from).count(), 1, "`{from}` once in the text");
    text.replacen(from, to, 1)
}

/// The constructors of `MemoryOrder` of `atomic.lus`.
fn orders(signature: &Signature) -> [CtorId; 5] {
    let builtins = signature.builtins();
    [
        builtins.ctor(Known::AtomicOrderCtorRelaxed),
        builtins.ctor(Known::AtomicOrderCtorAcquire),
        builtins.ctor(Known::AtomicOrderCtorRelease),
        builtins.ctor(Known::AtomicOrderCtorAcquireRelease),
        builtins.ctor(Known::AtomicOrderCtorSequential),
    ]
    .map(|ctor| ctor.unwrap_or_else(|| panic!("the library declares every order")))
}

/// Gives `to` for the order `from` at every call of `callee` in the body of
/// `within`, as a checker that was wrong would write it.
fn give_order(
    store: &mut TermStore,
    signature: &Signature,
    within: GlobalId,
    callee: GlobalId,
    from: CtorId,
    to: CtorId,
) {
    let Some(body) = signature.global(within).and_then(|decl| decl.body) else {
        panic!("the global has a body");
    };
    let mut changed = 0;
    let mut todo = vec![body];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = store.term(at) else { continue };
        if let Term::App(head, args) = term
            && store.term(head) == Some(Term::Global(callee))
        {
            let list: Vec<TermId> = store.terms(args).to_vec();
            if list
                .iter()
                .any(|arg| store.term(*arg) == Some(Term::Ctor(from)))
            {
                let given = store.add(Term::Ctor(to), Origin::CHECKER);
                let made: Vec<TermId> = list
                    .iter()
                    .map(|arg| match store.term(*arg) {
                        Some(Term::Ctor(ctor)) if ctor == from => given,
                        _ => *arg,
                    })
                    .collect();
                let made = store.add_terms(&made);
                let origin = store.origin(at).unwrap_or(Origin::CHECKER);
                assert!(store.overwrite_shared(at, Term::App(head, made), origin));
                changed += 1;
            }
        }
        let children = lus_core::children::children(store, signature, term)
            .unwrap_or_else(|error| panic!("a term of the program: {error:?}"));
        todo.extend(children.iter().map(|child| child.term));
    }
    assert!(changed > 0, "a call that gives that order");
}

#[test]
fn the_orders_of_the_example_are_admitted() {
    // `lang.md` 4.10: a store at `.Release` and a load at `.Acquire`.
    let refused = kernel_says("flag", &flag(), &["set", "wait", "main"], &|_, _, _| {});
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_load_at_an_order_that_releases_is_refused() {
    // `lang.md` 4.10: a load admits `.Relaxed`, `.Acquire` and
    // `.Sequential`. `.AcquireRelease` acquires as `.Acquire` does, so the
    // types of the program stay as they were.
    let refused = kernel_says("load", &flag(), &["wait"], &|store, signature, find| {
        let [_, acquire, _, both, _] = orders(signature);
        let load = signature
            .builtins()
            .global(Known::AtomicLoad)
            .expect("`load`");
        give_order(store, signature, find("wait"), load, acquire, both);
    });
    assert_eq!(refused, vec![("wait".to_string(), Why::Order)]);
}

#[test]
fn a_store_at_an_order_that_acquires_is_refused() {
    // `lang.md` 4.10: a store admits `.Relaxed`, `.Release` and
    // `.Sequential`. `.AcquireRelease` releases as `.Release` does, so the
    // types of the program stay as they were.
    let refused = kernel_says("store", &flag(), &["set"], &|store, signature, find| {
        let [_, _, release, both, _] = orders(signature);
        let store_at = signature
            .builtins()
            .global(Known::AtomicStore)
            .expect("`store`");
        give_order(store, signature, find("set"), store_at, release, both);
    });
    assert_eq!(refused, vec![("set".to_string(), Why::Order)]);
}

/// `examples/flag.lus` with the order of the load a key of `wait`, which
/// `main` gives through `waits`, whose key is passed on to `wait`.
fn keyed_flag() -> String {
    let text = edited(
        &flag(),
        "    mask: Mask(thread, bound),\n) -> (stake, seen, mask) {",
        "    mask: Mask(thread, bound),\n    o: constant atomic.Order,\n) -> (stake, seen, mask) {",
    );
    let text = edited(
        &text,
        "atomic.load(at, order = .Acquire)",
        "atomic.load(at, order = o)",
    );
    let text = edited(
        &text,
        "    wait(at = done.pointer);",
        "    waits(at = done.pointer, o = .Acquire);",
    );
    let at = text.find("main = function").expect("`main` in the text");
    let (before, after) = text.split_at(at);
    format!(
        "{before}waits = function (\n\
         \x20   at: Pointer(u64),\n\
         \x20   id: Name,\n\
         \x20   name: Name,\n\
         \x20   thread: ThreadId,\n\
         \x20   bound: Bound,\n\
         \x20   shared: Invariant(name, Flag(at, id), .Atomic, 1),\n\
         \x20   above: Below(1, bound),\n\
         \x20   stake: Stake(name, _),\n\
         \x20   seen: Seen(at, id, _),\n\
         \x20   mask: Mask(thread, bound),\n\
         \x20   o: constant atomic.Order,\n\
         ) -> (stake, seen, mask) {{\n\
         \x20   wait(at, above = above, o = o)\n\
         }};\n\
         \n\
         {after}"
    )
}

#[test]
fn an_order_that_rests_on_a_key_is_judged_where_its_definition_is_called() {
    // `lang.md` 2.15, 4.10: `wait` is compiled once per value of `o`. Its
    // load is no error by itself, nor is `waits`, which passes `o` on: the
    // order is judged at `main`, which gives `.Acquire`, or
    // `.AcquireRelease` once changed.
    let text = keyed_flag();
    let names = ["wait", "waits", "main"];
    assert_eq!(
        kernel_says("keyed", &text, &names, &|_, _, _| {}),
        Vec::new()
    );
    let refused = kernel_says("keyed-release", &text, &names, &|store, signature, find| {
        let [_, acquire, release, _, _] = orders(signature);
        give_order(
            store,
            signature,
            find("main"),
            find("waits"),
            acquire,
            release,
        );
    });
    assert_eq!(refused, vec![("main".to_string(), Why::Order)]);
}

#[test]
fn an_order_is_judged_through_a_definition_the_kernel_was_not_given() {
    // `lang.md` 2.15, 4.10: the instance of `waits` at `.AcquireRelease` is
    // read wherever `waits` stands, so the order is judged at `main` when the
    // kernel is given `main` alone.
    let text = keyed_flag();
    let refused = kernel_given(
        "keyed-alone",
        &text,
        &["main"],
        Some(&["main"]),
        &|store, signature, find| {
            let [_, acquire, _, both, _] = orders(signature);
            give_order(store, signature, find("main"), find("waits"), acquire, both);
        },
    );
    assert_eq!(refused, vec![("main".to_string(), Why::Order)]);
}
