//! A key of array type read in a type (`lang.md` 2.10, 2.15). Where a type
//! names the key, the array given to it is the list of its full cells,
//! `contents` of its values; the call itself holds the array as it is
//! written, a list literal, which fits `Array(T, n)` where its length is
//! `n`. A constant bound to a literal and given to a key computes to that
//! literal: the context binds it as a type reads it, and what runs reads
//! its values.
//!
//! Each program is elaborated over the library of the repository, and the
//! kernel is asked of the core the elaborator wrote. The checker refuses a
//! wrong program first, so each refusal is a program it accepts, with one
//! change made to its terms as a checker that was wrong would give them.

use lus_core::ids::{GlobalId, Origin, TermId};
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
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-array-keys-{name}-{}", std::process::id()));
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
        let find = |wanted: &str| {
            run.definitions()
                .iter()
                .map(|defined| defined.global)
                .find(|id| name_of(*id) == wanted)
                .unwrap_or_else(|| panic!("no `{wanted}` in the program"))
        };
        let mut store = cx.store().clone();
        change(&mut store, cx.signature(), &find);
        let some_value = |name| ctx.text_of(name) == "self";
        let answer = lus_kernel::check_program(
            &store,
            cx.signature(),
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

/// Every term under `term`, itself first, in the order they are written.
fn walk(store: &TermStore, signature: &Signature, term: TermId, out: &mut Vec<TermId>) {
    out.push(term);
    let node = store.term(term).expect("a term of the store");
    let children = lus_core::children::children(store, signature, node).expect("its children");
    for child in children {
        walk(store, signature, child.term, out);
    }
}

/// The `constant` nodes of the body of `id`, in the order they are written.
fn consts(store: &TermStore, signature: &Signature, id: GlobalId) -> Vec<TermId> {
    let body = signature
        .global(id)
        .and_then(|decl| decl.body)
        .expect("the definition has a body");
    let mut all = Vec::new();
    walk(store, signature, body, &mut all);
    all.into_iter()
        .filter(|term| matches!(store.term(*term), Some(Term::Const(..))))
        .collect()
}

/// A key of array type, read by the result type of its function, given a
/// literal.
const FIRST: &str = "\
first = function (indices: constant Array(u32, 4))
    -> (x: u32, same: .Initialized(x) == content_at(indices, 0)) {
    (x = indices[0])
};
given = function () -> u32 {
    (x) = first(indices = [7, 8, 9, 10]);
    x
};
";

#[test]
fn a_key_given_a_literal_is_the_list_of_its_full_cells_in_the_result() {
    let names = ["first", "given"];
    assert_eq!(
        kernel_says("literal", FIRST, &names, &|_, _, _| {}),
        Vec::new()
    );
}

/// The same key given a constant bound to the literal.
const BOUND: &str = "\
first = function (indices: constant Array(u32, 4))
    -> (x: u32, same: .Initialized(x) == content_at(indices, 0)) {
    (x = indices[0])
};
bound = function () -> u32 {
    k: constant Array(u32, 4) = [7, 8, 9, 10];
    (x) = first(indices = k);
    x
};
";

#[test]
fn a_constant_given_to_a_key_computes_to_its_literal() {
    let names = ["bound"];
    assert_eq!(
        kernel_says("bound", BOUND, &names, &|_, _, _| {}),
        Vec::new()
    );
    // The value form the call carries is `[8, 8, 9, 10]`, which `k` does
    // not compute to.
    let other = kernel_says("other-form", BOUND, &names, &|store, signature, find| {
        let held = consts(store, signature, find("bound"));
        let [node] = held.as_slice() else {
            panic!("one `constant` in `bound`: {held:?}");
        };
        let Some(Term::Const(term, form)) = store.term(*node) else {
            unreachable!("a `constant` was picked");
        };
        let Some(Term::List(elem, items)) = store.term(form) else {
            panic!("the value form is a literal: {:?}", store.term(form));
        };
        let mut items = store.terms(items).to_vec();
        let Some(Term::Integer(ty, number)) = store.term(items[0]) else {
            unreachable!("the first item is a number");
        };
        items[0] = store.add(Term::Integer(ty, number + 1), Origin::CHECKER);
        let items = store.add_terms(&items);
        let list = store.add(Term::List(elem, items), Origin::CHECKER);
        let origin = store.origin(*node).unwrap_or(Origin::CHECKER);
        assert!(store.overwrite_shared(*node, Term::Const(term, list), origin));
    });
    assert_eq!(other, vec![("bound".to_string(), Why::Const)]);
}

/// A proof over the key, decided by computing on it, and an extern whose
/// call is a term, bound by a pattern: the hypothesis of the `match` names
/// the call, and the literal in it fits the array.
const DECIDED: &str = "\
below = function (cells: List(Content(u32)), bound: Natural) -> Bool {
    match cells {
        .Nil { .Yes }
        .Prepend(cell, rest) {
            match cell {
                .Uninitialized { .No }
                .Initialized(p) {
                    match sub(bound, p) {
                        .Zero { .No }
                        .Successor(_) { self(rest, bound) }
                    }
                }
            }
        }
    }
};
external pick: function (
    indices: constant Array(u32, 4),
    v: u64,
    inside: below(indices, 8) == .Yes,
) -> (got: u32, same: .Initialized(got) == content_at(indices, 1));
picked = function (v: u64) -> u32 {
    (got, same = fact) = pick(v, indices = [0, 4, 1, 5]);
    got
};
";

#[test]
fn a_call_given_a_literal_names_it_in_a_proof_and_in_a_hypothesis() {
    let names = ["picked"];
    assert_eq!(
        kernel_says("decided", DECIDED, &names, &|_, _, _| {}),
        Vec::new()
    );
}
