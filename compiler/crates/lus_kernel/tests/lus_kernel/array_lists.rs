//! An array in an erased position is the list of the contents of its cells
//! (`lang.md` 2.10). A list literal bound as an `Array(T, n)` is
//! `contents` of its items where a type names it, and no other list. An
//! erased `Array(T, m)` in scope stands under a list function as any list
//! does, and its length is `m`. Two array types are one only where their
//! lengths are equal, and the checker writes the cast between them (3.4).
//!
//! Each program is elaborated over the library of the repository, and the
//! kernel is asked of the core the elaborator wrote. The checker refuses a
//! wrong program first, so each refusal is a program it accepts, with one
//! change made to its terms as a checker that was wrong would give them.

use lus_core::ids::{GlobalId, Ix, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{Form, Term};
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Why;

/// The global of the program with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

/// What the kernel refuses of the definitions named in `names`, of `text`
/// over the library of the repository, once `change` has rewritten its
/// terms. The elaborator and the passes over the core accept the program as
/// it is written.
fn kernel_says(name: &str, text: &str, names: &[&str], change: Change) -> Vec<(String, Why)> {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-array-lists-{name}-{}", std::process::id()));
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

/// Every term under `term`, itself first, in the order they are written.
fn walk(store: &TermStore, signature: &Signature, term: TermId, out: &mut Vec<TermId>) {
    out.push(term);
    let node = store.term(term).expect("a term of the store");
    let children = lus_core::children::children(store, signature, node).expect("its children");
    for child in children {
        walk(store, signature, child.term, out);
    }
}

/// Every term under `term`, itself first, in the order they are written,
/// with the node that holds it and its place among the parts of that node.
fn walk_held(
    store: &TermStore,
    signature: &Signature,
    (term, holder): (TermId, Option<(TermId, usize)>),
    out: &mut Vec<(TermId, Option<(TermId, usize)>)>,
) {
    out.push((term, holder));
    let node = store.term(term).expect("a term of the store");
    let children = lus_core::children::children(store, signature, node).expect("its children");
    for (place, child) in children.into_iter().enumerate() {
        walk_held(store, signature, (child.term, Some((term, place))), out);
    }
}

/// The terms under `term` that `wanted` picks, in the order they are
/// written.
fn picked(
    store: &TermStore,
    signature: &Signature,
    term: TermId,
    wanted: &dyn Fn(Term) -> bool,
) -> Vec<TermId> {
    let mut all = Vec::new();
    walk(store, signature, term, &mut all);
    all.into_iter()
        .filter(|id| store.term(*id).is_some_and(wanted))
        .collect()
}

/// The body of the definition `id`, or its type where it has none.
fn written(signature: &Signature, id: GlobalId) -> TermId {
    let decl = signature.global(id).expect("the definition is declared");
    decl.body.unwrap_or(decl.ty)
}

/// The bindings of the body of `id`, outermost first.
fn bindings(store: &TermStore, signature: &Signature, id: GlobalId) -> Vec<TermId> {
    let body = written(signature, id);
    picked(store, signature, body, &|term| matches!(term, Term::Let(_)))
}

/// Makes the number `from` under `term` the next number: the first one,
/// or the last one with `last`.
fn renumber(store: &mut TermStore, signature: &Signature, term: TermId, from: u64, last: bool) {
    let mut all = Vec::new();
    walk_held(store, signature, (term, None), &mut all);
    let numbers: Vec<_> = all
        .into_iter()
        .filter(|(term, _)| {
            matches!(store.term(*term), Some(Term::Integer(_, number)) if number == from)
        })
        .collect();
    let at = if last {
        numbers.last()
    } else {
        numbers.first()
    };
    let (at, holder) = *at.expect("the number is written there");
    let Some(Term::Integer(ty, _)) = store.term(at) else {
        unreachable!("an integer was picked");
    };
    // The node of the number may stand in other places too, so the node
    // that holds it here is written again with a new number at that place.
    let (holder, place) = holder.expect("the number is held");
    let number = store.add(Term::Integer(ty, from + 1), Origin::CHECKER);
    let node = store.term(holder);
    let (Some(Term::App(_, held)) | Some(Term::List(_, held))) = node else {
        unreachable!("a number held by {node:?}");
    };
    // The first part of a call or of a list is its head or its type.
    let mut parts = store.terms(held).to_vec();
    parts[place - 1] = number;
    let parts = store.add_terms(&parts);
    let rebuilt = match node {
        Some(Term::App(head, _)) => Term::App(head, parts),
        Some(Term::List(elem, _)) => Term::List(elem, parts),
        _ => unreachable!("a number held by {node:?}"),
    };
    let origin = store.origin(holder).unwrap_or(Origin::CHECKER);
    assert!(store.overwrite_shared(holder, rebuilt, origin));
}

/// `x` is a local array given a literal, and its cell is written with it.
/// The access that write leaves says the cell holds the literal, and
/// `touch` asks it to hold `contents([1, 2])`.
const TOUCHED: &str = "\
(Pointer, Access) = std.memory;
external touch: function (at: Pointer(Array(u64, 2)), access: Access(at, contents([1, 2], T = u64)))
    -> (access);
touched = function () -> u64 {
    x: Array(u64, 2) = [1, 2];
    touch(at = x.pointer);
    0
};
";

#[test]
fn a_list_literal_bound_as_an_array_is_the_contents_of_its_items_in_a_type() {
    // `lang.md` 2.10: the content of the cell of `x` is `[1, 2]` as the
    // list of its cells, every one full, which is `contents([1, 2])`.
    let names = ["touched"];
    assert_eq!(
        kernel_says("touched", TOUCHED, &names, &|_, _, _| {}),
        Vec::new()
    );
    // The literal is `[1, 3]`: the cell holds `contents([1, 3])`, which is
    // not what `touch` asks.
    let other = kernel_says("other-item", TOUCHED, &names, &|store, signature, find| {
        let x = bindings(store, signature, find("touched"))[0];
        let Some(Term::Let(id)) = store.term(x) else {
            unreachable!("a binding was picked");
        };
        let value = store.let_data(id).expect("the binding").value;
        assert!(matches!(store.term(value), Some(Term::List(..))));
        renumber(store, signature, value, 2, false);
    });
    assert_eq!(other, vec![("touched".to_string(), Why::Mismatch)]);
}

/// A type names the local array `x`, given a literal, beside the list its
/// items give.
const NAMED: &str = "\
named = function () -> Unit {
    x: Array(u64, 2) = [1, 2];
    fact: x == contents([1, 2], T = u64) = .Reflexivity;
    .Unit
};
";

#[test]
fn a_list_literal_named_by_a_type_is_no_other_list() {
    // `lang.md` 2.10: where a type names `x`, it is the list of the cells
    // of `[1, 2]`, and `.Reflexivity` proves it equal to `contents([1, 2])`. With
    // one item changed on either side, the two lists differ and `.Reflexivity`
    // proves nothing of them.
    let names = ["named"];
    assert_eq!(
        kernel_says("named", NAMED, &names, &|_, _, _| {}),
        Vec::new()
    );
    for (tag, last) in [("value", false), ("items", true)] {
        let refused = kernel_says(tag, NAMED, &names, &|store, signature, find| {
            let fact = bindings(store, signature, find("named"))[1];
            let Some(Term::Let(id)) = store.term(fact) else {
                unreachable!("a binding was picked");
            };
            let ty = store.let_data(id).expect("the binding").ty;
            renumber(store, signature, ty, 2, last);
        });
        assert_eq!(refused, vec![("named".to_string(), Why::Mismatch)], "{tag}");
    }
}

/// `append(cells, a)` of two erased arrays is the content of an array of
/// `natural_sum(n, m)` cells. The checker carries the proof of its length.
const JOINED: &str = "\
(Pointer, Access) = std.memory;
external joined: function (n: Natural, cells: ghost Array(u64, n), m: Natural, a: ghost Array(u64, m),
    at: Pointer(Array(u64, n + m))) -> (access: Access(at, append(cells, a)));
";

/// The one list given with the proof of its length in the type of `id`:
/// the form, the list and the proof.
fn sized(store: &TermStore, signature: &Signature, id: GlobalId) -> (TermId, TermId, TermId) {
    let ty = written(signature, id);
    let forms = picked(
        store,
        signature,
        ty,
        &|term| matches!(term, Term::Form(form) if matches!(store.form(form), Some(Form::Sized(..)))),
    );
    let [at] = forms.as_slice() else {
        panic!("one list carries its length: {forms:?}");
    };
    let Some(Term::Form(form)) = store.term(*at) else {
        unreachable!("a form was picked");
    };
    let Some(Form::Sized(list, proof)) = store.form(form) else {
        unreachable!("a sized list was picked");
    };
    (*at, list, proof)
}

#[test]
fn an_array_in_scope_under_a_list_function_is_the_list_of_its_cells() {
    // `lang.md` 2.10: `a: ghost Array(u64, m)` is the list of the contents of
    // its cells, so `append(cells, a)` is a list, and its length is
    // `natural_sum(n, m)` as any list's: the checker proves it and the list
    // carries the proof.
    let names = ["joined"];
    assert_eq!(
        kernel_says("joined", JOINED, &names, &|_, _, _| {}),
        Vec::new()
    );
    // The list with no proof: nothing converts `length(append(cells, a))`
    // to `natural_sum(n, m)`.
    let bare = kernel_says("bare", JOINED, &names, &|store, signature, find| {
        let (at, list, _) = sized(store, signature, find("joined"));
        let list = store.term(list).expect("the list");
        assert!(store.overwrite_shared(at, list, Origin::CHECKER));
    });
    assert_eq!(bare, vec![("joined".to_string(), Why::Mismatch)]);
    // The proof is of `append(cells, a)`, and the list is `append(cells,
    // cells)`.
    let other = kernel_says("other-list", JOINED, &names, &|store, signature, find| {
        let (_, list, _) = sized(store, signature, find("joined"));
        let Some(Term::App(_, args)) = store.term(list) else {
            panic!("the list is a call of `append`");
        };
        let [_, left, right] = *store.terms(args) else {
            panic!("`append` takes three arguments");
        };
        let left = store.term(left).expect("the left list");
        assert!(store.overwrite_shared(right, left, Origin::CHECKER));
    });
    assert_eq!(other, vec![("joined".to_string(), Why::Mismatch)]);
}

/// `a: ghost Array(u64, m)` is bound as an `Array(u64, n)`, and `same` proves
/// the lengths equal.
const GIVEN: &str = "\
given = function (n: Natural, m: Natural, a: ghost Array(u64, m), same: m == n) -> Unit {
    b: ghost Array(u64, n) = a;
    .Unit
};
";

/// The cast the checker wrote for the binding of `id`, and its arguments.
fn cast_of(store: &TermStore, signature: &Signature, id: GlobalId) -> (TermId, Vec<TermId>) {
    let b = bindings(store, signature, id)[0];
    let Some(Term::Let(data)) = store.term(b) else {
        unreachable!("a binding was picked");
    };
    let value = store.let_data(data).expect("the binding").value;
    let Some(Term::App(_, args)) = store.term(value) else {
        panic!("the value is a call of `cast`");
    };
    (value, store.terms(args).to_vec())
}

#[test]
fn an_array_in_scope_given_at_another_length_is_cast_by_the_checker() {
    // `lang.md` 3.4: `Array(u64, m)` and `Array(u64, n)` are one type only
    // where 3.1 proves `m` and `n` equal, and the checker writes the cast
    // of `a` with that proof.
    let names = ["given"];
    assert_eq!(
        kernel_says("given", GIVEN, &names, &|_, _, _| {}),
        Vec::new()
    );
    // `a` with no cast is no value of `Array(u64, n)`.
    let bare = kernel_says("uncast", GIVEN, &names, &|store, signature, find| {
        let (cast, args) = cast_of(store, signature, find("given"));
        let [_, _, _, _, value, _] = *args.as_slice() else {
            panic!("`cast` takes six arguments");
        };
        assert_eq!(store.term(value), Some(Term::Var(Ix(1))));
        assert!(store.overwrite_shared(cast, Term::Var(Ix(1)), Origin::CHECKER));
    });
    assert_eq!(bare, vec![("given".to_string(), Why::Mismatch)]);
    // A cast to `m`, its own length, gives an `Array(u64, m)` still.
    let own = kernel_says("own-length", GIVEN, &names, &|store, signature, find| {
        let (_, args) = cast_of(store, signature, find("given"));
        let [_, from, to, _, _, _] = *args.as_slice() else {
            panic!("`cast` takes six arguments");
        };
        let from = store.term(from).expect("the length of `a`");
        assert!(store.overwrite_shared(to, from, Origin::CHECKER));
    });
    assert_eq!(own, vec![("given".to_string(), Why::Mismatch)]);
}
