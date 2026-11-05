//! What is chosen at compile time belongs to a definition (`lang.md` 2.15): a
//! key, a `Type` binder or a binder of a family of types, of a function that
//! runs, stands on the first binders of a definition at the top level or of a
//! declared function, which is what is compiled once per choice. On a lambda
//! or a local function it is refused. A function type with one may be
//! written, but no value of it is in the program: a binder, a binding or a
//! result in the program of a type that holds one, itself or in a field at
//! any depth, is refused. A call through a function value has no definition
//! to copy, so nothing could choose.
//!
//! The checker refuses each such program first, so each refusal is a
//! program it accepts, with one change made to its terms as a checker that
//! was wrong would give them: the binder `m` of one kind of function made a
//! key.

use lus_core::ids::{GlobalId, Ix, Name, Origin, TelescopeId, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{Binder, PiClass, Term};
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Why;

/// The text of a name of the program.
type Text<'a> = &'a dyn Fn(Name) -> String;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &Signature, Text) + Sync);

/// What the kernel refuses of the definitions named in `names`, of `text`
/// over the library of the repository, once `change` has rewritten its
/// terms. The elaborator and the passes over the core accept the program as
/// it is written.
fn kernel_says(name: &str, text: &str, names: &[&str], change: Change) -> Vec<(String, Why)> {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-key-places-{name}-{}", std::process::id()));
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
        let mut store = cx.store().clone();
        change(&mut store, cx.signature(), &|name| ctx.text_of(name));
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

/// Which functions a change makes the binder `m` a key of. A local function
/// that does not call itself is a lambda in the core.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Of {
    /// A function type.
    Pi,
    /// A lambda.
    Lam,
}

/// The binders of `telescope` with the one named `m` made a key, when it
/// has one.
fn keyed(store: &mut TermStore, text: Text, telescope: TelescopeId) -> Option<TelescopeId> {
    let mut binders: Vec<Binder> = store.telescope(telescope)?.to_vec();
    let at = binders.iter().position(|binder| text(binder.name) == "m")?;
    binders[at].key = true;
    Some(store.add_telescope(&binders))
}

/// Makes the binder `m` a key in every function of the kinds `of` that has
/// one, as the checker would have written it.
fn key_on_m(store: &mut TermStore, text: Text, of: &[Of]) {
    let mut changed = 0;
    for index in 0..store.term_count() {
        let id = TermId::new(index);
        let made = match store.term(id) {
            Some(Term::Pi(telescope, result, class)) if of.contains(&Of::Pi) => {
                keyed(store, text, telescope).map(|keyed| Term::Pi(keyed, result, class))
            }
            Some(Term::Lam(telescope, body)) if of.contains(&Of::Lam) => {
                keyed(store, text, telescope).map(|keyed| Term::Lam(keyed, body))
            }
            _ => None,
        };
        if let Some(made) = made {
            assert!(store.overwrite_shared(id, made, Origin::CHECKER));
            changed += 1;
        }
    }
    assert!(changed > 0, "the program has a binder `m` of that kind");
}

/// The refusals of a program, each as the name of its global and why.
type Refused = Vec<(String, Why)>;

/// The refusal of `f` that what is chosen out of its place gives.
fn misplaced() -> Refused {
    vec![("f".to_string(), Why::Chosen)]
}

/// What the kernel says of `text` as the checker wrote it, and once the
/// binder `m` of the functions of the kinds `of` is a key.
fn keyed_says(name: &str, text: &str, of: &[Of]) -> (Refused, Refused) {
    let written = kernel_says(name, text, &["f"], &|_, _, _| {});
    let keyed = kernel_says(&format!("{name}-key"), text, &["f"], &|store, _, text| {
        key_on_m(store, text, of);
    });
    (written, keyed)
}

#[test]
fn a_key_of_a_definition_at_the_top_level_is_chosen_at_each_call() {
    // `lang.md` 2.15: `pick` is compiled once per value of `n`, here two.
    let text = "pick = function (n: constant u64, x: u64) -> u64 { xor(a = n, b = x).result };\n\
                f = function (a: u64) -> u64 {\n\
                \x20   one = pick(x = a, n = 1);\n\
                \x20   two = pick(x = a, n = 2);\n\
                \x20   xor(a = one, b = two).result\n\
                };\n";
    assert_eq!(
        kernel_says("top", text, &["pick", "f"], &|_, _, _| {}),
        Vec::new()
    );
}

#[test]
fn a_lambda_or_a_local_function_with_a_key_is_refused() {
    // `lang.md` 2.15: such a function is compiled with the definition it
    // stands in, so nothing could choose.
    let local = "f = function (n: u64) -> u64 {\n\
                 \x20   same = function (m: u64) -> u64 { m };\n\
                 \x20   same(m = n)\n\
                 };\n";
    let lambda = "f = function (n: u64) -> u64 {\n\
                  \x20   same: function (m: u64) -> u64 = function (m) { m };\n\
                  \x20   same(m = n)\n\
                  };\n";
    assert_eq!(
        keyed_says("local", local, &[Of::Lam]),
        (Vec::new(), misplaced())
    );
    assert_eq!(
        keyed_says("lambda", lambda, &[Of::Lam]),
        (Vec::new(), misplaced())
    );
}

#[test]
fn a_parameter_of_a_function_type_with_a_key_is_refused() {
    // `lang.md` 2.15: a call through `k` would be through a value, with no
    // copy of a definition behind it to choose.
    let text = "f = function (k: function (m: u64) -> u64, n: u64) -> u64 { k(m = n) };\n";
    assert_eq!(
        keyed_says("parameter", text, &[Of::Pi]),
        (Vec::new(), misplaced())
    );
}

#[test]
fn a_binding_of_a_function_type_with_a_key_is_refused() {
    let text = "f = function (n: u64) -> u64 {\n\
                \x20   same: function (m: u64) -> u64 = function (m) { m };\n\
                \x20   same(m = n)\n\
                };\n";
    assert_eq!(
        keyed_says("binding", text, &[Of::Pi]),
        (Vec::new(), misplaced())
    );
}

#[test]
fn a_record_that_holds_a_function_type_with_a_key_at_depth_is_refused() {
    // `lang.md` 2.15: a field at any depth of a value in the program.
    let text = "Inner = type { Inner(g: function (m: u64) -> u64) };\n\
                Outer = type { Outer(inner: Inner) };\n\
                f = function (o: Outer, n: u64) -> u64 {\n\
                \x20   .Outer(inner) = o;\n\
                \x20   .Inner(g) = inner;\n\
                \x20   g(m = n)\n\
                };\n";
    assert_eq!(
        keyed_says("record", text, &[Of::Pi]),
        (Vec::new(), misplaced())
    );
}

#[test]
fn a_function_a_definition_gives_back_with_a_key_is_refused() {
    let text = "Step = function (m: u64) -> u64;\n\
                f = function (n: u64) -> Step { function (m) { m } };\n";
    assert_eq!(
        keyed_says("curried", text, &[Of::Pi, Of::Lam]),
        (Vec::new(), misplaced())
    );
}

/// Makes every function type written `ghost function` with a binder named `T`
/// one that runs: a value of it, held at `ghost` before, is then in the program.
fn made_to_run(store: &mut TermStore, text: Text) {
    let mut changed = 0;
    for index in 0..store.term_count() {
        let id = TermId::new(index);
        let Some(Term::Pi(telescope, result, PiClass::Zero)) = store.term(id) else {
            continue;
        };
        let names_t = store
            .telescope(telescope)
            .is_some_and(|binders| binders.iter().any(|binder| text(binder.name) == "T"));
        if names_t {
            let made = Term::Pi(telescope, result, PiClass::Computed);
            assert!(store.overwrite_shared(id, made, Origin::CHECKER));
            changed += 1;
        }
    }
    assert!(
        changed > 0,
        "the program has a `ghost function` that binds `T`"
    );
}

#[test]
fn a_function_type_with_a_type_binder_holds_no_value_in_the_program() {
    // `lang.md` 2.15: held at `ghost`, `k` is only mentioned; in the program, a
    // call through it would have to choose `T` with no definition to copy.
    let text = "f = function (k: ghost function (T: Type, x: T) -> T, a: u64) -> u64 { a };\n";
    assert_eq!(
        kernel_says("type-binder", text, &["f"], &|_, _, _| {}),
        Vec::new()
    );
    let refused = kernel_says("type-binder-held", text, &["f"], &|store, _, text| {
        made_to_run(store, text);
    });
    assert_eq!(refused, misplaced());
}

/// Gives the key at `place`, at each call a local function makes of its
/// own name, the literal `0` in place of the binder it passes on.
fn key_changed_in_self_calls(store: &mut TermStore, signature: &Signature, place: usize) {
    let mut calls = Vec::new();
    for index in 0..store.term_count() {
        let Some(Term::Fix(id)) = store.term(TermId::new(index)) else {
            continue;
        };
        let Some(data) = store.fix_data(id) else {
            continue;
        };
        // The body stands under the binders and then the name, the
        // variable `ghost` there.
        let mut todo = vec![(data.body, 0u32)];
        while let Some((at, under)) = todo.pop() {
            let Some(term) = store.term(at) else { continue };
            if let Term::App(head, args) = term
                && store.term(head) == Some(Term::Var(Ix(under)))
            {
                calls.push((at, head, store.terms(args).to_vec()));
            }
            let children = lus_core::children::children(store, signature, term)
                .unwrap_or_else(|error| panic!("a term of the program: {error:?}"));
            todo.extend(
                children
                    .iter()
                    .map(|child| (child.term, under + child.binders)),
            );
        }
    }
    assert!(!calls.is_empty(), "a local function calls its own name");
    let zero = store.add_nat(num_bigint::BigUint::from(0u32));
    let zero = store.add(Term::Nat(zero), Origin::CHECKER);
    for (at, head, mut args) in calls {
        args[place] = zero;
        let args = store.add_terms(&args);
        assert!(store.overwrite_shared(at, Term::App(head, args), Origin::CHECKER));
    }
}

#[test]
fn the_function_of_an_inferred_fuel_passes_the_keys_of_its_definition_on() {
    // `lang.md` 2.15: the function that carries the fuel the checker infers
    // (2.8) makes the choices of `f` again and is compiled with `f`, once
    // per value of `k`. A call of it that gives `k` another value would
    // need another copy, which nothing makes.
    let text = "f: function (x: u64, k: constant Natural) -> u64;\n\
                f = function (x: u64, k: constant Natural) -> u64 {\n\
                \x20   match x == 0 { .Yes { x } .No { f(x = x - 1, k = k) } }\n\
                };\n";
    assert_eq!(kernel_says("fuel", text, &["f"], &|_, _, _| {}), Vec::new());
    let refused = kernel_says("fuel-changed", text, &["f"], &|store, signature, _| {
        key_changed_in_self_calls(store, signature, 1);
    });
    assert_eq!(refused, misplaced());
}
