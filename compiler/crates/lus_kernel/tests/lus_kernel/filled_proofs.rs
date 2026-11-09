//! The proofs of `Filled` the checker writes (`lang.md` 3.1), as the kernel
//! types them. A program over the library has holes of `Filled` at arrays;
//! the kernel accepts the proofs the checker wrote, and refuses each one
//! put in the place of a proof: the lemma of a type with no array, `held`
//! of a value that is not in hand, and `.Unit`.

use std::path::PathBuf;

use lus_elab::{DiskFiles, collect, load};
use lus_term::check::CheckInfo;
use lus_term::ids::{DecidedId, GlobalId, Name, Origin, TermId};
use lus_term::library::Known;
use lus_term::signature::Signature;
use lus_term::store::{Evidence, TermStore};
use lus_term::term::{SOME_VALUE, Term};

struct Program {
    store: TermStore,
    signature: Signature,
    info: CheckInfo,
    globals: Vec<GlobalId>,
    names: Vec<String>,
}

/// The program `program`, elaborated over the library of the repository:
/// holes of `Filled` at arrays, cells written out, a list of values, and two
/// lists side by side.
fn program() -> Program {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-filled-proofs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let main: PathBuf = dir.join("main.lus");
    std::fs::write(&main, lus_testkit::program!("program")).expect("the program written");
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![main.to_string_lossy().into_owned()];
    let mut session = load(&DiskFiles, &roots, &inputs);
    collect(&mut session);
    let mut run = lus_elab::elaborate(&session);
    let _ = lus_elab::passes::run(&mut run);
    let cx = run.ctx().cx();
    let globals = run
        .declared()
        .iter()
        .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
        .collect();
    Program {
        store: cx.store().clone(),
        signature: cx.signature().clone(),
        info: run.check_info().clone(),
        globals,
        names: run.ctx().name_texts().to_vec(),
    }
}

impl Program {
    fn check(&self, store: &TermStore) -> bool {
        let some_value = |name: Name| {
            self.names
                .get(name.0 as usize)
                .is_some_and(|text| text == SOME_VALUE)
        };
        lus_kernel::check_program(
            store,
            &self.signature,
            &self.info,
            &self.globals,
            &some_value,
            &[],
        )
        .is_ok()
    }

    /// The decided holes the terms of the program reach. Where the end of a
    /// block names a level anew, a hole it holds is written again under the
    /// new levels (`lang.md` 1.4), and the one it was written as stays in
    /// the store, held by no term.
    fn held_holes(&self) -> Vec<DecidedId> {
        let mut todo: Vec<TermId> = Vec::new();
        for &global in &self.globals {
            if let Some(decl) = self.signature.global(global) {
                todo.push(decl.ty);
                todo.extend(decl.body());
            }
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut found = std::collections::BTreeSet::new();
        while let Some(term) = todo.pop() {
            if !seen.insert(term) {
                continue;
            }
            let Some(node) = self.store.term(term) else {
                continue;
            };
            if let Term::Decided(id) = node
                && let Some(data) = self.store.decided(id)
            {
                found.insert(id);
                todo.push(data.goal);
                todo.extend(self.store.terms(data.hypotheses).iter().copied());
            }
            let _ =
                lus_term::children::each_child(&self.store, &self.signature, node, &mut |child| {
                    todo.push(child.term);
                });
        }
        found.into_iter().collect()
    }

    /// Each decided hole of the program whose evidence is a term, with that
    /// term and the `T` and the value of its goal `Filled(T, value)`,
    /// written under the binders of the goal.
    fn proofs(&self) -> Vec<(TermId, TermId, TermId)> {
        let filled = self.signature.builtins().global(Known::PreludeFilled);
        let mut found = Vec::new();
        for id in self.held_holes() {
            let Some(data) = self.store.decided(id) else {
                continue;
            };
            let evidence = data.certificate.and_then(|id| self.store.evidence(id));
            let Some(Evidence::Term(proof)) = evidence else {
                continue;
            };
            let mut goal = data.goal;
            while let Some(Term::Pi(_, body, _)) = self.store.term(goal) {
                goal = body;
            }
            let Some(Term::App(head, args)) = self.store.term(goal) else {
                continue;
            };
            if !matches!(self.store.term(head), Some(Term::Global(id, ..)) if Some(id) == filled) {
                continue;
            }
            if let [of, value] = self.store.terms(args) {
                found.push((*proof, *of, *value));
            }
        }
        found
    }
}

/// `head(arguments)` added to `store`.
fn call(store: &mut TermStore, head: Term, args: &[TermId]) -> Term {
    let head = store.add(head, Origin::CHECKER);
    let args = store.add_terms(args);
    Term::App(head, args)
}

#[test]
fn the_proofs_the_checker_wrote_are_accepted_and_others_are_refused() {
    let program = program();
    assert!(program.check(&program.store), "the program as written");
    let proofs = program.proofs();
    assert!(proofs.len() >= 3, "{} proofs of `Filled`", proofs.len());
    let builtins = *program.signature.builtins();
    let (Some(no_array), Some(held), Some(has_array), Some(layout), Some(unit)) = (
        builtins.global(Known::PreludeValueWithoutArrayIsFilled),
        builtins.global(Known::PreludeHeld),
        builtins.global(Known::PreludeHasArray),
        builtins.global(Known::PreludeLayoutOf),
        builtins.ctor(Known::PreludeUnitUnit),
    ) else {
        panic!("the prelude declares the steps of `Filled`");
    };
    let (Some(eq), Some(no)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.ctor(Known::PreludeBoolNo),
    ) else {
        panic!("the prelude declares `Equal` and `Bool`");
    };
    let refl = program
        .signature
        .type_con(eq)
        .and_then(|decl| decl.ctors.first().copied());
    let bool_type = program.signature.ctor(no).map(|decl| decl.type_con);
    let (Some(refl), Some(bool_type)) = (refl, bool_type) else {
        panic!("`Reflexivity` and `Bool`");
    };
    for (proof, of, value) in proofs {
        // `value_without_array_is_filled(T, value, .Reflexivity)`: `has_array(layout(T))` is
        // `.Yes` at an array, so `.Reflexivity` proves nothing of it.
        let mut store = program.store.clone();
        let laid = call(&mut store, Term::own_global(layout), &[of]);
        let laid = store.add(laid, Origin::CHECKER);
        let asked = call(&mut store, Term::own_global(has_array), &[laid]);
        let asked = store.add(asked, Origin::CHECKER);
        let bool_ty = store.add(Term::own_type_con(bool_type), Origin::CHECKER);
        let equal = call(&mut store, Term::own_ctor(refl), &[bool_ty, asked]);
        let equal = store.add(equal, Origin::CHECKER);
        let wrong = call(&mut store, Term::own_global(no_array), &[of, value, equal]);
        store.overwrite_shared(proof, wrong, Origin::CHECKER);
        assert!(
            !program.check(&store),
            "`value_without_array_is_filled` at an array"
        );
        // `held(T, value)`: the value is written by the program, and no
        // value in hand.
        let mut store = program.store.clone();
        let wrong = call(&mut store, Term::own_global(held), &[of, value]);
        store.overwrite_shared(proof, wrong, Origin::CHECKER);
        assert!(!program.check(&store), "`held` of a value not in hand");
        // `.Unit`: the cells are a chain of proofs, not nothing.
        let mut store = program.store.clone();
        store.overwrite_shared(proof, Term::own_ctor(unit), Origin::CHECKER);
        assert!(!program.check(&store), "`.Unit` for cells");
    }
}
