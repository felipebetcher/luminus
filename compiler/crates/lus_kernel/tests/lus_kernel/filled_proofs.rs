//! The proofs of `Filled` the checker writes (`lang.md` 3.1), as the kernel
//! types them. A program over the library has holes of `Filled` at arrays;
//! the kernel accepts the proofs the checker wrote, and refuses each one
//! put in the place of a proof: the lemma of a type with no array, `held`
//! of a value that is not in hand, and `.Unit`.

use std::path::PathBuf;

use lus_core::check::CheckInfo;
use lus_core::ids::{DecidedId, GlobalId, Name, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::Signature;
use lus_core::store::{Evidence, TermStore};
use lus_core::term::{SOME_VALUE, Term};
use lus_elab::{DiskFiles, collect, load};

/// Holes of `Filled` at arrays: cells written out, a list of values, and
/// two lists side by side.
const PROGRAM: &str = "\
public written = function (a: u64, b: u64) -> Filled([a, b], T = Array(u64, 2)) { _ };
public listed = function (items: List(u64), long: length(items) == 3)
    -> Filled(contents(items), T = Array(u64, 3)) { _ };
public joined = function (left: List(u64), right: List(u64),
                       one: length(left) == 1, two: length(right) == 2)
    -> Filled(append(contents(left), contents(right)), T = Array(u64, 3)) { _ };
";

struct Program {
    store: TermStore,
    signature: Signature,
    info: CheckInfo,
    globals: Vec<GlobalId>,
    names: Vec<String>,
}

fn program() -> Program {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-filled-proofs-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let main: PathBuf = dir.join("main.lus");
    std::fs::write(&main, PROGRAM).expect("the program written");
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

    /// Each decided hole whose evidence is a term, with that term and the
    /// `T` and the value of its goal `Filled(T, value)`, written under the
    /// binders of the goal.
    fn proofs(&self) -> Vec<(TermId, TermId, TermId)> {
        let filled = self.signature.builtins().global(Known::PreludeFilled);
        let mut found = Vec::new();
        let mut index = 0u32;
        while let Some(data) = self.store.decided(DecidedId::new(index)) {
            index += 1;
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
            if !matches!(self.store.term(head), Some(Term::Global(id)) if Some(id) == filled) {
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
        builtins.global(Known::PreludeFilledNoArray),
        builtins.global(Known::PreludeHeld),
        builtins.global(Known::PreludeHasArray),
        builtins.global(Known::PreludeLayoutOf),
        builtins.ctor(Known::PreludeUnitCtorUnit),
    ) else {
        panic!("the prelude declares the steps of `Filled`");
    };
    let (Some(eq), Some(no)) = (
        builtins.type_con(Known::PreludeEq),
        builtins.ctor(Known::PreludeBoolCtorNo),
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
        let laid = call(&mut store, Term::Global(layout), &[of]);
        let laid = store.add(laid, Origin::CHECKER);
        let asked = call(&mut store, Term::Global(has_array), &[laid]);
        let asked = store.add(asked, Origin::CHECKER);
        let bool_ty = store.add(Term::TypeCon(bool_type), Origin::CHECKER);
        let equal = call(&mut store, Term::Ctor(refl), &[bool_ty, asked]);
        let equal = store.add(equal, Origin::CHECKER);
        let wrong = call(&mut store, Term::Global(no_array), &[of, value, equal]);
        store.overwrite_shared(proof, wrong, Origin::CHECKER);
        assert!(
            !program.check(&store),
            "`value_without_array_is_filled` at an array"
        );
        // `held(T, value)`: the value is written by the program, and no
        // value in hand.
        let mut store = program.store.clone();
        let wrong = call(&mut store, Term::Global(held), &[of, value]);
        store.overwrite_shared(proof, wrong, Origin::CHECKER);
        assert!(!program.check(&store), "`held` of a value not in hand");
        // `.Unit`: the cells are a chain of proofs, not nothing.
        let mut store = program.store.clone();
        store.overwrite_shared(proof, Term::Ctor(unit), Origin::CHECKER);
        assert!(!program.check(&store), "`.Unit` for cells");
    }
}
