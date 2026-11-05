//! A value held `tracked` is out of the program (`lang.md` 1.2, 2.4): a
//! field of class `free` that a pattern binds out of it is only mentioned,
//! held at `ghost`, and a field of class `linear` is held `tracked` in its turn. A
//! variable held at `ghost` is no variable of the program (2.15), so a call
//! through a function value bound so is a term, and stands in a type (rule
//! 6 of 1.3). Out of a value in the program, the same field is in the
//! program, and a call through it is no term.
//!
//! The checker refuses the second program first, so its refusal is the
//! first program with one change made to its terms, as a checker that was
//! wrong would give them: the mark `tracked` taken off the parameter.

use lus_core::ids::{GlobalId, Origin};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{Term, Written};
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
    let dir =
        std::env::temp_dir().join(format!("lus-tracked-fields-{name}-{}", std::process::id()));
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

/// Takes the mark off the first binder of the function `name`, in its type
/// and in its body: a parameter written `tracked` becomes one in the program.
fn in_the_program(store: &mut TermStore, signature: &Signature, name: GlobalId) {
    let decl = signature.global(name).expect("the function is declared");
    let body = decl.body.expect("the function has a body");
    let Some(Term::Pi(typed, result, class)) = store.term(decl.ty) else {
        panic!("the function has a function type");
    };
    let Some(Term::Lam(written, inner)) = store.term(body) else {
        panic!("the function is a lambda");
    };
    let unmarked = |store: &mut TermStore, telescope| {
        let mut binders = store.telescope(telescope).expect("the binders").to_vec();
        assert_eq!(
            binders[0].written,
            Written::Tracked,
            "the parameter is written `tracked`"
        );
        binders[0].written = Written::None;
        store.add_telescope(&binders)
    };
    let typed = unmarked(store, typed);
    let written = unmarked(store, written);
    assert!(store.overwrite_shared(decl.ty, Term::Pi(typed, result, class), Origin::CHECKER));
    assert!(store.overwrite_shared(body, Term::Lam(written, inner), Origin::CHECKER));
}

/// `pick` binds the fields of a `Pair` held as `held` says, and states an
/// equation of two calls through its field `f`.
fn picking(held: &str) -> String {
    format!(
        "Tok = tracked type {{ Tok }};\n\
         Pair = type {{ Pair(f: function (x: u64) -> u64, tok: Tok) }};\n\
         pick = function (p: {held}Pair) -> (tok: Tok) {{\n\
         \x20   .Pair(f, tok = tok) = p;\n\
         \x20   same: f(x = 1) == f(x = 1) = .Reflexivity;\n\
         \x20   (tok)\n\
         }};\n"
    )
}

#[test]
fn a_call_through_a_field_of_a_value_held_tracked_is_a_term() {
    // `lang.md` 2.4: `f` is a field of class `free` of a value held `tracked`,
    // so it is held at `ghost`, and a call through it stands in a type.
    let text = picking("tracked ");
    assert_eq!(
        kernel_says("tracked", &text, &["pick"], &|_, _, _| {}),
        Vec::new()
    );
}

#[test]
fn a_call_through_a_field_of_a_value_in_the_program_is_no_term() {
    // `lang.md` 2.4, rule 6 of 1.3: out of a value in the program, `f` is in
    // the program, and a call through it stands in code only.
    let text = picking("tracked ");
    let refused = kernel_says("in-program", &text, &["pick"], &|store, signature, find| {
        in_the_program(store, signature, find("pick"));
    });
    assert_eq!(refused, vec![("pick".to_string(), Why::Action)]);
}
