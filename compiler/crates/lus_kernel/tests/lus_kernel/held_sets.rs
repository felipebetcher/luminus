//! The sets of `Type` binders the checker writes of a definition that runs
//! (`lang.md` section 5, LUS6008): an instance that gives each binder of one
//! a type of class `ghost` erases a read of the body. The kernel accepts the
//! sets the checker wrote, refuses a table that misses one, and accepts a
//! set more, which only refuses more calls. A call that gives the binders
//! of a set of its callee types of class `ghost` at every instance is the
//! writer's error.

use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Why;
use lus_term::check::{CheckInfo, Held};
use lus_term::ids::{GlobalId, Origin};

/// The global of the program with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the sets the checker wrote.
type Change<'a> = &'a (dyn Fn(&mut CheckInfo, Find) + Sync);

/// What the kernel refuses of the program `name` over the library of the
/// repository, once `change` has rewritten the sets. The elaborator and the
/// passes over the core accept the program as it is written.
fn kernel_says(name: &str, change: Change) -> Vec<(String, Why)> {
    let text = lus_testkit::program!(name);
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-held-sets-{name}-{}", std::process::id()));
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
        let mut info = run.check_info().clone();
        change(&mut info, &find);
        let some_value = |name| ctx.text_of(name) == "self";
        let answer = lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            &info,
            &globals,
            &some_value,
            &[],
        );
        let mine: Vec<GlobalId> = run
            .definitions()
            .iter()
            .map(|defined| defined.global)
            .collect();
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .filter(|refusal| mine.contains(&refusal.global))
            .map(|refusal| (name_of(refusal.global), refusal.why))
            .collect()
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// The sets the checker wrote of `id`, as places of binders.
fn sets(info: &CheckInfo, id: GlobalId) -> Vec<Vec<u32>> {
    info.held
        .get(id.index() as usize)
        .map(|sets| sets.iter().map(|set| set.binders.clone()).collect())
        .unwrap_or_default()
}

/// Writes `sets` as the sets of `id`.
fn set(info: &mut CheckInfo, id: GlobalId, sets: &[&[u32]]) {
    let at = id.index() as usize;
    if info.held.len() <= at {
        info.held.resize(at + 1, Vec::new());
    }
    info.held[at] = sets
        .iter()
        .map(|binders| Held {
            binders: binders.to_vec(),
            origin: Origin::CHECKER,
            matched: false,
        })
        .collect();
}

/// Asserts that the checker gives `name` the set of its first binder alone,
/// that the kernel accepts it, accepts a set more, and refuses `name` alone
/// once its sets are dropped.
#[track_caller]
fn first_binder_is_a_set(program: &str, name: &str) {
    let written = kernel_says(program, &|info, find| {
        assert_eq!(sets(info, find(name)), vec![vec![0]]);
    });
    assert_eq!(written, Vec::new());
    let more = kernel_says(program, &|info, find| {
        set(info, find(name), &[&[0], &[1]]);
    });
    assert_eq!(more, Vec::new());
    let dropped = kernel_says(program, &|info, find| set(info, find(name), &[]));
    assert_eq!(dropped, vec![(name.to_string(), Why::Held)]);
}

#[test]
fn a_value_handed_to_c_is_covered_by_a_set() {
    // `lang.md` 5: C is handed bytes whatever the instance.
    first_binder_is_a_set("a_value_handed_to_c_is_covered_by_a_set", "pass");
}

#[test]
fn a_match_of_two_arms_is_covered_by_a_set() {
    // `lang.md` 5: a `match` of more than one arm reads a tag.
    first_binder_is_a_set("a_match_of_two_arms_is_covered_by_a_set", "which");
}

#[test]
fn a_call_passes_a_set_of_its_callee_on() {
    // `lang.md` 5: a call of another definition reads what it reads. With
    // the set of `which` kept and that of `through` dropped, `through` alone
    // is refused.
    first_binder_is_a_set("a_call_passes_a_set_of_its_callee_on", "through");
}

#[test]
fn a_call_that_erases_a_set_of_its_callee_is_refused() {
    // `lang.md` 5, LUS6008: with a set `{T}` for `size`, the call in `count`
    // erases it whatever `count` is given.
    let program = "a_call_that_erases_a_set_of_its_callee_is_refused";
    assert_eq!(kernel_says(program, &|_, _| {}), Vec::new());
    let refused = kernel_says(program, &|info, find| set(info, find("size"), &[&[0]]));
    assert_eq!(refused, vec![("count".to_string(), Why::ErasedAtInstance)]);
}
