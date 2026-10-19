//! A constant that a function the checker runs computed (`lang.md` 2.15):
//! the kernel computes the term again, with cells of its own, and compares
//! what it finds with the value form the constant carries. Each program is
//! checked with the library of the repository, and the kernel is asked
//! about the core the checker wrote.

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::Term;
use lus_kernel::strict::{self, Outcome};
use lus_kernel::typing::{Context, type_of};
use lus_kernel::{Kernel, Refusal, Why};

/// Checks the file `main.lus` holding `text` with the library of the
/// repository, with no error, and gives `ask` the core of it, the globals
/// the run declares, and those `main.lus` declares.
fn checked<T: Send>(
    name: &str,
    text: &str,
    ask: impl FnOnce(&TermStore, &Signature, &CheckInfo, &[GlobalId], &[GlobalId]) -> T + Send,
) -> T {
    use lus_elab::{DiskFiles, collect, load};
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-computed-{name}-{}", std::process::id()));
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
        let passes = lus_elab::passes::run(&mut run);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(passes.is_empty(), "{passes:?}");
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| session.path_of(declared.module).ends_with("main.lus"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        ask(cx.store(), cx.signature(), run.check_info(), &globals, &own)
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// What the kernel says of the definitions of the program. The library is
/// checked on its own, so what the kernel says of it is left out here.
fn through_the_kernel(name: &str, text: &str) -> Result<(), Vec<Refusal>> {
    checked(name, text, |store, signature, info, globals, own| {
        // No some-type and no `main` is written in these programs.
        let some_value = |_| false;
        let answer = lus_kernel::check_program(store, signature, info, globals, &some_value, &[]);
        let refused: Vec<Refusal> = answer
            .err()
            .unwrap_or_default()
            .into_iter()
            .filter(|refusal| own.contains(&refusal.global))
            .collect();
        if refused.is_empty() {
            Ok(())
        } else {
            Err(refused)
        }
    })
}

/// Every `const` of the core, as the term written and its value form, in
/// the order the checker wrote them.
fn constants(store: &TermStore) -> Vec<(TermId, TermId)> {
    (0..store.term_count())
        .filter_map(|at| match store.term(TermId::new(at)) {
            Some(Term::Const(written, form)) => Some((written, form)),
            _ => None,
        })
        .collect()
}

/// The powers of two from 1 to 128, written into an array in a loop.
const POWERS: &str = "(Access) = std.memory;

powers = function () -> const Array(u64, 8) {
    cells: Array(u64, 8) = [0; 8];
    done: (items: 0 Array(u64, 8), filled: Filled(items), access: Access(cells.ref, items)) = loop (
        i: u64 = 0,
        items: 0 Array(u64, 8) = [0; 8],
        filled: Filled(items) = _,
        access: Access(cells.ref, items),
    ) {
        .Yes = i < 8 else {
            .No { }
        };
        bit = 1 << i;
        mut cells[i] = bit;
        self(i = i + 1)
    };
    cells
};
";

#[test]
fn a_function_that_fills_an_array_in_a_loop_is_computed_again() {
    let text = format!("{POWERS}\ntable = powers();\n");
    assert_eq!(through_the_kernel("fills", &text), Ok(()));
}

#[test]
fn a_read_after_a_write_at_an_index_gives_what_was_written() {
    let text = "(Ref) = std.memory;

total = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    first = cells[0];
    mut cells[1] = 8;
    second = cells[1];
    first ^ second
};

sum = total();
";
    assert_eq!(through_the_kernel("reads", text), Ok(()));
}

#[test]
fn a_local_with_an_address_is_written_whole_and_read() {
    let text = "bump = function (n: const u64) -> const u64 {
    cell: u64 = n;
    mut cell = cell ^ 1;
    cell
};

next = bump(n = 6);
";
    assert_eq!(through_the_kernel("whole", text), Ok(()));
}

#[test]
fn a_function_the_checker_runs_that_calls_another_is_computed_again() {
    let text = "half = function (n: const u64) -> const u64 { n / 2 };
quarter = function (n: const u64) -> const u64 {
    once = half(n);
    half(n = once)
};

three = quarter(n = 12);
";
    assert_eq!(through_the_kernel("calls", text), Ok(()));
}

/// Two tables that differ in one cell.
fn two_tables() -> String {
    format!(
        "{POWERS}
others = function () -> const Array(u64, 8) {{
    cells: Array(u64, 8) = [1, 2, 4, 8, 16, 32, 64, 129];
    cells
}};

table = powers();
other = others();
"
    )
}

#[test]
fn a_stored_value_that_differs_from_what_is_computed_does_not_agree() {
    let answers = checked("differs", &two_tables(), |store, signature, info, _, _| {
        let mut kernel = Kernel::new(store, signature, info);
        let cx = Context::new();
        let found = constants(store);
        let [(powers, table), (others, other)] = found.as_slice() else {
            panic!("two constants are expected: {found:?}");
        };
        let ty = type_of(&mut kernel, &cx, *powers).map_err(|refusal| refusal.why)?;
        let mut agree = |term: TermId, form: TermId| {
            strict::agrees(&mut kernel, &cx, term, form, &ty).map_err(|refusal| refusal.why)
        };
        Ok::<_, Why>([
            agree(*powers, *table)?,
            agree(*others, *other)?,
            agree(*powers, *other)?,
            agree(*others, *table)?,
        ])
    });
    assert_eq!(answers, Ok([true, true, false, false]));
}

#[test]
fn a_run_past_its_steps_is_cut_short_and_one_within_them_ends() {
    let text = format!("{POWERS}\ntable = powers();\n");
    let answers = checked("limit", &text, |store, signature, info, _, _| {
        let mut kernel = Kernel::new(store, signature, info);
        let cx = Context::new();
        let found = constants(store);
        let [(powers, _)] = found.as_slice() else {
            panic!("one constant is expected: {found:?}");
        };
        let ty = type_of(&mut kernel, &cx, *powers).map_err(|refusal| refusal.why)?;
        let mut run = |limit: u64| {
            strict::normalize_within(&mut kernel, &cx, *powers, &ty, limit)
                .map(|outcome| matches!(outcome, Outcome::Value(_)))
                .map_err(|refusal| refusal.why)
        };
        Ok::<_, Why>([run(40), run(100_000)])
    });
    assert_eq!(answers, Ok([Err(Why::Limit), Ok(true)]));
}
