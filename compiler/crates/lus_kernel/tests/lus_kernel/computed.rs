//! A constant that a function the checker runs computed (`lang.md` 2.15):
//! the kernel computes the term again, with cells of its own, and compares
//! what it finds with the value form the constant carries. Each program is
//! checked with the library of the repository, and the kernel is asked
//! about the core the checker wrote.

use lus_core::check::CheckInfo;
use lus_core::eval::Cx;
use lus_core::ids::{GlobalId, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::Term;
use lus_core::value::Env;
use lus_kernel::strict::{self, Outcome};
use lus_kernel::typing::{Context, type_of};
use lus_kernel::{Kernel, Refusal, Why};

/// Whether a name is that of the value of a some-type.
type SomeValue<'a> = dyn Fn(lus_core::ids::Name) -> bool + 'a;

/// Checks the file `main.lus` holding `text` with the library of the
/// repository, with no error, and gives `ask` the core of it, the globals
/// the run declares, and those `main.lus` declares.
fn checked<T: Send>(
    name: &str,
    text: &str,
    ask: impl FnOnce(&TermStore, &Signature, &CheckInfo, &[GlobalId], &[GlobalId], &SomeValue) -> T
    + Send,
) -> T {
    checked_past(name, text, &[], ask)
}

/// [`checked`], where the elaborator or the passes over the core may
/// report the codes `past` and still write the core asked of.
fn checked_past<T: Send>(
    name: &str,
    text: &str,
    past: &[&str],
    ask: impl FnOnce(&TermStore, &Signature, &CheckInfo, &[GlobalId], &[GlobalId], &SomeValue) -> T
    + Send,
) -> T {
    elaborated(name, text, past, |cx, info, globals, own, some_value| {
        ask(cx.store(), cx.signature(), info, globals, own, some_value)
    })
}

/// [`checked_past`], giving `ask` the context of the core the checker wrote.
fn elaborated<T: Send>(
    name: &str,
    text: &str,
    past: &[&str],
    ask: impl FnOnce(&Cx, &CheckInfo, &[GlobalId], &[GlobalId], &SomeValue) -> T + Send,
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
        let reported: Vec<_> = run
            .diagnostics()
            .iter()
            .chain(passes.iter())
            .filter(|diag| !past.contains(&diag.code.to_string().as_str()))
            .collect();
        assert!(reported.is_empty(), "{reported:?}");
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
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| ctx.text_of(name) == "self";
        ask(ctx.cx(), run.check_info(), &globals, &own, &some_value)
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// What the kernel says of the definitions of the program. The library is
/// checked on its own, so what the kernel says of it is left out here.
fn through_the_kernel(name: &str, text: &str) -> Result<(), Vec<Refusal>> {
    checked(
        name,
        text,
        |store, signature, info, globals, own, some_value| {
            // No `main` is written in these programs.
            let answer =
                lus_kernel::check_program(store, signature, info, globals, some_value, &[]);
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
        },
    )
}

/// The constants the globals of the program hold, as `(written, form)`, in
/// the order of the store. The end of a statement renames the levels of its
/// terms, and a copy it leaves behind is no part of the program.
fn constants(store: &TermStore, signature: &Signature) -> Vec<(TermId, TermId)> {
    let mut todo: Vec<TermId> = (0..signature.global_count())
        .filter_map(|at| signature.global(GlobalId::new(at)))
        .flat_map(|decl| [Some(decl.ty), decl.body()])
        .flatten()
        .collect();
    let mut seen = std::collections::BTreeSet::new();
    let mut found = Vec::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = store.term(at) else {
            continue;
        };
        if let Term::Const(written, form) = term {
            found.push((written, form));
        }
        let _ = lus_core::children::each_child(store, signature, term, &mut |child| {
            todo.push(child.term);
        });
    }
    found.sort();
    found
}

#[test]
fn a_function_that_fills_an_array_in_a_loop_is_computed_again() {
    let text = &lus_testkit::program!("a_function_that_fills_an_array_in_a_loop_is_computed_again");
    assert_eq!(through_the_kernel("fills", text), Ok(()));
}

/// A key given an array literal whose length only 3.1 decides: the term
/// carries the `cast` that proves it, and the value form is the literal,
/// read by its items (`lang.md` 2.15, 3.4).
#[test]
fn a_literal_given_to_a_key_at_a_length_only_arithmetic_decides_is_a_value_form() {
    let text = &lus_testkit::program!(
        "a_literal_given_to_a_key_at_a_length_only_arithmetic_decides_is_a_value_form"
    );
    assert_eq!(through_the_kernel("key_length", text), Ok(()));
}

/// The same at two levels: the literal of each row fits `Array(u32, n)` by
/// its length, and the value form is the bare literal, with no cast of a row
/// in it (`lang.md` 2.10, 2.15).
#[test]
fn a_nested_literal_given_to_a_key_at_a_length_only_arithmetic_decides_is_a_value_form() {
    let text = &lus_testkit::program!(
        "a_nested_literal_given_to_a_key_at_a_length_only_arithmetic_decides_is_a_value_form"
    );
    assert_eq!(through_the_kernel("nested_key_length", text), Ok(()));
}

/// An address inside static memory is a value form a `constant` gives
/// (`lang.md` 2.15): `.pointer` of a constant, the address of an element at a
/// closed index inside it, and that of a field.
#[test]
fn the_address_of_a_constant_or_of_a_part_of_one_is_a_value_form() {
    let text =
        &lus_testkit::program!("the_address_of_a_constant_or_of_a_part_of_one_is_a_value_form");
    assert_eq!(through_the_kernel("addresses", text), Ok(()));
}

#[test]
fn a_read_after_a_write_at_an_index_gives_what_was_written() {
    let text = &lus_testkit::program!("a_read_after_a_write_at_an_index_gives_what_was_written");
    assert_eq!(through_the_kernel("reads", text), Ok(()));
}

#[test]
fn a_write_at_an_index_of_an_array_moved_out_is_computed_again() {
    // The array moved out is `.Uninitialized`, and a write at an index reads it as
    // `[.Uninitialized; 3]` (`lang.md` 2.10).
    let text =
        &lus_testkit::program!("a_write_at_an_index_of_an_array_moved_out_is_computed_again");
    assert_eq!(through_the_kernel("refill", text), Ok(()));
}

#[test]
fn a_local_with_an_address_is_written_whole_and_read() {
    let text = &lus_testkit::program!("a_local_with_an_address_is_written_whole_and_read");
    assert_eq!(through_the_kernel("whole", text), Ok(()));
}

#[test]
fn a_function_the_checker_runs_that_calls_another_is_computed_again() {
    let text =
        &lus_testkit::program!("a_function_the_checker_runs_that_calls_another_is_computed_again");
    assert_eq!(through_the_kernel("calls", text), Ok(()));
}

#[test]
fn a_stored_value_that_differs_from_what_is_computed_does_not_agree() {
    let answers = checked(
        "differs",
        &lus_testkit::program!("a_stored_value_that_differs_from_what_is_computed_does_not_agree"),
        |store, signature, info, _, _, _| {
            let mut kernel = Kernel::new(store, signature, info);
            let cx = Context::new();
            let found = constants(store, signature);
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
        },
    );
    assert_eq!(answers, Ok([true, true, false, false]));
}

#[test]
fn a_run_past_its_steps_is_cut_short_and_one_within_them_ends() {
    let text = &lus_testkit::program!("a_run_past_its_steps_is_cut_short_and_one_within_them_ends");
    let answers = checked("limit", text, |store, signature, info, _, _, _| {
        let mut kernel = Kernel::new(store, signature, info);
        let cx = Context::new();
        let found = constants(store, signature);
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

#[test]
fn the_kernel_counts_the_steps_the_checker_counted() {
    // Both evaluators run a `constant` within the one limit of `lang.md` 2.15,
    // so they count the same steps: what the checker computed within its
    // steps the kernel computes within as many, and not within one fewer.
    let text = &lus_testkit::program!("the_kernel_counts_the_steps_the_checker_counted");
    let answers = elaborated("steps", text, &[], |cx, info, _, _, some| {
        let mut kernel = Kernel::new(cx.store(), cx.signature(), info);
        kernel.some_value = some;
        let kcx = Context::new();
        let mut answers = Vec::new();
        for (term, _) in constants(cx.store(), cx.signature()) {
            let never = |_| false;
            let env = Env::empty();
            let scope = lus_core::strict::Scope {
                env: &env,
                types: &[],
                may_not_end: &never,
                limit: lus_core::strict::STEP_LIMIT,
            };
            let steps = match lus_core::strict::evaluate(cx, &scope, term) {
                Ok((_, steps)) => steps,
                Err(stop) => panic!("the checker did not compute {term:?}: {stop:?}"),
            };
            let ty = match type_of(&mut kernel, &kcx, term) {
                Ok(ty) => ty,
                Err(refusal) => panic!("{term:?} has no type: {:?}", refusal.why),
            };
            let mut run = |limit: u64| {
                strict::normalize_within(&mut kernel, &kcx, term, &ty, limit)
                    .map(|outcome| matches!(outcome, Outcome::Value(_)))
                    .map_err(|refusal| refusal.why)
            };
            answers.push((steps, run(steps), run(steps - 1)));
        }
        answers
    });
    assert_eq!(answers.len(), 6, "{answers:?}");
    for (steps, within, short) in answers {
        assert_eq!(
            (within, short),
            (Ok(true), Err(Why::Limit)),
            "{steps} steps"
        );
    }
}

// ---- the checker's memory, places inside a cell ------------------------------------

#[test]
fn the_address_of_a_field_reads_and_writes_that_field() {
    let text = &lus_testkit::program!("the_address_of_a_field_reads_and_writes_that_field");
    assert_eq!(through_the_kernel("field", text), Ok(()));
}

#[test]
fn a_record_is_built_field_by_field_in_a_cell_of_the_checker() {
    let text = &lus_testkit::program!("a_record_is_built_field_by_field_in_a_cell_of_the_checker");
    assert_eq!(through_the_kernel("record", text), Ok(()));
}

#[test]
fn the_address_index_gives_reads_and_writes_that_element() {
    let text = &lus_testkit::program!("the_address_index_gives_reads_and_writes_that_element");
    assert_eq!(through_the_kernel("index", text), Ok(()));
}

#[test]
fn the_address_slice_gives_is_a_range_of_the_array() {
    let text = &lus_testkit::program!("the_address_slice_gives_is_a_range_of_the_array");
    assert_eq!(through_the_kernel("slice", text), Ok(()));
}

#[test]
fn a_cell_of_the_heap_is_allocated_and_freed_in_the_checker() {
    let text = &lus_testkit::program!("a_cell_of_the_heap_is_allocated_and_freed_in_the_checker");
    assert_eq!(through_the_kernel("heap", text), Ok(()));
}

#[test]
fn move_array_moves_the_cells_of_one_array_of_the_heap_into_another() {
    let text =
        &lus_testkit::program!("move_array_moves_the_cells_of_one_array_of_the_heap_into_another");
    assert_eq!(through_the_kernel("moved", text), Ok(()));
}

#[test]
fn a_vec_grows_and_is_read_in_the_checker() {
    let text = &lus_testkit::program!("a_vec_grows_and_is_read_in_the_checker");
    assert_eq!(through_the_kernel("array_list", text), Ok(()));
}

#[test]
fn alloca_is_computed_in_the_checker() {
    // `lang.md` 2.15: `alloca` makes an array in the checker's memory. The
    // checker reads the `}` of an `alloca` apart from its run and reports
    // what it ends there; the constant it computed is asked of the strict
    // evaluator all the same.
    let text = &lus_testkit::program!("alloca_is_computed_in_the_checker");
    let agreed = checked_past(
        "alloca",
        text,
        &["LUS4001"],
        |store, signature, info, _, _, some| {
            let mut kernel = Kernel::new(store, signature, info);
            kernel.some_value = some;
            let cx = Context::new();
            let found = constants(store, signature);
            let [(term, form)] = found.as_slice() else {
                panic!("one constant is expected: {found:?}");
            };
            let ty = type_of(&mut kernel, &cx, *form).map_err(|refusal| refusal.why)?;
            strict::agrees(&mut kernel, &cx, *term, *form, &ty).map_err(|refusal| refusal.why)
        },
    );
    assert_eq!(agreed, Ok(true));
}
