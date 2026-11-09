//! Calls of functions the checker runs, against the real library (`lang.md`
//! 2.15): a function whose result is `constant U` runs in the checker with the
//! checker's memory, and its call stands for the value form it gives.

use lus_core::print::print_term;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_term::ids::TermId;
use lus_term::term::Term;

/// The disk with one file that is not on it, so that the silent
/// `import prelude` finds `std/prelude.lus` and nothing of `std/` is
/// written to.
struct WithSource {
    path: String,
    text: String,
}

impl Files for WithSource {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.path {
            return Ok(self.text.clone());
        }
        DiskFiles.read(path)
    }

    fn identity(&self, path: &str) -> Option<String> {
        if path == self.path {
            return Some(self.path.clone());
        }
        DiskFiles.identity(path)
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let mut found = DiskFiles.list(dir)?;
        if let Some(name) = self.path.strip_prefix(&format!("{dir}/")) {
            found.push(name.to_string());
            found.sort();
        }
        Some(found)
    }
}

/// The errors of the checker in a source that stands in the library, and
/// each term the checker computed, with its value form, as they are written.
fn own(text: &str) -> (Vec<String>, Vec<(String, String)>) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/a_checker_call_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        let mut elaboration = top::elaborate(&session);
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        diagnostics.extend(passes::run(&mut elaboration));
        let file = session
            .modules()
            .iter()
            .find(|module| {
                session
                    .path_of(module.id)
                    .ends_with("a_checker_call_of_a_test.lus")
            })
            .map(|module| module.file);
        let errors = diagnostics
            .iter()
            .filter(|diagnostic| Some(diagnostic.loc.file) == file)
            .map(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.message))
            .collect();
        let ctx = elaboration.ctx();
        let store = ctx.cx().store();
        let names = |name| ctx.text_of(name);
        let show = |term| print_term(store, ctx.cx().signature(), &names, term);
        let mut computed = Vec::new();
        for at in 0..store.term_count() {
            if let Some(Term::Const(written, value)) = store.term(TermId::new(at)) {
                computed.push((show(written), show(value)));
            }
        }
        (errors, computed)
    })
}

/// The value form the checker computed for the term written `written`.
fn value_of(computed: &[(String, String)], written: &str) -> String {
    computed
        .iter()
        .find(|(term, _)| term == written)
        .map(|(_, value)| value.clone())
        .unwrap_or_else(|| panic!("nothing computed `{written}`: {computed:?}"))
}

#[test]
fn a_function_that_fills_an_array_in_a_loop_gives_the_array() {
    let (errors, computed) = own(&lus_testkit::program!(
        "a_function_that_fills_an_array_in_a_loop_gives_the_array"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(
        value_of(&computed, "powers()"),
        "[1, 2, 4, 8, 16, 32, 64, 128]"
    );
}

#[test]
fn a_function_the_checker_runs_reads_what_it_wrote() {
    // An element is written over, and the read after it gives what was
    // written.
    let (errors, computed) = own(&lus_testkit::program!(
        "a_function_the_checker_runs_reads_what_it_wrote"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "total()"), "9");
}

#[test]
fn a_function_the_checker_runs_writes_at_an_index_of_an_array_moved_out() {
    // The array moved out is `.Uninitialized`, which a write at an index reads as
    // `[.Uninitialized; 3]` (`lang.md` 2.10): each element is written in its cell.
    let (errors, computed) = own(&lus_testkit::program!(
        "a_function_the_checker_runs_writes_at_an_index_of_an_array_moved_out"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "refill()"), "6");
}

#[test]
fn a_function_the_checker_runs_calls_another() {
    let (errors, computed) = own(&lus_testkit::program!(
        "a_function_the_checker_runs_calls_another"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "quarter(n = 12)"), "3");
    // The calls inside the body are part of what is run: nothing is
    // computed for them alone.
    assert_eq!(computed.len(), 1, "{computed:?}");
}

#[test]
fn a_binder_in_the_program_of_a_function_the_checker_runs_is_a_const() {
    // `n: u64` is read as `n: constant u64`: the call is computed.
    let (errors, computed) = own(&lus_testkit::program!(
        "a_binder_in_the_program_of_a_function_the_checker_runs_is_a_const"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "half(n = 12)"), "6");
    // An erased binder is the checker's already.
    let errors = own(&lus_testkit::program!(
        "a_binder_in_the_program_of_a_function_the_checker_runs_is_a_const_2"
    ))
    .0;
    assert_eq!(errors, Vec::<String>::new());
}

#[test]
fn a_call_the_checker_runs_in_a_loop_that_runs_is_refused() {
    let errors = own(&lus_testkit::program!(
        "a_call_the_checker_runs_in_a_loop_that_runs_is_refused"
    ))
    .0;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with(
            "LUS2034: `half` runs in the checker, and this call stands in the body of a loop that runs"
        ),
        "{errors:?}"
    );
}

#[test]
fn a_call_the_checker_runs_that_reaches_an_extern_is_stuck_at_it() {
    let errors = own(&lus_testkit::program!(
        "a_call_the_checker_runs_that_reaches_an_extern_is_stuck_at_it"
    ))
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS2029: this call runs in the checker, and it is stuck at `mystery`, an external with no equation"
                .to_string()
        ]
    );
}

#[test]
fn a_call_the_checker_runs_is_cut_short_at_the_limit() {
    let errors = own(&lus_testkit::program!(
        "a_call_the_checker_runs_is_cut_short_at_the_limit"
    ))
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS9005: the evaluation of this call, which the checker runs, was cut short at the limit of 10,000,000 steps"
                .to_string()
        ]
    );
}

#[test]
fn an_address_of_the_checkers_memory_does_not_leave_it() {
    let errors = own(&lus_testkit::program!(
        "an_address_of_the_checkers_memory_does_not_leave_it"
    ))
    .0;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2035"), "{errors:?}");
}

#[test]
fn the_address_of_a_field_reads_and_writes_that_field() {
    let (errors, computed) = own(&lus_testkit::program!(
        "the_address_of_a_field_reads_and_writes_that_field"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "sum()"), "7");
}

#[test]
fn a_record_is_built_field_by_field_in_a_cell_of_the_checker() {
    // The cell is empty, so its access is cut into empty fields, and the
    // record is whole once both are written (`lang.md` 2.10).
    let (errors, computed) = own(&lus_testkit::program!(
        "a_record_is_built_field_by_field_in_a_cell_of_the_checker"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "build()"), "7");
}

#[test]
fn an_address_inside_a_cell_of_the_checker_does_not_leave_it() {
    for case in 1..=2 {
        let name = format!("an_address_inside_a_cell_of_the_checker_does_not_leave_it_case_{case}");
        let errors = own(&lus_testkit::program!(&name)).0;
        assert_eq!(errors.len(), 1, "{name}: {errors:?}");
        assert!(errors[0].starts_with("LUS2035"), "{name}: {errors:?}");
    }
}

#[test]
fn the_address_index_gives_reads_and_writes_that_element() {
    let (errors, computed) = own(&lus_testkit::program!(
        "the_address_index_gives_reads_and_writes_that_element"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "pick()"), "11");
}

#[test]
fn the_address_slice_gives_is_a_range_of_the_array() {
    let (errors, computed) = own(&lus_testkit::program!(
        "the_address_slice_gives_is_a_range_of_the_array"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "pick()"), "11");
}

#[test]
fn a_cell_of_the_heap_is_allocated_and_freed_in_the_checker() {
    let (errors, computed) = own(&lus_testkit::program!(
        "a_cell_of_the_heap_is_allocated_and_freed_in_the_checker"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "boxed()"), "7");
}

#[test]
fn move_array_moves_the_cells_of_one_array_of_the_heap_into_another() {
    let (errors, computed) = own(&lus_testkit::program!(
        "move_array_moves_the_cells_of_one_array_of_the_heap_into_another"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "moved()"), "3");
}

#[test]
fn a_vec_grows_and_is_read_in_the_checker() {
    // The second `grow` finds the block full and resizes it.
    let (errors, computed) = own(&lus_testkit::program!(
        "a_vec_grows_and_is_read_in_the_checker"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "sum()"), "15");
}

#[test]
fn alloca_is_computed_in_the_checker() {
    // The cell of an `alloca` is the cell of a local of `Array(T, n)`,
    // empty, and written cell by cell (`lang.md` 4.2).
    let (errors, computed) = own(&lus_testkit::program!("alloca_is_computed_in_the_checker"));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "stack()"), "6");
}

#[test]
fn the_cell_of_an_alloca_ends_at_the_end_of_its_block() {
    // Twenty turns each take an `alloca` of a million cells apart: past the
    // bound of the checker's memory, two to the twenty-fourth cells, if the
    // cell of a turn did not end at the `}` of its body.
    let (errors, computed) = own(&lus_testkit::program!(
        "the_cell_of_an_alloca_ends_at_the_end_of_its_block"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "churn()"), "19");
}

#[test]
fn a_cell_written_whole_is_a_step() {
    // Each cell of an array written whole is a step (`lang.md` 2.15): four
    // thousand writes of a thousand cells fit in the limit, and twenty
    // thousand do not.
    let (errors, computed) = own(&lus_testkit::program!("a_cell_written_whole_is_a_step"));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "churn()"), "3999");
    let errors = own(&lus_testkit::program!("a_cell_written_whole_is_a_step_2")).0;
    assert_eq!(
        errors,
        vec![
            "LUS9005: the evaluation of this call, which the checker runs, was cut short at the limit of 10,000,000 steps"
                .to_string()
        ]
    );
}

#[test]
fn a_cell_of_the_heap_ends_at_its_free() {
    // Twenty arrays of a million empty cells: past the bound of the
    // checker's memory, two to the twenty-fourth cells, if a cell freed did
    // not end. An empty cell allocated is built from no value, so it costs
    // no step of its own.
    let (errors, computed) = own(&lus_testkit::program!(
        "a_cell_of_the_heap_ends_at_its_free"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "churn()"), "20");
}

#[test]
fn a_cell_of_the_checker_is_read_as_its_bytes_through_a_view() {
    // `retype` of a place of the checker's memory is the same place at
    // another type, and a view at the type of the place reads its value;
    // a view of its bytes reads the bytes of its value (`lang.md` 2.15).
    let (errors, computed) = own(&lus_testkit::program!(
        "a_cell_of_the_checker_is_read_as_its_bytes_through_a_view"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "cast()"), "7");
    let (errors, computed) = own(&lus_testkit::program!(
        "a_cell_of_the_checker_is_read_as_its_bytes_through_a_view_2"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "view()"), "7");
}

/// What `lang.md` 2.15 says of a result `constant U` anywhere but on the type
/// of a definition at the top level, of a declared function or of a local
/// function a block binds by its name.
const CONST_RESULT: &str = "LUS2018: a result `constant U` stands only on the type of a definition \
     at the top level, of a declared function or of a local function a block binds by its name, \
     since the checker never runs a function value: bind this function to a name, or write it at \
     the top level";

#[test]
fn a_local_function_whose_result_is_const_runs_in_the_checker() {
    let errors = own(&lus_testkit::program!(
        "a_local_function_whose_result_is_const_runs_in_the_checker"
    ))
    .0;
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_local_function_whose_result_is_const_names_no_local() {
    let errors = own(&lus_testkit::program!(
        "a_local_function_whose_result_is_const_names_no_local"
    ))
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS2018: a local function whose result is `constant U` names `n`, a local of the \
             scope: the checker runs it apart from the scope, so give `n` to it as a binder"
                .to_string()
        ]
    );
}

#[test]
fn a_parameter_whose_function_type_has_a_const_result_is_refused() {
    let errors = own(&lus_testkit::program!(
        "a_parameter_whose_function_type_has_a_const_result_is_refused"
    ))
    .0;
    assert_eq!(errors, vec![CONST_RESULT.to_string()]);
}

#[test]
fn a_function_a_definition_gives_back_with_a_const_result_is_refused() {
    let errors = own(&lus_testkit::program!(
        "a_function_a_definition_gives_back_with_a_const_result_is_refused"
    ))
    .0;
    assert_eq!(errors, vec![CONST_RESULT.to_string()]);
}
