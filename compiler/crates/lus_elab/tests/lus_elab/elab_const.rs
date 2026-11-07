//! `constant` and keys elaborated against the real library (`lang.md` 2.15):
//! an instance given to a key by name, and calls through its fields.

use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, dump, load, passes, top};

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

/// The errors of one source elaborated against the real library, with the
/// passes over the core, that stand in that source. The library reports
/// what it reports; a test reads its own.
fn own_errors(text: &str) -> Vec<String> {
    own(text).0
}

/// The same, with the core of that source as a dump writes it.
fn own(text: &str) -> (Vec<String>, String) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/a_const_of_a_test.lus");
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
        let module = session.modules().iter().find(|module| {
            session
                .path_of(module.id)
                .ends_with("a_const_of_a_test.lus")
        });
        let file = module.map(|module| module.file);
        let dump = match module.map(|module| module.id) {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        let errors = diagnostics
            .iter()
            .filter(|diagnostic| Some(diagnostic.loc.file) == file)
            .map(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.message))
            .collect();
        (errors, dump)
    })
}

/// One step of a binary search over any order, as `binary_search` takes it:
/// the order is a key, and the step reads it through `equal` and `less`. The
/// call leaves the key out, and the table gives the order of `u64` (`lang.md`
/// 2.15).
#[test]
fn a_search_step_with_the_order_of_u64_as_its_key_elaborates() {
    assert_eq!(
        own_errors(&lus_testkit::program!(
            "a_search_step_with_the_order_of_u64_as_its_key_elaborates"
        )),
        Vec::<String>::new()
    );
}

#[test]

fn a_key_given_a_runtime_order_names_the_instance_in_scope() {
    let text = &lus_testkit::program!("a_key_given_a_runtime_order_names_the_instance_in_scope");
    let errors = own_errors(text);
    assert!(
        errors
            .iter()
            .any(|error| error.starts_with("LUS2030") && error.contains("`order = of_u64`")),
        "{errors:?}"
    );
}

// ---- `constant` before a type (lang.md 2.15) -----------------------------------

#[test]
fn const_before_the_type_of_a_parameter_makes_it_a_key() {
    let (errors, dump) = own(&lus_testkit::program!(
        "const_before_the_type_of_a_parameter_makes_it_a_key"
    ));
    // A key is given a constant: `good` passes and `bad` does not.
    assert_eq!(
        errors,
        vec!["LUS2030: `n` is a key: give it a constant; it mentions `x`, which runs"]
    );
    assert!(
        dump.contains("scan : function (input: u64, n: constant u64) -> u64"),
        "{dump}"
    );
}

#[test]
fn a_key_and_a_plain_binder_are_two_types_and_the_error_prints_const() {
    let errors = own_errors(&lus_testkit::program!(
        "a_key_and_a_plain_binder_are_two_types_and_the_error_prints_const"
    ));
    assert_eq!(
        errors,
        vec![
            "LUS2001: expected `function (n: constant u64) -> u64`, \
             found `function (n: u64) -> u64`",
            "LUS2001: expected `function (n: u64) -> u64`, \
             found `function (n: constant u64) -> u64`",
        ]
    );
}

#[test]
fn const_type_is_type() {
    let (errors, dump) = own(&lus_testkit::program!("const_type_is_type"));
    assert_eq!(errors, Vec::<String>::new());
    // The binder is written as `T: Type` is: a key without the word.
    assert!(
        dump.contains("same : function (T: Type, x: T) -> T"),
        "{dump}"
    );
    assert!(
        dump.contains("many : function (T: free Type, x: T) -> T"),
        "{dump}"
    );
}

#[test]
fn a_binding_of_type_const_takes_a_computed_value() {
    let (errors, dump) = own(&lus_testkit::program!(
        "a_binding_of_type_const_takes_a_computed_value"
    ));
    assert_eq!(errors, Vec::<String>::new());
    // The binding has the type `u64`, and its value is what the checker
    // computed.
    assert!(dump.contains("x: free u64 = constant pick(3)"), "{dump}");
    // A value form is computed as it is written, and a variable of the
    // program is not.
    assert_eq!(
        own_errors(&lus_testkit::program!(
            "a_binding_of_type_const_takes_a_computed_value_2"
        )),
        Vec::<String>::new()
    );
    assert_eq!(
        own_errors(&lus_testkit::program!(
            "a_binding_of_type_const_takes_a_computed_value_3"
        )),
        vec!["LUS2030: `x` is a constant: give it a closed value; it mentions `y`, which runs"]
    );
}

#[test]
fn const_inside_a_larger_type_is_an_error_that_prints_const() {
    let text = &lus_testkit::program!("const_inside_a_larger_type_is_an_error_that_prints_const");
    assert_eq!(
        own_errors(text),
        vec![
            "LUS2018: `constant T` stands at the head of the type of a binder or of a result, \
             never inside a larger type"
        ]
    );
}

// ---- the operations of `fixed_integers.lus` under `constant` (`lang.md` 2.11, 2.15) ----

#[test]
fn const_computes_an_exact_operation_on_closed_operands() {
    // Each `.Reflexivity` holds only when the constant is the literal it names.
    let text = &lus_testkit::program!("const_computes_an_exact_operation_on_closed_operands");
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn const_divides_on_a_signed_type_as_the_machine_does() {
    // The quotient is rounded towards zero, and the remainder has the sign
    // of the dividend (`lang.md` 2.12).
    let text = &lus_testkit::program!("const_divides_on_a_signed_type_as_the_machine_does");
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn const_of_an_exact_operation_that_owes_what_fails_says_what() {
    let text = &lus_testkit::program!("const_of_an_exact_operation_that_owes_what_fails_says_what");
    assert_eq!(
        own_errors(text),
        vec![
            "LUS2029: this `constant` is stuck at `fixed_integer_sum`, whose result does not fit the type \
             of its operands"
                .to_string(),
            "LUS2029: this `constant` is stuck at `fixed_integer_quotient`, whose divisor is zero, or whose \
             quotient does not fit the type of its operands"
                .to_string(),
            "LUS2029: this `constant` is stuck at `shift_left`, whose count is not below the width"
                .to_string(),
        ]
    );
}

#[test]
fn const_computes_a_comparison_to_one_side_of_its_dec() {
    let text = &lus_testkit::program!("const_computes_a_comparison_to_one_side_of_its_dec");
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn const_computes_a_wrapping_form_modulo_the_width() {
    let text = &lus_testkit::program!("const_computes_a_wrapping_form_modulo_the_width");
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn const_computes_a_checked_form_to_one_side_of_its_result() {
    // `checked` gives 1 only where `fits` is `.Ok`, `misses` is `.Error`
    // and `by_zero` is `.Error`: the proof that `sides` is 1 holds by
    // computation exactly when each took that side.
    assert_eq!(
        own_errors(&lus_testkit::program!(
            "const_computes_a_checked_form_to_one_side_of_its_result"
        )),
        Vec::<String>::new()
    );
    assert_eq!(
        own_errors(&lus_testkit::program!(
            "const_computes_a_checked_form_to_one_side_of_its_result_2"
        )),
        vec!["LUS2001: expected `sides == 7`, found `sides == sides`".to_string()]
    );
}

#[test]
fn const_computes_a_conversion_of_a_literal() {
    let text = &lus_testkit::program!("const_computes_a_conversion_of_a_literal");
    assert_eq!(
        own_errors(text),
        vec![
            "LUS2029: this `constant` is stuck at `convert`, whose value does not fit the type it \
             is converted to"
                .to_string()
        ]
    );
}

#[test]
fn an_operation_in_a_branch_of_a_match_checks() {
    // What `/` and `%` owe is a `Not`, a function type, decided under its
    // own parameter in a branch that defined a name (`lang.md` 2.6, 2.12).
    let text = &lus_testkit::program!("an_operation_in_a_branch_of_a_match_checks");
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_const_in_a_branch_beside_a_value_used_once_is_stuck_at_the_name_of_the_pattern() {
    // The operation is a call whose type is read inside the branch, where
    // `value` is defined, with `fd`, of class `linear`, in scope (`lang.md` 2.6,
    // 2.15, and rule 6 of 1.3).
    let text = &lus_testkit::program!(
        "a_const_in_a_branch_beside_a_value_used_once_is_stuck_at_the_name_of_the_pattern"
    );
    assert_eq!(
        own_errors(text),
        vec!["LUS2029: this `constant` is stuck at `value`, a name a pattern binds".to_string()]
    );
}

// ---- constants of a block, keys and operators (`lang.md` 2.12, 2.15) ---------

#[test]
fn a_local_constant_of_an_array_is_its_literal() {
    let (errors, dump) = own(&lus_testkit::program!(
        "a_local_constant_of_an_array_is_its_literal"
    ));
    assert_eq!(errors, Vec::<String>::new());
    // A constant has no cell: each mention is its value.
    assert!(
        dump.contains("t: free Array(u32, 3) = [4, 5, 6]; x;"),
        "{dump}"
    );
}

#[test]
fn a_constant_given_a_closed_call_is_computed_by_the_checker() {
    let (errors, dump) = own(&lus_testkit::program!(
        "a_constant_given_a_closed_call_is_computed_by_the_checker"
    ));
    assert_eq!(errors, Vec::<String>::new());
    assert!(dump.contains("k: free u64 = constant ff(3)"), "{dump}");
    // An operator in it is bound inside what the checker computes.
    assert_eq!(
        own_errors(&lus_testkit::program!(
            "a_constant_given_a_closed_call_is_computed_by_the_checker_2"
        )),
        Vec::<String>::new()
    );
}

#[test]
fn a_constant_that_mentions_a_variable_of_the_program_names_it() {
    assert_eq!(
        own_errors(&lus_testkit::program!(
            "a_constant_that_mentions_a_variable_of_the_program_names_it"
        )),
        vec!["LUS2030: `k` is a constant: give it a closed value; it mentions `y`, which runs"]
    );
    let errors = own_errors(&lus_testkit::program!(
        "a_constant_that_mentions_a_variable_of_the_program_names_it_2"
    ));
    assert!(
        errors.iter().any(|error| error.starts_with("LUS")),
        "{errors:?}"
    );
}

#[test]
fn an_operator_in_the_value_of_static_memory_is_computed() {
    let text = &lus_testkit::program!("an_operator_in_the_value_of_static_memory_is_computed");
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn an_operator_in_the_argument_of_a_key_is_bound_inside_it() {
    let text = &lus_testkit::program!("an_operator_in_the_argument_of_a_key_is_bound_inside_it");
    assert_eq!(
        own_errors(text),
        vec!["LUS2030: `n` is a key: give it a constant; it mentions `x`, which runs"]
    );
}

#[test]
fn a_lambda_given_to_a_key_runs_and_binds_its_operators() {
    let text = &lus_testkit::program!("a_lambda_given_to_a_key_runs_and_binds_its_operators");
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn two_literals_take_the_type_expected_of_their_operator() {
    let text = &lus_testkit::program!("two_literals_take_the_type_expected_of_their_operator");
    assert_eq!(own_errors(text), Vec::<String>::new());
    // Without `constant` the sum is a closed computation.
    let errors = own_errors(&lus_testkit::program!(
        "two_literals_take_the_type_expected_of_their_operator_2"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2028"), "{errors:?}");
    let errors = own_errors(&lus_testkit::program!(
        "two_literals_take_the_type_expected_of_their_operator_3"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2028"), "{errors:?}");
}

#[test]
fn a_constant_is_written_on_a_path_the_checker_decides() {
    let text = &lus_testkit::program!("a_constant_is_written_on_a_path_the_checker_decides");
    assert_eq!(own_errors(text), Vec::<String>::new());
    let branch = &lus_testkit::program!("a_constant_is_written_on_a_path_the_checker_decides_2");
    let errors = own_errors(branch);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2034") && errors[0].contains("a branch of a `match`"),
        "{errors:?}"
    );
    let looped = &lus_testkit::program!("a_constant_is_written_on_a_path_the_checker_decides_3");
    let errors = own_errors(looped);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2034") && errors[0].contains("a loop that runs"),
        "{errors:?}"
    );
}

#[test]
fn a_write_to_what_no_write_reaches_has_its_code() {
    let errors = own_errors(&lus_testkit::program!(
        "a_write_to_what_no_write_reaches_has_its_code"
    ));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2011"), "{errors:?}");
    assert_eq!(
        own_errors(&lus_testkit::program!(
            "a_write_to_what_no_write_reaches_has_its_code_2"
        )),
        vec![
            "LUS2040: `limit` is a top-level definition, and nothing writes it: bind a local, \
             `limit_now = limit;`"
        ]
    );
}

#[test]
fn a_top_level_value_that_reaches_a_function_with_no_equation_is_stuck() {
    // Nothing runs at the top level, so the checker computes the value and
    // stops at the head it cannot compute (`lang.md` 2.2).
    let text = &lus_testkit::program!(
        "a_top_level_value_that_reaches_a_function_with_no_equation_is_stuck"
    );
    let errors = own_errors(text);
    assert_eq!(errors.len(), 2, "{errors:?}");
    for error in &errors {
        assert!(
            error.starts_with("LUS2029")
                && error.contains("stuck at `plain`, an external with no equation"),
            "{errors:?}"
        );
    }
    // A function whose body calls it is a value form, and runs where it is
    // called.
    let text = &lus_testkit::program!(
        "a_top_level_value_that_reaches_a_function_with_no_equation_is_stuck_2"
    );
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_literal_waits_for_the_type_the_rest_of_its_definition_fixes() {
    let clamp =
        &lus_testkit::program!("a_literal_waits_for_the_type_the_rest_of_its_definition_fixes");
    assert_eq!(own_errors(clamp), Vec::<String>::new());
    let narrow =
        &lus_testkit::program!("a_literal_waits_for_the_type_the_rest_of_its_definition_fixes_2");
    let errors = own_errors(narrow);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2015") && errors[0].contains("`u8`"),
        "{errors:?}"
    );
    let unused =
        &lus_testkit::program!("a_literal_waits_for_the_type_the_rest_of_its_definition_fixes_3");
    let errors = own_errors(unused);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2002"), "{errors:?}");
}

#[test]
fn an_array_constant_in_a_type_is_the_list_of_the_contents_of_its_cells() {
    // `table` in a type is `contents([1, 2, 3])`, and `rep` is
    // `[.Initialized(7); 4]` (`lang.md` 2.10 and 2.15).
    let text = &lus_testkit::program!(
        "an_array_constant_in_a_type_is_the_list_of_the_contents_of_its_cells"
    );
    assert_eq!(own_errors(text), Vec::<String>::new());
    let wrong = &lus_testkit::program!(
        "an_array_constant_in_a_type_is_the_list_of_the_contents_of_its_cells_2"
    );
    let errors = own_errors(wrong);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS3002"), "{errors:?}");
}

#[test]
fn an_erased_local_array_has_no_cell() {
    // A binding written `ghost` holds no value of the program, so it is no
    // local with an address (`lang.md` 2.10).
    let text = &lus_testkit::program!("an_erased_local_array_has_no_cell");
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_function_the_checker_runs_reads_and_writes_through_the_address_of_an_element() {
    // `cells[2].pointer` is `index`, whose address is the cell at 2 of the
    // array: a read and a write through it are a read and a write of that
    // element (`lang.md` 2.10 and 2.15).
    let text = &lus_testkit::program!(
        "a_function_the_checker_runs_reads_and_writes_through_the_address_of_an_element"
    );
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_function_the_checker_runs_reads_and_writes_through_the_address_of_a_field() {
    // `pt.y.pointer` is the cell of the field `y` inside the cell of `pt`
    // (`lang.md` 2.10): a write through it leaves the other field as it was.
    let text = &lus_testkit::program!(
        "a_function_the_checker_runs_reads_and_writes_through_the_address_of_a_field"
    );
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_function_the_checker_runs_reads_a_field_whose_type_names_another() {
    // The cell of `buffer` holds the some-type of `capacity` and `buffer`, and a read
    // of it gives that (`lang.md` 2.10).
    let text = &lus_testkit::program!(
        "a_function_the_checker_runs_reads_a_field_whose_type_names_another"
    );
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_read_past_what_a_cell_holds_is_refused() {
    // The checker refuses the read, as it refuses one of a cell that holds
    // nothing (`lang.md` 2.10).
    let text = &lus_testkit::program!("a_read_past_what_a_cell_holds_is_refused");
    let errors = own_errors(text);
    assert!(
        errors
            .first()
            .is_some_and(|error| error.starts_with("LUS4005")),
        "{errors:?}"
    );
    // Given an `inside` that does not hold, the run stops at `index`, whose
    // number does not meet what it owes, and gives no address past the end
    // (`lang.md` 2.15).
    let text = &lus_testkit::program!("a_read_past_what_a_cell_holds_is_refused_2");
    let errors = own_errors(text);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2029") && errors[0].contains("stuck at `index`"),
        "{errors:?}"
    );
}

#[test]
fn a_const_that_asks_the_number_of_an_address_of_the_checker_is_stuck_at_address() {
    // An address of the checker's memory has no number, and the symbol
    // that stands for it is no variable of the program (`lang.md` 2.15).
    let text = &lus_testkit::program!(
        "a_const_that_asks_the_number_of_an_address_of_the_checker_is_stuck_at_address"
    );
    let errors = own_errors(text);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2029")
            && errors[0].contains("stuck at `address`, an external with no equation"),
        "{errors:?}"
    );
}

// ---- a key of array type read in a type (lang.md 2.10, 2.15) ---------------

#[test]
fn a_key_given_a_literal_is_the_list_of_its_full_cells_in_the_result() {
    // The result of the call names the key as a type names a literal: the
    // list of its full cells, and never the list of its values.
    let text =
        &lus_testkit::program!("a_key_given_a_literal_is_the_list_of_its_full_cells_in_the_result");
    let (errors, dump) = own(text);
    assert_eq!(errors, Vec::<String>::new());
    assert!(
        dump.contains("content_at(u32, contents(u32, [7, 8, 9, 10]), 0)"),
        "{dump}"
    );
}

#[test]
fn a_constant_bound_to_a_literal_is_given_to_a_key() {
    // The key computes `k` to its literal, though the types read `k` as the
    // list of its full cells.
    let text = &lus_testkit::program!("a_constant_bound_to_a_literal_is_given_to_a_key");
    let (errors, dump) = own(text);
    assert_eq!(errors, Vec::<String>::new());
    assert!(
        dump.contains("first(constant k, [7, 8, 9, 10])") || dump.contains("[7, 8, 9, 10]"),
        "{dump}"
    );
}

#[test]
fn a_proof_over_a_literal_given_to_an_array_is_decided_on_its_cells() {
    // The proof left out reads the array given before it as the list of
    // its full cells, for a key (case 1) and for a binder that runs alike
    // (case 2).
    for case in 1..=2 {
        let name =
            format!("a_proof_over_a_literal_given_to_an_array_is_decided_on_its_cells_case_{case}");
        assert_eq!(
            own_errors(&lus_testkit::program!(&name)),
            Vec::<String>::new(),
            "{name}"
        );
    }
    // An index past the bound is refused by the same computation.
    let text =
        &lus_testkit::program!("a_proof_over_a_literal_given_to_an_array_is_decided_on_its_cells");
    assert!(!own_errors(text).is_empty());
}

#[test]
fn a_constant_given_where_the_length_waits_for_a_default_is_its_value() {
    // The length of the array is known once the default of `lanes` is in,
    // so the cast of `k` waits for it, and `k` is a binding made after the
    // binders that cast stands under (`lang.md` 2.7, 3.4).
    let text = &lus_testkit::program!(
        "a_constant_given_where_the_length_waits_for_a_default_is_its_value"
    );
    assert_eq!(own_errors(text), Vec::<String>::new());
}
