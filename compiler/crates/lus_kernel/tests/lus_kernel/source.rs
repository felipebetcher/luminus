//! The kernel on programs written as source: each is elaborated over a
//! small library, the passes over the core accept it, and the kernel is
//! asked about every definition. What the kernel says of a term depends on
//! what the elaborator writes for it, so these are the rules of `lang.md`
//! read on the terms a program really gives: a some-type (2.3), a call that
//! is a term or is none (rule 6 of 1.3), a local with an address (2.10).

use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_term::ids::GlobalId;
use lus_testkit::memory_files::{self, MemoryFiles};

/// The files of a test, in memory.
struct Memory {
    map: MemoryFiles,
}

impl Files for Memory {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match self.map.get(path) {
            Some(text) => Ok(text.to_string()),
            None => Err(ReadError::NotFound),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        self.map.get(path)?;
        Some(memory_files::plain(path))
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let dir = memory_files::plain(dir);
        let prefix = if dir.is_empty() {
            String::new()
        } else {
            format!("{dir}/")
        };
        let below: Vec<&str> = self
            .map
            .paths()
            .filter_map(|path| path.strip_prefix(prefix.as_str()))
            .collect();
        if below.is_empty() {
            return None;
        }
        let mut found: Vec<String> = below
            .into_iter()
            .filter(|rest| rest.ends_with(".lus"))
            .map(str::to_string)
            .collect();
        found.sort();
        Some(found)
    }
}

/// What the kernel says of `main.lus` holding `text` over the library: the
/// definitions it refuses, each by its name with the reason. The elaborator
/// and the passes over the core accept the program, or the test stops.
fn kernel_says(text: &str) -> Vec<(String, Why)> {
    kernel_says_over(&lus_testkit::programs::over(
        &lus_testkit::suite_dir!(),
        text,
    ))
}

/// [`kernel_says`], over a library whose prelude is `prelude`.
fn kernel_says_over(files: &[(String, String)]) -> Vec<(String, Why)> {
    match judged_over(files) {
        Ok(refused) => refused,
        Err(shown) => panic!("{}", shown.join("\n")),
    }
}

/// What the kernel refuses of the program, or what the elaborator and the
/// passes over the core report of it, when they report anything: each
/// error as its code and its message.
fn judged_over(files: &[(String, String)]) -> Result<Vec<(String, Why)>, Vec<String>> {
    judged(MemoryFiles::with(files), false)
}

/// What the kernel says of the definitions of `main.lus` holding `text`
/// over the library of the repository, as [`kernel_says`] does over the
/// small one. The library is checked on its own, so what the kernel says of
/// it is left out here.
fn kernel_says_over_the_library(text: &str) -> Vec<(String, Why)> {
    kernel_says_over_the_library_as(text, false)
}

/// The same, where the elaborator writes no proof of a trace it finds, with
/// `bare`: each trace then stands by conversion alone.
fn kernel_says_over_the_library_as(text: &str, bare: bool) -> Vec<(String, Why)> {
    let std = lus_testkit::repo_root().join("std");
    let mut map = MemoryFiles::new();
    let listed = std::fs::read_dir(&std).unwrap_or_else(|error| panic!("{error}"));
    for entry in listed {
        let path = entry.unwrap_or_else(|error| panic!("{error}")).path();
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        if name.ends_with(".lus") {
            let read = std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{error}"));
            map.insert(&format!("lib/{name}"), &read);
        }
    }
    map.insert("main.lus", text);
    match judged_as(map, true, bare) {
        Ok(refused) => refused,
        Err(shown) => panic!("{}", shown.join("\n")),
    }
}

/// What the kernel refuses of `main.lus` over the library under `lib`, or
/// what the elaborator and the passes over the core report. With `own`,
/// only the refusals of the definitions of `main.lus` are kept.
fn judged(map: MemoryFiles, own: bool) -> Result<Vec<(String, Why)>, Vec<String>> {
    judged_as(map, own, false)
}

/// The same, where the elaborator writes no proof of a trace it finds,
/// with `bare` ([`lus_elab::trace::without_proofs`]).
fn judged_as(map: MemoryFiles, own: bool, bare: bool) -> Result<Vec<(String, Why)>, Vec<String>> {
    let roots = lus_testkit::programs::memory_roots(map.paths());
    let inputs = vec!["main.lus".to_string()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&Memory { map }, &roots, &inputs);
        collect(&mut session);
        let mut run = match bare {
            true => lus_elab::trace::without_proofs(|| lus_elab::elaborate(&session)),
            false => lus_elab::elaborate(&session),
        };
        let mut diagnostics = session.diagnostics().to_vec();
        diagnostics.extend(run.diagnostics().iter().cloned());
        diagnostics.extend(lus_elab::passes::run(&mut run));
        let shown: Vec<String> = diagnostics
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        if !shown.is_empty() {
            return Err(shown);
        }
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let owned: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| session.path_of(declared.module).ends_with("main.lus"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| ctx.text_of(name) == "self";
        // Each definition named `main` is the `main` of its program
        // (`lang.md` 4.2).
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| ctx.text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let answer = lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &mains,
        );
        Ok(answer
            .err()
            .unwrap_or_default()
            .iter()
            .filter(|refusal| !own || owned.contains(&refusal.global))
            .map(|refusal| {
                let name = cx
                    .signature()
                    .global(refusal.global)
                    .map_or_else(String::new, |decl| ctx.text_of(decl.name));
                (name, refusal.why)
            })
            .collect())
    })
}

/// The kernel accepts every definition of the program.
#[track_caller]
fn accepted(text: &str) {
    assert_eq!(kernel_says(text), Vec::new());
}

// ---- an action is not a term ----------------------------------------------------

#[test]
fn the_kernel_lists_no_instance_as_an_action() {
    // An instance is a constructor applied to the names of functions: it
    // calls nothing, so it is no action (rule 6 of `lang.md` 1.3), and both
    // checkers accept the library.
    assert_eq!(
        kernel_says(&lus_testkit::program!(
            "the_kernel_lists_no_instance_as_an_action"
        )),
        Vec::new()
    );
}

#[test]
fn a_type_applied_to_an_instance_that_holds_actions_stands_in_a_type() {
    // A type former is a callee of class `ghost`: no binder of it is in the
    // program, so no argument of it is a code address the call could run,
    // and the call is a term whatever its arguments hold (rule 6 of
    // `lang.md` 1.3, 2.3, 2.5). `odd` holds `odd_touch`, which takes a
    // token.
    accepted(&lus_testkit::program!(
        "a_type_applied_to_an_instance_that_holds_actions_stands_in_a_type"
    ));
}

#[test]
fn an_erased_function_is_given_an_instance_that_holds_actions() {
    // The instance is a term (rule 6 of `lang.md` 1.3), so it stands where
    // nothing runs.
    accepted(&lus_testkit::program!(
        "an_erased_function_is_given_an_instance_that_holds_actions"
    ));
}

#[test]
fn an_erased_function_states_a_fact_of_a_call_through_its_parameter() {
    // An erased function holds every binder at `ghost` (`lang.md` 1.2), and a
    // call through a function value held at `ghost` is a term (rule 6 of 1.3),
    // so its result type speaks of the call, and of a call given the value.
    accepted(&lus_testkit::program!(
        "an_erased_function_states_a_fact_of_a_call_through_its_parameter"
    ));
}

#[test]
fn one_binding_of_a_call_through_a_parameter_is_one_value() {
    // The call is no term, so its binding names a new value (rule 6 of
    // `lang.md` 1.3, 2.7): the name is equal to itself, and a block that
    // binds the call gives a new value of its own.
    accepted(&lus_testkit::program!(
        "one_binding_of_a_call_through_a_parameter_is_one_value"
    ));
}

#[test]
fn the_state_of_an_instance_is_the_type_it_was_given() {
    // A field of an instance computes to what the constructor was given
    // (`lang.md` 2.4).
    assert_eq!(
        kernel_says(&lus_testkit::program!(
            "the_state_of_an_instance_is_the_type_it_was_given"
        )),
        Vec::new()
    );
}

// ---- a local with an address ------------------------------------------------------

#[test]
fn a_local_with_an_address_is_read_beside_an_operator_in_a_branch() {
    // `x` is a cell, so its read is a call of `read`, bound in front of
    // the statement with its equation taken apart, as `.Reflexivity = same;` does
    // (`lang.md` 2.7, 2.10). The operator is bound after it, and the proof
    // it owes stands in the branch of that equation: there the value read
    // is the content, by conversion (2.6).
    let refused = kernel_says_over_the_library(&lus_testkit::program!(
        "kernel_says_over_the_library/a_local_with_an_address_is_read_beside_an_operator_in_a_branch"
    ));
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_match_whose_branch_binds_a_call_is_bound_to_a_new_value() {
    // The `match` statement moves the `Host`, so it is bound in front of the
    // block, and the result reads the `Host` off that binding. Its branch
    // binds a local with an address and a call that is no term, so the
    // binding is a new value (`lang.md` 2.7): every read of it is one value,
    // even where `mode` is known and the `match` could be unfolded.
    let refused = kernel_says_over_the_library(
        "(Host) = std.effects;\n\
         effects = std.effects;\n\
         (Pointer, Access) = std.memory;\n\
         public external take: function (\n\
         \x20   done: List(effects.Event) = _,\n\
         \x20   host: Host(done) = _,\n\
         \x20   at: Pointer(u64),\n\
         \x20   old: ghost u64 = _,\n\
         \x20   access: Access(at, old) = _,\n\
         ) -> (host: Host(append(_, done)), access: Access(at, old));\n\
         public Mode = free type { public Off, public On };\n\
         public mode: Mode = .On;\n\
         public demo = function (done: List(effects.Event), host: Host(done))\n\
         \x20   -> (host: Host(append(_, done)) = _) {\n\
         \x20   match mode {\n\
         \x20       .Off { }\n\
         \x20       .On {\n\
         \x20           count: u64 = 0;\n\
         \x20           take(at = count.pointer);\n\
         \x20       }\n\
         \x20   };\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_local_array_holds_the_contents_of_its_literal() {
    // The cell of a local array is written with its value, so its access
    // says the cell holds that value. An array in an erased position is
    // the list of the contents of its cells (`lang.md` 2.10), and the cells
    // of `[seed, 1, 2]` are full: the content is `contents([seed, 1, 2])`.
    accepted(&lus_testkit::program!(
        "a_local_array_holds_the_contents_of_its_literal"
    ));
    // The cells of `[seed; 4]` are full too: the content is
    // `[.Initialized(seed); 4]`.
    accepted(&lus_testkit::program!(
        "a_local_array_holds_the_contents_of_its_literal_2"
    ));
}

// ---- a some-type ------------------------------------------------------------------

#[test]
fn a_local_of_a_some_type_is_a_cell_of_it() {
    // `shelf.pointer` is a `Pointer(Shelf(T = u64))`: the cell holds some `Shelf`,
    // the tuple of its `items`, erased, and of the value, named `self`
    // (`lang.md` 2.3, 2.10).
    accepted(&lus_testkit::program!(
        "a_local_of_a_some_type_is_a_cell_of_it"
    ));
}

#[test]
fn the_address_of_a_dependent_field_is_taken_alike_by_both_checkers() {
    accepted(&lus_testkit::program!(
        "the_address_of_a_dependent_field_is_taken_alike_by_both_checkers"
    ));
}

#[test]
fn a_read_through_the_address_of_a_dependent_field_is_accepted() {
    // The cell of `data` is a some-type of `capacity` and the field, `(capacity: 0
    // u64, self: Pointer(Array(u64, natural(cap))))`, and its read asks it full.
    // Its layout is known whatever `capacity` is, so `Filled` of what it holds
    // computes (`lang.md` 2.10, 3.1).
    let refused = kernel_says_over_the_library(&lus_testkit::program!(
        "kernel_says_over_the_library/a_read_through_the_address_of_a_dependent_field_is_accepted"
    ));
    assert_eq!(refused, Vec::new());
}

// ---- an array in an erased position -----------------------------------------------

#[test]
fn a_repeat_of_a_count_that_is_no_number_is_the_content_of_an_array_of_that_length() {
    // `[.Uninitialized; n]` is a list of `n` contents, whatever `n` is, so it is
    // the content of an `Array(T, n)` (`lang.md` 2.10, 2.11). It is a call
    // of `replicate`, whose body waits on `n`.
    accepted(&lus_testkit::program!(
        "a_repeat_of_a_count_that_is_no_number_is_the_content_of_an_array_of_that_length"
    ));
}

/// The program is refused for a list that is not of the length of its
/// array, and for nothing else: by the checker, with the one error of that
/// list, the length it owes (LUS3001 or LUS3002) or a type mismatch where
/// the list has no length the checker reads (LUS2001), which leaves the
/// kernel nothing to read, or by
/// the kernel, which refuses `f` for a type that is not the one its place
/// asks for. Either way the two checkers agree that the program is wrong;
/// the rule of the kernel alone is asked of terms built by hand, in
/// `refuse/lengths.rs`.
#[track_caller]
fn wrong_length(text: &str) {
    wrong_length_over(&lus_testkit::programs::over(
        &lus_testkit::suite_dir!(),
        text,
    ));
}

/// [`wrong_length`], over a library whose prelude is `prelude`.
#[track_caller]
fn wrong_length_over(files: &[(String, String)]) {
    match judged_over(files) {
        Err(shown) => {
            let one = matches!(shown.as_slice(), [only]
                if (only.starts_with("LUS2001: expected `Array(")
                    && only.contains("found `List("))
                    || ((only.starts_with("LUS3001: ") || only.starts_with("LUS3002: "))
                        && only.contains("owes that its length is")));
            assert!(one, "{}", shown.join("\n"));
        }
        Ok(refused) => {
            assert_eq!(refused, vec![("f".to_string(), Why::Mismatch)]);
        }
    }
}

#[test]
fn an_empty_list_is_no_content_of_an_array_of_five_cells() {
    // `array_length` gives `Equal(length(a), n)` of any erased array (`lang.md`
    // 2.10), so a list of another length given for one proves a false
    // equation: `.Nil` for five cells proves `Equal(0, 5)`.
    wrong_length(&lus_testkit::program!(
        "an_empty_list_is_no_content_of_an_array_of_five_cells"
    ));
}

#[test]
fn a_list_whose_length_a_fact_in_scope_states_is_the_content_of_an_array() {
    accepted(&lus_testkit::program!(
        "a_list_whose_length_a_fact_in_scope_states_is_the_content_of_an_array"
    ));
}

#[test]
fn a_list_written_out_onto_a_list_is_one_longer_for_each_item() {
    // `length` computes through `.Prepend` (`lang.md` 2.10). `two_more` is no
    // function the checker knows: its call unfolds to the list it writes.
    accepted(&lus_testkit::program!(
        "a_list_written_out_onto_a_list_is_one_longer_for_each_item"
    ));
    wrong_length(&lus_testkit::program!(
        "a_list_written_out_onto_a_list_is_one_longer_for_each_item_2"
    ));
}

#[test]
fn an_append_is_as_long_as_its_two_lists() {
    accepted(&lus_testkit::program!(
        "an_append_is_as_long_as_its_two_lists"
    ));
    wrong_length(&lus_testkit::program!(
        "an_append_is_as_long_as_its_two_lists_2"
    ));
}

#[test]
fn a_repeat_is_as_long_as_its_count() {
    accepted(&lus_testkit::program!("a_repeat_is_as_long_as_its_count"));
    wrong_length(&lus_testkit::program!("a_repeat_is_as_long_as_its_count_2"));
}

// ---- a closed repeat -------------------------------------------------------------

// A closed `replicate(n, e)` is kept as that call and its `n` cells are
// never made: `length` of it is `n`, `content_at` of it at a closed index is
// `e` below `n` and `.Uninitialized` from `n` on, and two of them are compared by
// their counts and copies (`lang.md` 2.11). The count here is far past what
// a list of cells could hold.

#[test]
fn the_length_of_a_long_repeat_is_its_count_by_conversion() {
    accepted(&lus_testkit::program!(
        "the_length_of_a_long_repeat_is_its_count_by_conversion"
    ));
}

#[test]
fn a_cell_of_a_long_repeat_is_the_copy_below_its_count_and_empty_from_it_on() {
    accepted(&lus_testkit::program!(
        "a_cell_of_a_long_repeat_is_the_copy_below_its_count_and_empty_from_it_on"
    ));
}

#[test]
fn two_long_repeats_are_equal_by_their_counts_and_copies() {
    accepted(&lus_testkit::program!(
        "two_long_repeats_are_equal_by_their_counts_and_copies"
    ));
}

// A write at a closed index over a closed repeat, and a write over such a
// write, is kept as that call: `length` of it is the count, `content_at` of
// it at a closed index is the last content written there, or the copy where
// nothing was, and `.Uninitialized` from the count on, and `contents` of a repeat
// is the repeat of `.Initialized` of its copy (`lang.md` 2.11).

#[test]
fn a_cell_written_over_a_long_repeat_is_the_last_content_written_there() {
    accepted(&lus_testkit::program!(
        "a_cell_written_over_a_long_repeat_is_the_last_content_written_there"
    ));
}

#[test]
fn a_cell_written_at_the_end_of_a_long_local_array_is_read_back() {
    // `data` holds `[.Initialized(7); 100000]` and then that list written at its
    // last cell: the read owes that cell full, and gives its content, each
    // found off the calls and not the `100000` cells.
    let refused = kernel_says_over_the_library(&lus_testkit::program!(
        "kernel_says_over_the_library/a_cell_written_at_the_end_of_a_long_local_array_is_read_back"
    ));
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_local_array_of_many_cells_costs_what_one_of_four_does() {
    // The content of `xs` is `[.Initialized(0); 100000]` until the write, and then
    // that list with one cell set: its length, and the cell read back, are
    // each found without the `100000` cells.
    let refused = kernel_says_over_the_library(&lus_testkit::program!(
        "kernel_says_over_the_library/a_local_array_of_many_cells_costs_what_one_of_four_does"
    ));
    assert_eq!(refused, Vec::new());
}

#[test]
fn an_array_of_many_cells_is_passed_by_value_as_one_of_four_is() {
    // The read of `xs` owes `Filled` of `[.Initialized(1); 100000]`: its class is
    // read off the sort `FilledCells` declares, and its proof is compared
    // with the goal by the repeat each holds, not by its cells.
    let refused = kernel_says_over_the_library(&lus_testkit::program!(
        "kernel_says_over_the_library/an_array_of_many_cells_is_passed_by_value_as_one_of_four_is"
    ));
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_take_that_fits_is_as_long_as_its_count() {
    // The prelude proves the length of a `take` whose count is at most the
    // length it takes from, so the count has to be decided so.
    accepted(&lus_testkit::program!(
        "a_take_that_fits_is_as_long_as_its_count"
    ));
    wrong_length(&lus_testkit::program!(
        "a_take_that_fits_is_as_long_as_its_count_2"
    ));
}

#[test]
fn a_drop_is_as_long_as_what_is_left_and_truncates() {
    accepted(&lus_testkit::program!(
        "a_drop_is_as_long_as_what_is_left_and_truncates"
    ));
    // With `k` at most `n`, what is left and `k` make `n`.
    accepted(&lus_testkit::program!(
        "a_drop_is_as_long_as_what_is_left_and_truncates_2"
    ));
    // Past the end nothing is left, so no `r` with `r + k = n` is the
    // length without the order.
    wrong_length(&lus_testkit::program!(
        "a_drop_is_as_long_as_what_is_left_and_truncates_3"
    ));
}

#[test]
fn an_update_is_as_long_as_the_list_it_changes() {
    accepted(&lus_testkit::program!(
        "an_update_is_as_long_as_the_list_it_changes"
    ));
    wrong_length(&lus_testkit::program!(
        "an_update_is_as_long_as_the_list_it_changes_2"
    ));
}

#[test]
fn the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list() {
    accepted(&lus_testkit::program!(
        "the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list"
    ));
    wrong_length(&lus_testkit::program!(
        "the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list_2"
    ));
}

#[test]
fn a_range_of_an_array_is_a_take_of_a_drop() {
    // The content of the range of `count` cells from `from` (`lang.md`
    // 2.10): what is left after `from` holds `count` cells, by the order.
    accepted(&lus_testkit::program!(
        "a_range_of_an_array_is_a_take_of_a_drop"
    ));
    wrong_length(&lus_testkit::program!(
        "a_range_of_an_array_is_a_take_of_a_drop_2"
    ));
}

#[test]
fn an_array_mended_with_a_range_changed_keeps_its_length() {
    // `append(take(from, cells), append(r, drop(natural_sum(from, count), cells)))`
    // (`lang.md` 2.10): `from`, `count` and what is left make `n`.
    accepted(&lus_testkit::program!(
        "an_array_mended_with_a_range_changed_keeps_its_length"
    ));
    wrong_length(&lus_testkit::program!(
        "an_array_mended_with_a_range_changed_keeps_its_length_2"
    ));
}

#[test]
fn a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact() {
    wrong_length(&lus_testkit::program!(
        "a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact"
    ));
    accepted(&lus_testkit::program!(
        "a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact_2"
    ));
}

/// What the kernel refuses of the program over a library whose prelude is
/// `prelude`.
fn refused_over(files: &[(String, String)]) -> Vec<(String, Why)> {
    kernel_says_over(files)
}

#[test]
fn a_length_is_read_by_an_equation_only_where_the_library_states_it() {
    // The length of an `append` is read by the lemma `length_of_append_is_sum_of_lengths` of the
    // prelude (`lang.md` 2.10, 3.1). A prelude that proves that equation
    // under another name states no lemma the checker knows: nothing decides
    // the length of the list, and the program is refused.
    let text =
        &lus_testkit::program!("a_length_is_read_by_an_equation_only_where_the_library_states_it");
    accepted(text);
    // The prelude of the second program names the lemma `append_long`.
    wrong_length_over(&lus_testkit::program_files!(
        "a_length_is_read_by_an_equation_only_where_the_library_states_it_2"
    ));
}

#[test]
fn a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers() {
    // `update_keeps_length` here says that an update is one longer than its list.
    // It is declared, so it is an assumption (`lang.md` 3): the length of an
    // `update` is read by the equation it states (2.10, 3.1), and the kernel
    // checks the proof the list carries against that statement.
    let text =
        &lus_testkit::program!("a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers");
    accepted(text);
    // By that equation the update is not as long as its list.
    // The second and the third program state it in their prelude.
    wrong_length_over(&lus_testkit::program_files!(
        "a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers_2"
    ));
    // It is one longer, and the two checkers agree on it.
    assert_eq!(
        refused_over(&lus_testkit::program_files!(
            "a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers_3"
        )),
        Vec::new()
    );
}

// ---- a tracked function ---------------------------------------------------------

#[test]
fn a_cast_of_a_token_in_a_tracked_function_is_a_term() {
    // `cut` asks an `Own` of a join, and `token` is one by the law
    // `core_left`: the checker writes a `cast` of the token. `cast` runs and
    // is no action, since neither its binders nor its result are known to
    // be used once, so its call in the body of a tracked function is a
    // term, as it is in a type (rule 6 of `lang.md` 1.3). `algebra.core` is
    // a field of a value of a type of class `ghost`: a function value held at
    // `ghost`, and a call through it is a term too.
    accepted(&lus_testkit::program!(
        "a_cast_of_a_token_in_a_tracked_function_is_a_term"
    ));
}

#[test]
fn a_tracked_function_given_as_a_parameter_is_called_in_a_tracked_function() {
    // The type of a tracked function is of class `ghost`, so `change` is held at
    // `ghost` and its call only mentions it. The call counts its tokens: `held`
    // is used once there (rules 2 and 6 of `lang.md` 1.3).
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/a_tracked_function_given_as_a_parameter_is_called_in_a_tracked_function"
        ),),
        Vec::new(),
    );
}

#[test]
fn a_hole_of_no_mask_is_decided_by_looking_at_the_type() {
    // `lang.md` 4.8: a function type and the two sides of a `Trade` are not
    // read, and a type variable is read from the fact in scope.
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/a_hole_of_no_mask_is_decided_by_looking_at_the_type"
        ),),
        Vec::new(),
    );
}

#[test]
fn a_family_of_facts_is_read_at_the_instance_its_result_matches() {
    // `lang.md` 3, "The `decided` term": `each` says `Splits(F(k))` for
    // every `k`, and the part asked is `F(.Successor(k))`.
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/a_family_of_facts_is_read_at_the_instance_its_result_matches"
        ),),
        Vec::new(),
    );
}

#[test]
fn a_shell_splits() {
    // `lang.md` 3.7: a `Shell` has a part and holds no token.
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/a_shell_splits"
        ),),
        Vec::new(),
    );
}

#[test]
fn a_function_that_runs_erases_a_result_of_class_0() {
    // `lang.md` 1.2: `pin` runs, since it takes a token, and its result is
    // a fact. The value its body ends in is erased, and the call that
    // takes the token is counted.
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/a_function_that_runs_erases_a_result_of_class_0"
        ),),
        Vec::new(),
    );
}

#[test]
fn a_const_opens_the_heap_of_the_checker_and_closes_it() {
    // `lang.md` 2.15: `checker_heap` gives the `Heap` of the checker's
    // memory and `close_checker_heap` takes it back. The term of a `constant`
    // runs as code there, and its tokens are counted.
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/a_const_opens_the_heap_of_the_checker_and_closes_it"
        ),),
        Vec::new(),
    );
}

#[test]
fn a_read_of_a_cell_whose_content_is_a_match_is_accepted() {
    // The example of `lang.md` 4.6: the access found under each case holds
    // `.Initialized` of the `match` of the two contents, and the read solves the
    // value read with it. The `match` names `x` and `y` only, so it does
    // not mention the value read.
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/a_read_of_a_cell_whose_content_is_a_match_is_accepted"
        ),),
        Vec::new(),
    );
}

#[test]
fn a_closed_loop_in_a_type_computes_its_length() {
    // `lang.md` 1.3, 2.14: a closed loop computes in a type as any term
    // does. Here it is the length of an array, which the layout of the cell
    // and the facts of its access read as the number it computes to.
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/a_closed_loop_in_a_type_computes_its_length"
        ),),
        Vec::new(),
    );
}

/// What the kernel refuses of the definitions named in `names`, of the
/// program `text` over the library of the repository.
fn kernel_says_of_own(text: &str, names: &[&str]) -> Vec<(String, Why)> {
    kernel_says_over_the_library(text)
        .into_iter()
        .filter(|(name, _)| names.contains(&name.as_str()))
        .collect()
}

#[test]
fn a_lambda_captures_a_value_of_a_class_not_known_where_a_fact_says_it_is_objective() {
    // `lang.md` 2.5: `x: T` with `T: tracked Type` may be an `In` at a call,
    // so a lambda that mentions it needs `Objective(T)` in scope: as a
    // variable, or as a field of a variable in scope, as `law.plain` of
    // `logical.lus`. With neither, the checker refuses it first (LUS4028).
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_lambda_captures_a_value_of_a_class_not_known_where_a_fact_says_it_is_objective"
    );
    assert_eq!(kernel_says_of_own(text, &["known", "field"]), Vec::new());
}

#[test]
fn the_proof_of_the_length_of_a_list_given_for_an_array_captures_nothing() {
    // `lang.md` 2.10: `append(front, back)` stands for an `Array(T, n)`,
    // and the checker carries the proof of its length with it. That proof
    // is the checker's decision of a goal of 3.1, which mentions `back`,
    // and a lambda in it is no capture of the program (2.5).
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/the_proof_of_the_length_of_a_list_given_for_an_array_captures_nothing"
    );
    assert_eq!(kernel_says_of_own(text, &["glue"]), Vec::new());
}

#[test]
fn a_hypothesis_a_decided_hole_holds_captures_nothing() {
    // `lang.md` 3, 2.5: the length of `append(contents(items), ...)` is
    // stated by the checker in front of the hole of `take_past_end_is_whole_list`, and the
    // hole holds it. A lambda in that statement is the checker's, over
    // `items`, which the goal mentions: no capture of the program.
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_hypothesis_a_decided_hole_holds_captures_nothing"
    );
    assert_eq!(kernel_says_of_own(text, &["fits"]), Vec::new());
}

#[test]
fn a_depth_is_computed_wherever_it_stands_in_a_goal() {
    // `lang.md` 3.6: outside `NaturalLess(depth(P), level)`, `depth(P)` is `ghost` when
    // `P` reaches no bound, that bound when it reaches one, and the larger
    // of the bounds when it reaches several, an unknown tied to each pair by
    // two guarded facts. On a type variable it is an atom, which the fact
    // in scope speaks of.
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_depth_is_computed_wherever_it_stands_in_a_goal"
    );
    let names = ["both", "three", "single", "none", "sum", "generic"];
    assert_eq!(kernel_says_of_own(text, &names), Vec::new());
}

#[test]
fn a_call_through_an_erased_function_read_off_a_record_is_a_term() {
    // `lang.md` 1.2, rule 6 of 1.3: `stays` gives a fact and takes nothing
    // used once, so it is an erased function, and a value of its type is
    // held at `ghost`. Such a value is closed, so a call through it is a term,
    // and stands in an erased field as it stands bound in front.
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_call_through_an_erased_function_read_off_a_record_is_a_term"
    );
    assert_eq!(kernel_says_of_own(text, &["uses"]), Vec::new());
}

#[test]
fn a_definition_that_hands_an_action_to_a_call_is_an_action() {
    // Rule 6 of `lang.md` 1.3, read as 2.8 reads what may not end: a body
    // that mentions an action where it runs calls one, at the head of a
    // call or not. `boxed` binds a local with an address, so it is an
    // action. `bound` and `nested` hand it to `twice`, which calls it, so
    // both are actions too, and the table the checker gives says so.
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_definition_that_hands_an_action_to_a_call_is_an_action"
    );
    let names = ["boxed", "twice", "id", "bound", "nested"];
    assert_eq!(kernel_says_of_own(text, &names), Vec::new());
}

// ---- the indices of a `match` -----------------------------------------------------

#[test]
fn two_tuples_of_one_tuple_type_split_field_by_field() {
    // `lang.md` 2.6: the index `(m, n)` against `(x, x)` gives `m = x` and
    // `n = x`, so the branch knows `m` and `n` equal.
    accepted(&lus_testkit::program!(
        "two_tuples_of_one_tuple_type_split_field_by_field"
    ));
}

// ---- a loop -------------------------------------------------------------------------

#[test]
fn a_loop_that_is_no_action_stands_in_a_type_with_its_own_calls() {
    // `lang.md` 2.14, rule 6 of 1.3: the name of a loop is called in its
    // body only, so it is known, and the loop calls no action: the type of
    // `a ^ z` names the loop, and the call of its name there is a term.
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_loop_that_is_no_action_stands_in_a_type_with_its_own_calls"
    );
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

// ---- a constant -------------------------------------------------------------------

#[test]
fn a_constant_holds_the_address_of_a_cell_of_another_constant() {
    // `lang.md` 2.15: `index` at a closed index inside a constant gives
    // `at_cell(table.pointer, 1)`, a symbol and a constant offset, so the
    // `constant` computes to a value form and no call runs.
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_constant_holds_the_address_of_a_cell_of_another_constant"
    );
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

#[test]
fn a_loop_bound_to_a_local_stands_in_the_type_of_a_comparison() {
    // `lang.md` 2.14, rule 6 of 1.3: the type of `sum == 3` names the loop
    // `sum` stands for, with the fuel the checker infers; the loop calls no
    // action, so it is a term there, its own calls too.
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_loop_bound_to_a_local_stands_in_the_type_of_a_comparison"
    );
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

#[test]
fn a_call_through_a_parameter_of_a_lambda_named_in_a_type_is_a_term() {
    // `lang.md` 1.1, rule 6 of 1.3: `d` is a call that is a term, so the
    // equation of `match d` names it, and the lambda it is given stands in
    // a type. A parameter that a term in an erased position binds is held
    // at `ghost`, so the call through `g` there is a term.
    let text = &lus_testkit::program!(
        "kernel_says_over_the_library/a_call_through_a_parameter_of_a_lambda_named_in_a_type_is_a_term"
    );
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

// ---- what is read of a cell is its content ---------------------------------------

/// In the branch of a read where the value read is the cell's content, a
/// machine call on it computes as the elaborator computes it, and a call
/// that is no term, read twice under the same values, is one value
/// (`lang.md` 2.10, rule 6 of 1.3): the trace the second `match` starts
/// from converts with no proof of it.
#[test]
fn a_value_read_where_the_content_is_known_computes_and_a_binding_read_twice_is_one() {
    assert_eq!(
        kernel_says_over_the_library_as(
            &lus_testkit::program!("kernel_says_over_the_library/read_then_two_matches"),
            true
        ),
        Vec::new()
    );
    assert_eq!(
        kernel_says_over_the_library(&lus_testkit::program!(
            "kernel_says_over_the_library/read_then_two_matches"
        )),
        Vec::new()
    );
}
