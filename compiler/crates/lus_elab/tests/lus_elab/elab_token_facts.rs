//! What the checker states of the tokens in scope (`lang.md` 4.6), from
//! source, beside the library, so that the calls are the ones of the real
//! `memory`: a goal that holds by a fact of `placed`, and the same goal
//! with no token in scope, which is refused with its counterexample.

use lus_core::ids::GlobalId;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, top};

/// The disk with one file that is not on it, beside the library.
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

/// What a run of one source left: each error of the elaborator and of the
/// passes over the core, as its code and its text, and the dump of the core.
struct Left {
    errors: Vec<(String, String)>,
    dump: String,
}

/// Elaborates `text` beside the library and runs the passes over its core.
fn run(text: &str) -> Left {
    let text = text.to_string();
    lus_testkit::with_big_stack(move || {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_source_of_the_token_facts.lus");
        let files = WithSource {
            path: path.clone(),
            text,
        };
        let mut session = load(
            &files,
            &[("std".to_string(), library)],
            std::slice::from_ref(&path),
        );
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        let module = session
            .modules()
            .iter()
            .find(|module| session.sources.path(module.file) == path)
            .map(|module| module.id);
        let mut errors: Vec<(String, String)> = run
            .diagnostics()
            .iter()
            .chain(passes.iter())
            .filter(|diag| session.module_of_file(diag.loc.file) == module)
            .map(|diag| {
                (
                    diag.code.to_string(),
                    lus_diag::text::render_text(diag, &session.sources),
                )
            })
            .collect();
        // A program with no error goes through the kernel, which checks
        // each of its definitions again.
        if errors.is_empty() {
            let own: Vec<GlobalId> = run
                .declared()
                .iter()
                .filter(|declared| Some(declared.module) == module)
                .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
                .collect();
            let ctx = run.ctx();
            let cx = ctx.cx();
            let is_some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
            // Each definition named `main` is the `main` of its program
            // (`lang.md` 4.2).
            let mains: Vec<GlobalId> = run
                .definitions()
                .iter()
                .filter(|defined| ctx.text_of(defined.name) == "main")
                .map(|defined| defined.global)
                .collect();
            if let Err(refusals) = lus_kernel::check_program(
                cx.store(),
                cx.signature(),
                run.check_info(),
                &own,
                &is_some_value,
                &mains,
            ) {
                errors.extend(
                    refusals
                        .iter()
                        .map(|refusal| ("kernel".to_string(), format!("{:?}", refusal.why))),
                );
            }
        }
        let dump = match module {
            Some(module) => lus_elab::dump::print_module(&mut run, module),
            None => String::new(),
        };
        Left { errors, dump }
    })
}

/// The goal of `probe` holds where `held` gives it the access to a cell of
/// `T` at `at`, and is LUS3001 with a counterexample where `bare` only
/// mentions the access: a binder held at `ghost` is no token in scope, and
/// gives no fact. Each program is named after its test, `bare` with `_2`.
fn holds_by_the_token(name: &str) {
    let held = run(&lus_testkit::program!(name));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert!(held.dump.contains("placed("), "{}", held.dump);
    let bare = run(&lus_testkit::program!(&format!("{name}_2")));
    let codes: Vec<&str> = bare.errors.iter().map(|(code, _)| code.as_str()).collect();
    assert_eq!(codes, ["LUS3001"], "{:?}", bare.errors);
    let text = &bare
        .errors
        .first()
        .map(|(_, text)| text.clone())
        .unwrap_or_default();
    assert!(text.contains("counterexample"), "{text}");
    assert!(!bare.dump.contains("placed("), "{}", bare.dump);
}

/// The address of an access to a `u64` is a multiple of eight, so its low
/// bit is zero (`lang.md` 2.10): `align(u64)` is read as the number it is.
#[test]
fn the_low_bit_of_the_address_of_a_u64_is_zero() {
    holds_by_the_token("the_low_bit_of_the_address_of_a_u64_is_zero");
}

/// The address of an access is aligned for its type, whatever the type is.
#[test]
fn the_address_of_an_access_is_aligned_for_its_type() {
    holds_by_the_token("the_address_of_an_access_is_aligned_for_its_type");
}

/// The address of an access is not null.
#[test]
fn the_address_of_an_access_is_not_null() {
    holds_by_the_token("the_address_of_an_access_is_not_null");
}

/// The cell of an access ends below `2^64` (`lang.md` 4.6): with the eight
/// bytes of a `u64`, eight more than the number of its address is the
/// number of an address.
#[test]
fn the_cell_of_an_access_is_inside_the_numbers_of_addresses() {
    holds_by_the_token("the_cell_of_an_access_is_inside_the_numbers_of_addresses");
}

/// The same for any type, with its size as it is written.
#[test]
fn the_cell_of_an_access_of_any_type_is_inside() {
    holds_by_the_token("the_cell_of_an_access_of_any_type_is_inside");
}

/// The cell of a `u64` is at a multiple of eight and ends below `2^64`, so
/// it ends eight below `2^64` or more: a cell of `u64` one byte further
/// still ends below `2^64`, which is what a tag in the low bit owes
/// `with_address` (`lang.md` 2.10).
#[test]
fn a_cell_one_byte_into_an_aligned_cell_ends_inside() {
    holds_by_the_token("a_cell_one_byte_into_an_aligned_cell_ends_inside");
}

/// The call takes the access and gives it back: the function still gives
/// its access, and `placed` is called once for one address.
#[test]
fn the_access_is_given_back_and_the_fact_is_stated_once() {
    let out = run(&lus_testkit::program!(
        "the_access_is_given_back_and_the_fact_is_stated_once"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert_eq!(out.dump.matches("= placed(").count(), 1, "{}", out.dump);
}

/// A goal that speaks of no address and of no layout holds as it does with
/// no token in scope: the call that states the facts is written, and the
/// goal is decided from the bound of its own number.
#[test]
fn a_goal_of_other_numbers_holds_beside_the_facts_of_a_token() {
    let out = run(&lus_testkit::program!(
        "a_goal_of_other_numbers_holds_beside_the_facts_of_a_token"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(out.dump.contains("placed("), "{}", out.dump);
}

/// The codes a run left.
fn codes(left: &Left) -> Vec<&str> {
    left.errors.iter().map(|(code, _)| code.as_str()).collect()
}

/// The part of an access to a cell that has a size is at most 1
/// (`bounded`), and nothing says so of a part that no token is held at.
#[test]
fn the_part_of_an_access_is_at_most_one() {
    let held = run(&lus_testkit::program!(
        "the_part_of_an_access_is_at_most_one"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= bounded(").count(), 1, "{}", held.dump);
    let bare = run(&lus_testkit::program!(
        "the_part_of_an_access_is_at_most_one_2"
    ));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
    assert!(
        bare.errors
            .iter()
            .any(|(_, text)| text.contains("counterexample")),
        "{:?}",
        bare.errors
    );
}

/// `bounded` is of a cell that is not empty: at a type that nothing says
/// has a size the fact is not stated, and with `NaturalLess(0, size(T))` in scope it
/// is.
#[test]
fn the_part_is_bounded_only_where_the_cell_has_a_size() {
    let unsized_cell = run(&lus_testkit::program!(
        "the_part_is_bounded_only_where_the_cell_has_a_size"
    ));
    assert_eq!(
        codes(&unsized_cell),
        ["LUS3001"],
        "{:?}",
        unsized_cell.errors
    );
    assert!(
        !unsized_cell.dump.contains("bounded("),
        "{}",
        unsized_cell.dump
    );
    let sized = run(&lus_testkit::program!(
        "the_part_is_bounded_only_where_the_cell_has_a_size_2"
    ));
    assert_eq!(sized.errors, Vec::new(), "{}", sized.dump);
    assert!(sized.dump.contains("bounded("), "{}", sized.dump);
}

/// A whole access states no `bounded`: 1 is at most 1 with no fact.
#[test]
fn a_whole_access_states_no_bound() {
    let out = run(&lus_testkit::program!("a_whole_access_states_no_bound"));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(!out.dump.contains("bounded("), "{}", out.dump);
}

/// An access to a cell that is frozen is below 1 (`below_frozen`), and
/// with no `Frozen` in scope nothing says so.
#[test]
fn an_access_beside_the_frozen_of_its_cell_is_below_one() {
    let held = run(&lus_testkit::program!(
        "an_access_beside_the_frozen_of_its_cell_is_below_one"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(
        held.dump.matches("= below_frozen(").count(),
        1,
        "{}",
        held.dump
    );
    let bare = run(&lus_testkit::program!(
        "an_access_beside_the_frozen_of_its_cell_is_below_one_2"
    ));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
    assert!(
        bare.errors
            .iter()
            .any(|(_, text)| text.contains("counterexample")),
        "{:?}",
        bare.errors
    );
}

/// The access holds what the `Frozen` says: the two contents are one.
#[test]
fn an_access_holds_what_the_frozen_of_its_cell_says() {
    let held = run(&lus_testkit::program!(
        "an_access_holds_what_the_frozen_of_its_cell_says"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    let bare = run(&lus_testkit::program!(
        "an_access_holds_what_the_frozen_of_its_cell_says_2"
    ));
    assert_eq!(bare.errors.len(), 1, "{:?}", bare.errors);
}

/// A token that a call inside an expression gives has its facts right
/// after the binding the checker writes for the call (`lang.md` 4.6): the
/// statement the call stands in reads them.
#[test]
fn a_token_that_arrives_inside_an_expression_has_its_facts_there() {
    let held = run(&lus_testkit::program!(
        "a_token_that_arrives_inside_an_expression_has_its_facts_there"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(
        held.dump.matches("= placed(u64, source(at).to").count(),
        1,
        "{}",
        held.dump
    );
}

/// The same address with no token given beside it: nothing says that it is
/// not null.
#[test]
fn an_address_that_arrives_with_no_token_has_no_fact() {
    let bare = run(&lus_testkit::program!(
        "an_address_that_arrives_with_no_token_has_no_fact"
    ));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
}

/// The `Frozen` of the cell is found where it is a field of a record in
/// scope, as the search finds it (`lang.md` 4.6).
#[test]
fn the_frozen_of_a_cell_is_found_in_a_field_of_a_record() {
    let held = run(&lus_testkit::program!(
        "the_frozen_of_a_cell_is_found_in_a_field_of_a_record"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(
        held.dump.matches("= below_frozen(").count(),
        1,
        "{}",
        held.dump
    );
}

/// The move from a cell to its bytes reads the `Aligned` that was stated
/// of the access where it came into scope: `placed` is called once for the
/// address of the cell.
#[test]
fn the_move_to_the_bytes_reads_the_fact_that_was_stated() {
    let out = run(&lus_testkit::program!(
        "the_move_to_the_bytes_reads_the_fact_that_was_stated"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(out.dump.contains("= as_bytes("), "{}", out.dump);
    assert_eq!(
        out.dump.matches("= placed(u64, word").count(),
        1,
        "{}",
        out.dump
    );
}

/// Two whole accesses are at two addresses (`apart`): a goal that names
/// both is decided by the fact, in either order.
#[test]
fn two_whole_accesses_are_at_two_addresses() {
    for case in 1..=2 {
        let held = run(&lus_testkit::program!(&format!(
            "two_whole_accesses_are_at_two_addresses_case_{case}"
        )));
        assert_eq!(held.errors, Vec::new(), "{}", held.dump);
        assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
    }
}

/// A binder a call leaves out is a hole as `_` is: its goal names both
/// addresses, and the fact of the pair decides it (`lang.md` 4.6).
#[test]
fn a_binder_left_out_that_names_two_addresses_reads_their_pair() {
    let text =
        &lus_testkit::program!("a_binder_left_out_that_names_two_addresses_reads_their_pair");
    let held = run(text);
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
}

/// A fact of the result that the body leaves out is a hole at the exit, and
/// the exit gives back the two tokens it names: the pair is stated in front
/// of the exit, before the result takes them (`lang.md` 4.6).
#[test]
fn a_result_that_gives_two_tokens_back_reads_their_pair() {
    for case in 1..=2 {
        let held = run(&lus_testkit::program!(&format!(
            "a_result_that_gives_two_tokens_back_reads_their_pair_case_{case}"
        )));
        assert_eq!(held.errors, Vec::new(), "{}", held.dump);
        assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
    }
}

/// A call that takes two tokens and asks a fact that names both: the pair
/// is stated in front of the call, which takes the tokens it gives back.
#[test]
fn a_call_that_takes_two_tokens_reads_their_pair_first() {
    let text = &lus_testkit::program!("a_call_that_takes_two_tokens_reads_their_pair_first");
    let held = run(text);
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
}

/// Two halves of one cell sum to 1, not above: nothing says the addresses
/// differ. A goal that names one address of the two reads no pair.
#[test]
fn a_result_reads_no_pair_where_it_is_not_decided_or_not_named() {
    for case in 1..=2 {
        let bare = run(&lus_testkit::program!(&format!(
            "a_result_reads_no_pair_where_it_is_not_decided_or_not_named_case_{case}"
        )));
        assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
        assert!(!bare.dump.contains("= apart("), "{}", bare.dump);
    }
}

/// With the second access only mentioned, or with two halves, whose parts
/// do not sum above 1, nothing says that the addresses differ.
#[test]
fn two_addresses_are_not_apart_without_two_parts_above_one() {
    for case in 1..=2 {
        let bare = run(&lus_testkit::program!(&format!(
            "two_addresses_are_not_apart_without_two_parts_above_one_case_{case}"
        )));
        assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
        assert!(!bare.dump.contains("= apart("), "{}", bare.dump);
    }
}

/// A goal that names neither address states no pair.
#[test]
fn a_goal_that_names_no_address_states_no_pair() {
    let out = run(&lus_testkit::program!(
        "a_goal_that_names_no_address_states_no_pair"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(!out.dump.contains("= apart("), "{}", out.dump);
}

/// A goal that mentions no variable and holds by its own terms states no
/// pair, though a hypothesis in scope names both addresses (`lang.md` 4.6).
/// `Empty`, which mentions none and does not hold by itself, still reads
/// the pairs: see `the_contradiction_of_two_whole_accesses_proves_empty`.
#[test]
fn a_goal_that_holds_by_its_own_terms_reads_no_pair() {
    let out = run(&lus_testkit::program!(
        "a_goal_that_holds_by_its_own_terms_reads_no_pair"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(!out.dump.contains("= apart("), "{}", out.dump);
}

/// Two accesses at one address hold one content (`agree`), and with the
/// second only mentioned nothing says so.
#[test]
fn two_accesses_at_one_address_hold_one_content() {
    let held = run(&lus_testkit::program!(
        "two_accesses_at_one_address_hold_one_content"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= agree(u64").count(), 1, "{}", held.dump);
    let bare = run(&lus_testkit::program!(
        "two_accesses_at_one_address_hold_one_content_2"
    ));
    assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
}

/// The closure reads a hypothesis that two values differ (`lang.md` 3.2):
/// from `Not(Equal(p, q))`, which `apart` gives, and `Equal(r, q)`, the address
/// `p` is not `r`. With the second access only mentioned nothing says so.
#[test]
fn an_address_tied_to_a_second_token_is_apart_from_the_first() {
    let held = run(&lus_testkit::program!(
        "an_address_tied_to_a_second_token_is_apart_from_the_first"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
    let bare = run(&lus_testkit::program!(
        "an_address_tied_to_a_second_token_is_apart_from_the_first_2"
    ));
    assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
}

/// A hypothesis that two values differ, whose two sides the closure makes
/// equal, is a contradiction: it decides an equality goal in scope.
#[test]
fn two_whole_accesses_at_one_address_are_a_contradiction() {
    let held = run(&lus_testkit::program!(
        "two_whole_accesses_at_one_address_are_a_contradiction"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
    let bare = run(&lus_testkit::program!(
        "two_whole_accesses_at_one_address_are_a_contradiction_2"
    ));
    assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
}

/// A read at `r` is answered by the access at the address `r` is tied to:
/// the same-address rule of 3.2 answers it, with the first access apart or
/// not.
#[test]
fn a_request_at_a_tied_address_is_answered_by_the_token_there() {
    let out = run(&lus_testkit::program!(
        "a_request_at_a_tied_address_is_answered_by_the_token_there"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
}

/// A request for the `Allocation` at `r` compares `r` with the address `p` of
/// the one `Allocation` in scope. With two whole accesses the pair is stated and
/// the comparison is decided apart: there is no `Allocation` at `r` (LUS4018).
/// With the second access only mentioned it is not decided (LUS4008).
#[test]
fn a_request_at_a_tied_address_is_decided_apart_from_a_first_token() {
    let held = run(&lus_testkit::program!(
        "a_request_at_a_tied_address_is_decided_apart_from_a_first_token"
    ));
    assert_eq!(codes(&held), ["LUS4018"], "{:?}", held.errors);
    let bare = run(&lus_testkit::program!(
        "a_request_at_a_tied_address_is_decided_apart_from_a_first_token_2"
    ));
    assert_eq!(codes(&bare), ["LUS4008"], "{:?}", bare.errors);
}

/// `.Initialized` is injective (`lang.md` 3.2): two accesses at one address hold
/// one value, at the type of the cell.
#[test]
fn two_accesses_at_one_address_hold_one_value() {
    let held = run(&lus_testkit::program!(
        "two_accesses_at_one_address_hold_one_value"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    let bare = run(&lus_testkit::program!(
        "two_accesses_at_one_address_hold_one_value_2"
    ));
    assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
}

/// The goal `Empty` is decided by the same contradiction, so a goal of 3.1
/// holds beside it once the program states `Empty`.
#[test]
fn the_contradiction_of_two_whole_accesses_proves_empty() {
    let out = run(&lus_testkit::program!(
        "the_contradiction_of_two_whole_accesses_proves_empty"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
}

/// A hypothesis of function type from an order to an order is a guarded
/// fact of 3.1: with its guard in scope the goal holds, and without the
/// hypothesis it does not.
#[test]
fn a_hypothesis_of_function_type_is_read_as_a_guarded_fact() {
    let held = run(&lus_testkit::program!(
        "a_hypothesis_of_function_type_is_read_as_a_guarded_fact"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    let bare = run(&lus_testkit::program!(
        "a_hypothesis_of_function_type_is_read_as_a_guarded_fact_2"
    ));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
}

/// Two whole accesses to two ranges of one array do not meet
/// (`held_ranges_do_not_overlap`): where the second starts before the first ends, it ends
/// at or before its start. With the second access only mentioned, or held
/// at a half beside a half, nothing says so.
#[test]
fn two_ranges_of_one_array_do_not_meet() {
    let held = run(&lus_testkit::program!(
        "two_ranges_of_one_array_do_not_meet"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(
        held.dump.matches("= held_ranges_do_not_overlap(").count(),
        1,
        "{}",
        held.dump
    );
    let bare = run(&lus_testkit::program!(
        "two_ranges_of_one_array_do_not_meet_2"
    ));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
    assert!(
        !bare.dump.contains("= held_ranges_do_not_overlap("),
        "{}",
        bare.dump
    );
}
