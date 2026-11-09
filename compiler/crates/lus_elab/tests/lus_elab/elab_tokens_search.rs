//! The search for a token (`lang.md` 2.3, 2.5, 2.7 and 4.6), from source: a
//! binder declared `tracked` that a call leaves out is found among the
//! tokens in scope, by its type.
//!
//! Every test runs over one small library, the module `std.tokens`: two
//! declared token types, functions that make one, take one and take one of
//! each, a tracked function with a body, a `tracked type` with one
//! constructor, one whose index leaves one constructor of two, and one whose
//! constructor only the library sees.
//!
//! A program that passes leaves the dump of its core beside this file, and a
//! program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

use crate::elab_lib;
use std::path::PathBuf;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_term::ids::GlobalId;
use lus_testkit::snapshot;

/// What one run left.
struct Out {
    /// The code of each error, the ones of the elaborator and then the ones
    /// of the passes over the core.
    codes: Vec<String>,
    /// The errors as a reader sees them, in the same order.
    text: String,
    /// The dump of the core of `main.lus`.
    dump: String,
    /// What the kernel refuses of `main.lus`, where the checker reports
    /// nothing.
    kernel: Vec<String>,
}

/// Elaborates one file over the library and runs the passes over its core.
fn run(text: &str) -> Out {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), text));
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    let kernel = match diagnostics.is_empty() {
        true => kernel(&session, &run),
        false => Vec::new(),
    };
    Out {
        kernel,
        codes: diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect(),
        text: diagnostics
            .iter()
            .map(|diag| render_text(diag, &session.sources))
            .collect::<Vec<String>>()
            .join("\n"),
        dump,
    }
}

/// The kernel over the definitions of `main.lus`: what it refuses.
fn kernel(session: &lus_elab::session::Session, run: &top::Elaboration) -> Vec<String> {
    let own: Vec<GlobalId> = run
        .declared()
        .iter()
        .filter(|declared| session.name_of(declared.module) == "main")
        .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
        .collect();
    let ctx = run.ctx();
    let cx = ctx.cx();
    let is_some_value = |name| ctx.text_of(name) == lus_term::term::SOME_VALUE;
    // Each definition named `main` is the `main` of its program
    // (`lang.md` 4.2).
    let mains: Vec<GlobalId> = run
        .definitions()
        .iter()
        .filter(|defined| ctx.text_of(defined.name) == "main")
        .map(|defined| defined.global)
        .collect();
    match lus_kernel::check_program(
        cx.store(),
        cx.signature(),
        run.check_info(),
        &own,
        &is_some_value,
        &mains,
    ) {
        Ok(()) => Vec::new(),
        Err(refusals) => refusals
            .iter()
            .map(|refusal| format!("{:?}", refusal.why))
            .collect(),
    }
}

/// Where the snapshots of this file live: beside its programs.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::suite_dir!().join(name)
}

/// A program that elaborates and that every pass accepts. Its core is the
/// snapshot `name.core`.
fn accepted(name: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.core")), &out.dump);
    out
}

/// A program with one error, of that code. What the error prints is the
/// snapshot `name.txt`.
fn refused(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.txt")), &out.text);
    out
}

// ---- what passes ----------------------------------------------------------------

/// A call used as a statement leaves the token it gives in scope with no
/// name (`lang.md` 2.7), and the next call finds it: `spend` writes `x` and
/// leaves `token` out.
#[test]
fn a_token_made_by_a_statement_is_found_by_the_next_call() {
    let out = accepted(
        "a_token_made_by_a_statement_is_found_by_the_next_call",
        &lus_testkit::program!("a_token_made_by_a_statement_is_found_by_the_next_call"),
    );
    assert!(out.dump.contains("spend(make().token, x)"), "{}", out.dump);
}

/// Two tokens of two types are in scope, and each request takes the one of
/// its type, whatever order they came in.
#[test]
fn two_tokens_of_two_types_are_each_found() {
    accepted(
        "two_tokens_of_two_types_are_each_found",
        &lus_testkit::program!("two_tokens_of_two_types_are_each_found"),
    );
}

/// A local that holds a record is its fields (`lang.md` 2.10): the token in
/// the value `keep` gives is found as a field of `kept`.
#[test]
fn a_token_is_found_among_the_fields_of_a_local_record() {
    let out = accepted(
        "a_token_is_found_among_the_fields_of_a_local_record",
        &lus_testkit::program!("a_token_is_found_among_the_fields_of_a_local_record"),
    );
    assert!(out.dump.contains("take(kept.token)"), "{}", out.dump);
}

/// A binding moves its value into its name, also where the value is a path
/// (`lang.md` 2.7): the token is found under the new name, and the old one
/// holds it no longer (`lang.md` 4.6).
#[test]
fn a_token_bound_to_a_new_name_is_found_under_it() {
    let out = accepted(
        "a_token_bound_to_a_new_name_is_found_under_it",
        &lus_testkit::program!("a_token_bound_to_a_new_name_is_found_under_it"),
    );
    assert!(out.dump.contains("spend(mine, x)"), "{}", out.dump);
}

/// The same for a record bound to a new name: its token is a field of the
/// new name.
#[test]
fn a_record_bound_to_a_new_name_gives_its_token_under_it() {
    let out = accepted(
        "a_record_bound_to_a_new_name_gives_its_token_under_it",
        &lus_testkit::program!("a_record_bound_to_a_new_name_gives_its_token_under_it"),
    );
    assert!(out.dump.contains("take(moved.token)"), "{}", out.dump);
}

/// A result of class `tracked` names no field, so the body has no value and
/// the result is found where it ends (`lang.md` 2.5): the token `make` left
/// is the one given back.
#[test]
fn a_result_is_found_at_the_exit_of_a_body_with_no_value() {
    accepted(
        "a_result_is_found_at_the_exit_of_a_body_with_no_value",
        &lus_testkit::program!("a_result_is_found_at_the_exit_of_a_body_with_no_value"),
    );
}

/// The fields a tuple value leaves out are found at that exit too: the body
/// writes `got`, and `token` is the one `keep` gave back.
#[test]
fn a_tuple_value_finds_the_token_it_leaves_out() {
    accepted(
        "a_tuple_value_finds_the_token_it_leaves_out",
        &lus_testkit::program!("a_tuple_value_finds_the_token_it_leaves_out"),
    );
}

/// A pattern that leaves a `tracked` field out puts it in scope with no
/// name (`lang.md` 2.6), and a tracked function with a body is called as any
/// other: `pass` finds the token and gives it back.
#[test]
fn a_token_a_pattern_leaves_out_is_found() {
    accepted(
        "a_token_a_pattern_leaves_out_is_found",
        &lus_testkit::program!("a_token_a_pattern_leaves_out_is_found"),
    );
}

/// A request that no candidate answers is built where its type leaves one
/// constructor (`lang.md` 4.6): `take_pair` asks a `Pair`, and the checker
/// applies `.Pair` to the two tokens in scope.
#[test]
fn a_tracked_value_is_built_from_its_fields_at_a_call() {
    let out = accepted(
        "a_tracked_value_is_built_from_its_fields_at_a_call",
        &lus_testkit::program!("a_tracked_value_is_built_from_its_fields_at_a_call"),
    );
    assert!(
        out.dump.contains("take_pair(Pair(token, other))"),
        "{}",
        out.dump
    );
}

/// The same value is opened: its `tracked` fields are candidates, and each
/// request takes its one out of the pair.
#[test]
fn a_tracked_value_is_opened_at_a_call() {
    let out = accepted(
        "a_tracked_value_is_opened_at_a_call",
        &lus_testkit::program!("a_tracked_value_is_opened_at_a_call"),
    );
    assert!(
        out.dump.contains("both(pair.token, pair.other)"),
        "{}",
        out.dump
    );
}

/// A type with two constructors is built where its index leaves one:
/// `Holds(.True)` is `.Full`, whose token is found.
#[test]
fn a_variant_is_built_where_its_index_leaves_one_constructor() {
    let out = accepted(
        "a_variant_is_built_where_its_index_leaves_one_constructor",
        &lus_testkit::program!("a_variant_is_built_where_its_index_leaves_one_constructor"),
    );
    assert!(
        out.dump.contains("take_holds(True, Full(token))"),
        "{}",
        out.dump
    );
}

/// A token whose index leaves one constructor is opened where a request
/// asks one of its fields (`lang.md` 4.6): `Holds(.True)` is a `.Full`, and
/// the checker takes it apart in front of the call, as a pattern binding
/// would.
#[test]
fn a_variant_is_opened_where_its_index_leaves_one_constructor() {
    let out = accepted(
        "a_variant_is_opened_where_its_index_leaves_one_constructor",
        &lus_testkit::program!("a_variant_is_opened_where_its_index_leaves_one_constructor"),
    );
    assert!(out.dump.contains("match holds"), "{}", out.dump);
}

/// A constructor written for a found binder builds the token, and its own
/// `tracked` fields are requests (`lang.md` 4.6).
#[test]
fn a_constructor_written_for_a_token_finds_its_fields() {
    accepted(
        "a_constructor_written_for_a_token_finds_its_fields",
        &lus_testkit::program!("a_constructor_written_for_a_token_finds_its_fields"),
    );
}

/// `name = e` tells the search which token is meant (`lang.md` 2.3): the
/// first call names `first`, and the second finds the one that is left.
#[test]
fn a_token_written_by_name_is_chosen_among_two() {
    let out = accepted(
        "a_token_written_by_name_is_chosen_among_two",
        &lus_testkit::program!("a_token_written_by_name_is_chosen_among_two"),
    );
    assert!(out.dump.contains("take(second)"), "{}", out.dump);
}

/// A token is found by the arguments its request fixes (`lang.md` 4.6): two
/// stakes are in scope, and each `claim` takes the one of its name.
#[test]
fn a_token_is_found_by_the_argument_its_request_fixes() {
    accepted(
        "a_token_is_found_by_the_argument_its_request_fixes",
        &lus_testkit::program!("a_token_is_found_by_the_argument_its_request_fixes"),
    );
}

/// An argument that the request leaves open is found from the one candidate
/// (`lang.md` 4.6): `claim` writes no `n`, and the stake in scope gives it.
#[test]
fn an_open_argument_is_found_from_the_token() {
    accepted(
        "an_open_argument_is_found_from_the_token",
        &lus_testkit::program!("an_open_argument_is_found_from_the_token"),
    );
}

/// An argument that the request leaves open under a constructor is found
/// by unification with the one candidate that nothing rules out, where the
/// statement ends (`lang.md` 2.3 and 4.6).
#[test]
fn an_argument_open_under_a_constructor_is_found_by_unification() {
    let out = accepted(
        "an_argument_open_under_a_constructor_is_found_by_unification",
        &lus_testkit::program!("an_argument_open_under_a_constructor_is_found_by_unification"),
    );
    assert!(out.dump.contains("claim_next(0, held)"), "{}", out.dump);
}

/// A request fixes the constructor that stands over what it leaves open
/// (`lang.md` 4.6): a candidate of another constructor does not answer, so
/// the seat above zero is the one that `sit_next` takes.
#[test]
fn a_candidate_of_another_constructor_does_not_answer() {
    let out = accepted(
        "a_candidate_of_another_constructor_does_not_answer",
        &lus_testkit::program!("a_candidate_of_another_constructor_does_not_answer"),
    );
    assert!(out.dump.contains("sit_next(0, some)"), "{}", out.dump);
    assert_eq!(out.kernel, Vec::<String>::new());
}

/// A request fixes the type former that stands over what it leaves open
/// (`lang.md` 4.6): `unpair` asks a deal of a tuple of two, and of the three
/// deals in scope only one is of a tuple type.
#[test]
fn a_candidate_of_another_type_former_does_not_answer() {
    let out = accepted(
        "a_candidate_of_another_type_former_does_not_answer",
        &lus_testkit::program!("a_candidate_of_another_type_former_does_not_answer"),
    );
    assert!(
        out.dump.contains("unpair(Token, Other, pair)"),
        "{}",
        out.dump
    );
    assert_eq!(out.kernel, Vec::<String>::new());
}

/// A token that is found fixes what the next request of the same call asks
/// (`lang.md` 4.6): `settle` writes nothing, the deal in scope gives `Give`,
/// and the `Token` is found after it.
#[test]
fn a_token_found_fixes_what_the_next_request_asks() {
    let out = accepted(
        "a_token_found_fixes_what_the_next_request_asks",
        &lus_testkit::program!("a_token_found_fixes_what_the_next_request_asks"),
    );
    assert!(
        out.dump.contains("settle(Token, deal, token)"),
        "{}",
        out.dump
    );
}

/// A request for a tuple type of tokens is answered field by field
/// (`lang.md` 4.6): the checker makes the tuple from the two tokens in
/// scope.
#[test]
fn a_tuple_of_tokens_is_built_field_by_field() {
    accepted(
        "a_tuple_of_tokens_is_built_field_by_field",
        &lus_testkit::program!("a_tuple_of_tokens_is_built_field_by_field"),
    );
}

/// Eight builds nested in one request are made (`lang.md` 4.6). Each
/// constructor is exported: one that is not is never built.
#[test]
fn eight_builds_nest_in_one_request() {
    accepted(
        "eight_builds_nest_in_one_request",
        &lus_testkit::program!("eight_builds_nest_in_one_request"),
    );
}

/// A whole body in which no call writes a token (`lang.md` 4.2 and 4.6):
/// each effect takes the token the one before it gave back, and the result
/// is found at the end of the body and at the end of the branch that leaves
/// early. Each branch starts with the tokens the `match` found in scope.
#[test]
fn a_body_passes_its_tokens_from_call_to_call() {
    accepted(
        "a_body_passes_its_tokens_from_call_to_call",
        &lus_testkit::program!("a_body_passes_its_tokens_from_call_to_call"),
    );
}

/// A lambda for a tracked function type binds none of its tokens: they are
/// in scope in its body with no name, and its result is found where the body
/// ends (`lang.md` 2.3 and 2.5). It captures no token of the scope around
/// it.
#[test]
fn a_tracked_lambda_finds_the_tokens_it_is_given() {
    accepted(
        "a_tracked_lambda_finds_the_tokens_it_is_given",
        &lus_testkit::program!("a_tracked_lambda_finds_the_tokens_it_is_given"),
    );
}

/// A fact that a statement leaves is a hypothesis when it is a goal form
/// (`lang.md` 2.7): the `same` that `known` gives beside the token decides
/// the `fact` of the result.
#[test]
fn a_fact_a_statement_gives_is_a_hypothesis() {
    accepted(
        "a_fact_a_statement_gives_is_a_hypothesis",
        &lus_testkit::program!("a_fact_a_statement_gives_is_a_hypothesis"),
    );
}

/// A fact that the search reads is found among the facts in scope, named or
/// left by a statement, and finding one uses nothing (`lang.md` 4.6): both
/// calls of `peek` find the one `Frozen`.
#[test]
fn a_fact_that_the_search_reads_is_found() {
    accepted(
        "a_fact_that_the_search_reads_is_found",
        &lus_testkit::program!("a_fact_that_the_search_reads_is_found"),
    );
}

// ---- what is refused ------------------------------------------------------------

/// No token of the type is in scope: LUS4018.
#[test]
fn a_request_with_no_candidate_is_refused() {
    let out = refused(
        "a_request_with_no_candidate_is_refused",
        "LUS4018",
        &lus_testkit::program!("a_request_with_no_candidate_is_refused"),
    );
    assert!(
        out.text.contains("no `Token` is in scope for `token`"),
        "{}",
        out.text
    );
}

/// A token that a call took is gone: a second request for it is LUS4018,
/// and the error says where the token went.
#[test]
fn a_token_asked_after_a_call_took_it_is_refused() {
    let out = refused(
        "a_token_asked_after_a_call_took_it_is_refused",
        "LUS4018",
        &lus_testkit::program!("a_token_asked_after_a_call_took_it_is_refused"),
    );
    assert!(
        out.text.contains("`token` went to `take` at line 4"),
        "{}",
        out.text
    );
}

/// So is one written by name before: the error says it was that call.
#[test]
fn a_token_asked_after_it_was_written_by_name_is_refused() {
    let out = refused(
        "a_token_asked_after_it_was_written_by_name_is_refused",
        "LUS4018",
        &lus_testkit::program!("a_token_asked_after_it_was_written_by_name_is_refused"),
    );
    assert!(
        out.text.contains("`token` went to `spend` at line 4"),
        "{}",
        out.text
    );
}

/// A value is built only when each of its fields is found: with no `Other`
/// in scope the `Pair` is not made, and the error names the field and the
/// value it belongs to.
#[test]
fn a_build_with_a_field_that_nothing_answers_is_refused() {
    let out = refused(
        "a_build_with_a_field_that_nothing_answers_is_refused",
        "LUS4018",
        &lus_testkit::program!("a_build_with_a_field_that_nothing_answers_is_refused"),
    );
    assert!(
        out.text
            .contains("for `other` of the `Pair` built for `pair`"),
        "{}",
        out.text
    );
}

/// A candidate that unification refuses does not answer: `claim_next` asks
/// a stake above zero, and the one in scope is at zero.
#[test]
fn a_candidate_that_does_not_unify_is_no_answer() {
    refused(
        "a_candidate_that_does_not_unify_is_no_answer",
        "LUS4018",
        &lus_testkit::program!("a_candidate_that_does_not_unify_is_no_answer"),
    );
}

/// Two candidates of the type former that the request fixes both answer
/// what it leaves open under it: the call names the one it means.
#[test]
fn two_candidates_of_the_former_asked_are_refused() {
    refused(
        "two_candidates_of_the_former_asked_are_refused",
        "LUS2002",
        &lus_testkit::program!("two_candidates_of_the_former_asked_are_refused"),
    );
}

/// A lambda captures no token (`lang.md` 2.5): one of the scope around it
/// is no candidate in its body.
#[test]
fn a_lambda_finds_no_token_of_the_scope_around_it() {
    refused(
        "a_lambda_finds_no_token_of_the_scope_around_it",
        "LUS4018",
        &lus_testkit::program!("a_lambda_finds_no_token_of_the_scope_around_it"),
    );
}

/// A request whose type is still an unknown where its statement ends is
/// "cannot infer" (`lang.md` 4.6): nothing says which token `hold` takes.
#[test]
fn a_request_of_no_known_type_is_refused() {
    refused(
        "a_request_of_no_known_type_is_refused",
        "LUS2002",
        &lus_testkit::program!("a_request_of_no_known_type_is_refused"),
    );
}

/// A token whose index leaves two constructors is not opened: the request
/// for what it may hold is LUS4018.
#[test]
fn a_variant_whose_index_leaves_two_constructors_is_not_opened() {
    refused(
        "a_variant_whose_index_leaves_two_constructors_is_not_opened",
        "LUS4018",
        &lus_testkit::program!("a_variant_whose_index_leaves_two_constructors_is_not_opened"),
    );
}

/// Two tokens answer one request: LUS4020, with both. The search never
/// guesses.
#[test]
fn a_request_with_two_candidates_is_refused() {
    let out = refused(
        "a_request_with_two_candidates_is_refused",
        "LUS4020",
        &lus_testkit::program!("a_request_with_two_candidates_is_refused"),
    );
    assert!(out.text.contains("`first`, `second`"), "{}", out.text);
}

/// A token left at the `}` with nowhere to go is the usage error
/// (`lang.md` 2.7): the token has no name, and the error says which call
/// gave it.
#[test]
fn a_token_left_at_the_end_of_a_block_is_refused() {
    let out = refused(
        "a_token_left_at_the_end_of_a_block_is_refused",
        "LUS4001",
        &lus_testkit::program!("a_token_left_at_the_end_of_a_block_is_refused"),
    );
    assert!(out.text.contains("has no name"), "{}", out.text);
}

/// So is one that a pattern leaves out: the error names the field and the
/// call it came from.
#[test]
fn a_token_a_pattern_leaves_out_and_nothing_takes_is_refused() {
    let out = refused(
        "a_token_a_pattern_leaves_out_and_nothing_takes_is_refused",
        "LUS4001",
        &lus_testkit::program!("a_token_a_pattern_leaves_out_and_nothing_takes_is_refused"),
    );
    assert!(
        out.text
            .contains("`keep(x).token` is a token that has no name"),
        "{}",
        out.text
    );
}

/// A token is used once: one that a call found and that the body then gives
/// back is used twice, and the error names both uses.
#[test]
fn a_token_found_and_then_written_is_used_twice() {
    refused(
        "a_token_found_and_then_written_is_used_twice",
        "LUS4001",
        &lus_testkit::program!("a_token_found_and_then_written_is_used_twice"),
    );
}

/// A type whose index leaves two constructors is neither opened nor built
/// (`lang.md` 4.6): with no `Holds(full)` in scope the request is LUS4018.
#[test]
fn a_variant_whose_index_leaves_two_constructors_is_not_built() {
    refused(
        "a_variant_whose_index_leaves_two_constructors_is_not_built",
        "LUS4018",
        &lus_testkit::program!("a_variant_whose_index_leaves_two_constructors_is_not_built"),
    );
}

/// The token of a `Sealed` comes out only where its constructor is visible:
/// outside `tokens.lus` the request is LUS4022.
#[test]
fn a_value_opened_outside_its_module_is_refused() {
    let out = refused(
        "a_value_opened_outside_its_module_is_refused",
        "LUS4022",
        &lus_testkit::program!("a_value_opened_outside_its_module_is_refused"),
    );
    assert!(
        out.text.contains("which only `tokens.lus` opens"),
        "{}",
        out.text
    );
}

/// Nor is one built there: a value used once whose constructor is not
/// exported is never built, and the request is LUS4018 (`lang.md` 4.6).
#[test]
fn a_value_built_outside_its_module_is_refused() {
    refused(
        "a_value_built_outside_its_module_is_refused",
        "LUS4018",
        &lus_testkit::program!("a_value_built_outside_its_module_is_refused"),
    );
}

/// Nine builds nested in one request are made: a build is charged to the
/// work of the definition, and no count of builds binds it (`lang.md` 4.6).
#[test]
fn nine_builds_nested_in_one_request_are_made() {
    accepted(
        "nine_builds_nested_in_one_request_are_made",
        &lus_testkit::program!("nine_builds_nested_in_one_request_are_made"),
    );
}
