//! Tokens where paths of control meet (`lang.md` 2.6, 2.14 and 4.6), from
//! source: what the branches of a `match` leave, what a binding with exits
//! leaves, and what a loop leaves of the tokens it captures.
//!
//! Every test runs over one small library, the module `std.tokens`: a
//! declared token type and one with an argument, functions that make one,
//! take one and give one back, a function that never returns, and a
//! `tracked type` with two constructors.
//!
//! A program that passes leaves the dump of its core beside this file, and a
//! program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

use crate::elab_lib;
use std::path::PathBuf;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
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
    Out {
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

/// Each branch takes the token and gives one back (`lang.md` 2.6): the
/// branches leave it in their tuple, and the call after the `match` finds
/// it there.
#[test]
fn two_branches_that_use_a_token_give_it_back() {
    let out = accepted(
        "two_branches_that_use_a_token_give_it_back",
        &lus_testkit::program!("two_branches_that_use_a_token_give_it_back"),
    );
    assert!(
        out.dump.contains("return (_'1: Unit, token'1: Token)"),
        "{}",
        out.dump
    );
}

/// A branch that does not touch a token the other one uses leaves it as it
/// found it: it gives the token of the scope around the `match`.
#[test]
fn a_branch_that_leaves_a_token_alone_gives_it_as_it_was() {
    accepted(
        "a_branch_that_leaves_a_token_alone_gives_it_as_it_was",
        &lus_testkit::program!("a_branch_that_leaves_a_token_alone_gives_it_as_it_was"),
    );
}

/// A token that a branch makes leaves it in the value of the branch
/// (`lang.md` 2.6): the tuple value finds the field it leaves out, and the
/// token is found after the `match` as a field of `held`.
#[test]
fn a_branch_gives_the_token_it_makes_in_its_value() {
    let out = accepted(
        "a_branch_gives_the_token_it_makes_in_its_value",
        &lus_testkit::program!("a_branch_gives_the_token_it_makes_in_its_value"),
    );
    assert!(out.dump.contains("take(held.token)"), "{}", out.dump);
}

/// A token that the branches make and leave with no name is a token of
/// the scope after the `match`: every branch leaves one.
#[test]
fn a_token_every_branch_makes_is_in_scope_after_the_match() {
    accepted(
        "a_token_every_branch_makes_is_in_scope_after_the_match",
        &lus_testkit::program!("a_token_every_branch_makes_is_in_scope_after_the_match"),
    );
}

/// A `match` with no branch never lets control past it, so the branch that
/// ends in one leaves nothing and agrees with the one that falls through
/// (`lang.md` 2.6).
#[test]
fn a_branch_that_never_returns_agrees_with_one_that_falls_through() {
    accepted(
        "a_branch_that_never_returns_agrees_with_one_that_falls_through",
        &lus_testkit::program!("a_branch_that_never_returns_agrees_with_one_that_falls_through"),
    );
}

/// A branch that ends in `self` is a turn of the loop, and the one beside
/// it leaves the loop (`lang.md` 2.14): each gives what its own end asks.
#[test]
fn a_branch_that_ends_in_self_stands_beside_one_that_leaves() {
    accepted(
        "a_branch_that_ends_in_self_stands_beside_one_that_leaves",
        &lus_testkit::program!("a_branch_that_ends_in_self_stands_beside_one_that_leaves"),
    );
}

/// The branch after `else` of a binding with exits is a branch like any
/// other (`lang.md` 2.7): it uses the token up, and so does the rest of the
/// block.
#[test]
fn an_exit_of_a_binding_uses_a_token_up() {
    accepted(
        "an_exit_of_a_binding_uses_a_token_up",
        &lus_testkit::program!("an_exit_of_a_binding_uses_a_token_up"),
    );
}

/// A binding with exits inside a branch ends that branch twice: each end
/// leaves the token the branches leave.
#[test]
fn a_branch_with_an_exit_of_its_own_leaves_the_token_at_each_end() {
    accepted(
        "a_branch_with_an_exit_of_its_own_leaves_the_token_at_each_end",
        &lus_testkit::program!("a_branch_with_an_exit_of_its_own_leaves_the_token_at_each_end"),
    );
}

/// A loop captures a token its body uses (`lang.md` 2.14): `say` takes it
/// and gives it back at every turn, so it is at the `self` what it was at
/// the entry. The exit gives it back beside the value of the loop, and the
/// call after the loop finds it.
#[test]
fn a_loop_reads_through_a_captured_token_at_every_turn() {
    let out = accepted(
        "a_loop_reads_through_a_captured_token_at_every_turn",
        &lus_testkit::program!("a_loop_reads_through_a_captured_token_at_every_turn"),
    );
    // The token is a state of the loop, given at the entry.
    assert!(
        out.dump.contains("loop _(n'2: Count, token'2: Token)"),
        "{}",
        out.dump
    );
}

/// A token that changes is a state with no start value (`lang.md` 2.14):
/// it is found at the entry and at every `self`, where its type is the one
/// the body left, and it leaves the loop in the loop's value.
#[test]
fn a_loop_carries_a_token_that_changes_as_a_state() {
    accepted(
        "a_loop_carries_a_token_that_changes_as_a_state",
        &lus_testkit::program!("a_loop_carries_a_token_that_changes_as_a_state"),
    );
}

/// At an exit the value of the loop is made first, and finds its `tracked`
/// field among the tokens in scope, the captured one included
/// (`lang.md` 2.14): the loop gives that value and nothing beside it.
#[test]
fn the_value_of_a_loop_takes_a_captured_token_at_its_exits() {
    accepted(
        "the_value_of_a_loop_takes_a_captured_token_at_its_exits",
        &lus_testkit::program!("the_value_of_a_loop_takes_a_captured_token_at_its_exits"),
    );
}

/// A loop with no exit fits any tokens (`lang.md` 2.14): control never
/// gets past it, so the token it captures comes back from nowhere.
#[test]
fn a_loop_with_no_exit_fits_any_tokens() {
    accepted(
        "a_loop_with_no_exit_fits_any_tokens",
        &lus_testkit::program!("a_loop_with_no_exit_fits_any_tokens"),
    );
}

/// A `match` in the body of a loop leaves the captured token as its
/// branches leave any token: the `self` after it finds the one the `match`
/// left.
#[test]
fn a_match_in_a_loop_leaves_the_captured_token() {
    accepted(
        "a_match_in_a_loop_leaves_the_captured_token",
        &lus_testkit::program!("a_match_in_a_loop_leaves_the_captured_token"),
    );
}

/// A token that only a branch that never returns uses is still there after
/// the `match`: the branch that falls through leaves it as it found it.
#[test]
fn a_token_only_a_branch_that_never_returns_uses_is_left() {
    let out = accepted(
        "a_token_only_a_branch_that_never_returns_uses_is_left",
        &lus_testkit::program!("a_token_only_a_branch_that_never_returns_uses_is_left"),
    );
    assert!(out.dump.contains("say(_.token, x)"), "{}", out.dump);
}

/// The one branch of a `match` takes the scrutinee apart and ends in a
/// `match` with no branch on a call that takes the field and a parameter.
/// No path falls through, so the `match` never returns and nothing leaves
/// it: the token of the field is used once, in its branch, and the result
/// is owed to no one (`lang.md` 2.6).
#[test]
fn a_match_whose_every_branch_never_returns_leaves_no_token() {
    accepted(
        "a_match_whose_every_branch_never_returns_leaves_no_token",
        &lus_testkit::program!("a_match_whose_every_branch_never_returns_leaves_no_token"),
    );
}

/// A branch that ends in a `match` whose one branch takes a value apart and
/// ends in a `match` with no branch on a call that takes its field, beside a
/// branch that falls through: that one leaves
/// the token as it found it, at its own path, though another of its type is
/// in scope (`lang.md` 2.6). After the `match` the program names one, and
/// the call that asks a token finds the other.
#[test]
fn a_branch_that_never_returns_after_a_take_apart_agrees_with_one_that_falls_through() {
    let out = accepted(
        "a_branch_that_never_returns_after_a_take_apart_agrees_with_one_that_falls_through",
        &lus_testkit::program!(
            "a_branch_that_never_returns_after_a_take_apart_agrees_with_one_that_falls_through"
        ),
    );
    assert!(out.dump.contains("take(token)"), "{}", out.dump);
}

/// The branches give a value and leave a token: the tuple holds both, and
/// the binding names the value.
#[test]
fn branches_give_a_value_and_leave_a_token() {
    let out = accepted(
        "branches_give_a_value_and_leave_a_token",
        &lus_testkit::program!("branches_give_a_value_and_leave_a_token"),
    );
    assert!(
        out.dump.contains("return (_'1: u64, token'1: Token)"),
        "{}",
        out.dump
    );
}

/// A `match` that is the last expression of a body whose result is found:
/// each branch ends the body, and finds the result where it ends
/// (`lang.md` 2.5). Nothing is left to leave.
#[test]
fn the_branches_of_a_last_match_each_find_the_result() {
    accepted(
        "the_branches_of_a_last_match_each_find_the_result",
        &lus_testkit::program!("the_branches_of_a_last_match_each_find_the_result"),
    );
}

/// A binding with exits in the body of a loop: the exit leaves the loop
/// and gives the captured token back, and the rest of the body goes on to
/// the `self`.
#[test]
fn an_exit_of_a_binding_leaves_a_loop_with_its_captured_token() {
    accepted(
        "an_exit_of_a_binding_leaves_a_loop_with_its_captured_token",
        &lus_testkit::program!("an_exit_of_a_binding_leaves_a_loop_with_its_captured_token"),
    );
}

/// A loop bound to a name gives its value and the token it captured: the
/// token is found after it as a field of what the loop gave
/// (`lang.md` 4.6).
#[test]
fn a_loop_bound_to_a_name_gives_its_captured_token_back() {
    let out = accepted(
        "a_loop_bound_to_a_name_gives_its_captured_token_back",
        &lus_testkit::program!("a_loop_bound_to_a_name_gives_its_captured_token_back"),
    );
    assert!(
        out.dump.contains("-> (_: u64, token'3: Token)"),
        "{}",
        out.dump
    );
}

/// A loop that captures a token and has a token in its value gives the two
/// in a hidden tuple, and its binding takes the value out of it
/// (`lang.md` 2.7 and 2.14). A token of the value is then found as a field
/// of the binding, and only there (`lang.md` 4.6): `.Kept` finds
/// `done.stake`, and `say` the captured token.
#[test]
fn a_token_in_the_value_of_a_loop_that_captures_is_found_under_its_binding() {
    let out = accepted(
        "a_token_in_the_value_of_a_loop_that_captures_is_found_under_its_binding",
        &lus_testkit::program!(
            "a_token_in_the_value_of_a_loop_that_captures_is_found_under_its_binding"
        ),
    );
    assert!(out.dump.contains("Kept(done.stake)"), "{}", out.dump);
}

/// A loop in the body of a loop captures the token the outer one captured:
/// the inner loop gives it back, and the outer `self` finds it.
#[test]
fn a_loop_in_a_loop_passes_the_captured_token_on() {
    accepted(
        "a_loop_in_a_loop_passes_the_captured_token_on",
        &lus_testkit::program!("a_loop_in_a_loop_passes_the_captured_token_on"),
    );
}

/// A token that is a field of a local record is captured as that field.
#[test]
fn a_loop_captures_a_token_that_is_a_field_of_a_record() {
    let out = accepted(
        "a_loop_captures_a_token_that_is_a_field_of_a_record",
        &lus_testkit::program!("a_loop_captures_a_token_that_is_a_field_of_a_record"),
    );
    assert!(out.dump.contains("= kept.token;"), "{}", out.dump);
}

/// The branches rebind a local and leave a token: both leave in the tuple
/// of the `match` (`lang.md` 2.6 and 2.7).
#[test]
fn branches_rebind_a_local_and_leave_a_token() {
    accepted(
        "branches_rebind_a_local_and_leave_a_token",
        &lus_testkit::program!("branches_rebind_a_local_and_leave_a_token"),
    );
}

/// One branch fills the slot and the other leaves it as it was: the
/// content after the `match` is the `match` of the scrutinee over what each
/// branch left (`lang.md` 2.6), which the type of the token says.
#[test]
fn branches_that_leave_two_contents_leave_the_token() {
    let out = accepted(
        "branches_that_leave_two_contents_leave_the_token",
        &lus_testkit::program!("branches_that_leave_two_contents_leave_the_token"),
    );
    assert!(
        out.dump
            .contains("slot'1: Slot(0, match flag as _'1 return Content(Natural) {"),
        "{}",
        out.dump
    );
}

/// A scrutinee that is a call is no name a later `match` could take apart
/// again: the content each branch left is a field of the tuple of the
/// `match`, which the type of the token names.
#[test]
fn branches_on_a_call_leave_two_contents_in_the_tuple() {
    let out = accepted(
        "branches_on_a_call_leave_two_contents_in_the_tuple",
        &lus_testkit::program!("branches_on_a_call_leave_two_contents_in_the_tuple"),
    );
    assert!(
        out.dump
            .contains("content: ghost Content(Natural), slot'1: Slot(0, content)"),
        "{}",
        out.dump
    );
}

/// A later `match` on the same scrutinee reads the content back
/// (`lang.md` 2.6): in each branch the slot holds what that branch of the
/// first `match` left.
#[test]
fn a_later_match_reads_back_the_content_each_branch_left() {
    accepted(
        "a_later_match_reads_back_the_content_each_branch_left",
        &lus_testkit::program!("a_later_match_reads_back_the_content_each_branch_left"),
    );
}

/// A loop that is the last expression of a branch ends the branch where it
/// leaves: the token the branches leave is asked at the exit of the loop,
/// of the tokens the loop holds, and the loop gives nothing back itself.
#[test]
fn a_loop_that_ends_a_branch_leaves_the_token_of_the_branch() {
    let out = accepted(
        "a_loop_that_ends_a_branch_leaves_the_token_of_the_branch",
        &lus_testkit::program!("a_loop_that_ends_a_branch_leaves_the_token_of_the_branch"),
    );
    assert!(out.dump.contains("=> (x, token'2)"), "{}", out.dump);
}

/// A catch-all refines nothing (`lang.md` 2.6), so a later `match` could
/// not read the content back under it: the content each branch left is a
/// field of the tuple of the `match`.
#[test]
fn branches_with_a_catch_all_leave_two_contents_in_the_tuple() {
    let out = accepted(
        "branches_with_a_catch_all_leave_two_contents_in_the_tuple",
        &lus_testkit::program!("branches_with_a_catch_all_leave_two_contents_in_the_tuple"),
    );
    assert!(
        out.dump
            .contains("content: ghost Content(Natural), slot'1: Slot(0, content)"),
        "{}",
        out.dump
    );
}

/// A name that stands for another value is not refined by a branch on it,
/// so the content is a field of the tuple there too.
#[test]
fn branches_on_a_name_bound_to_a_value_leave_two_contents_in_the_tuple() {
    accepted(
        "branches_on_a_name_bound_to_a_value_leave_two_contents_in_the_tuple",
        &lus_testkit::program!(
            "branches_on_a_name_bound_to_a_value_leave_two_contents_in_the_tuple"
        ),
    );
}

/// A loop that ends a loop that ends a branch: the exit of the inner loop
/// is the end of the branch, and leaves the token of the branch.
#[test]
fn a_loop_in_a_loop_that_ends_a_branch_leaves_the_token_of_the_branch() {
    accepted(
        "a_loop_in_a_loop_that_ends_a_branch_leaves_the_token_of_the_branch",
        &lus_testkit::program!(
            "a_loop_in_a_loop_that_ends_a_branch_leaves_the_token_of_the_branch"
        ),
    );
}

/// An inner loop that continues the outer one by its label and also leaves
/// both: its exit is an exit of the outer loop, which gives the captured
/// token back (`lang.md` 2.14).
#[test]
fn a_loop_that_jumps_out_and_leaves_passes_the_captured_token_on() {
    accepted(
        "a_loop_that_jumps_out_and_leaves_passes_the_captured_token_on",
        &lus_testkit::program!("a_loop_that_jumps_out_and_leaves_passes_the_captured_token_on"),
    );
}

// ---- what is refused ------------------------------------------------------------

/// A `match` whose every branch never returns still counts what each branch
/// uses before it ends: a token used twice there is refused (LUS4001),
/// though nothing leaves the `match` (`lang.md` 2.6).
#[test]
fn a_token_used_twice_in_a_branch_that_never_returns_is_refused() {
    refused(
        "a_token_used_twice_in_a_branch_that_never_returns_is_refused",
        "LUS4001",
        &lus_testkit::program!("a_token_used_twice_in_a_branch_that_never_returns_is_refused"),
    );
}

/// The first branch uses the token up and the second leaves it: the second
/// leaves a token the first does not (LUS4023).
#[test]
fn a_branch_that_leaves_a_token_the_first_used_up_is_refused() {
    let out = refused(
        "a_branch_that_leaves_a_token_the_first_used_up_is_refused",
        "LUS4023",
        &lus_testkit::program!("a_branch_that_leaves_a_token_the_first_used_up_is_refused"),
    );
    assert!(
        out.text.contains("this branch leaves `token`, a `Token`, which the branch that ends at line 5 does not leave: `token` went to `take` at line 5"),
        "{}",
        out.text
    );
}

/// The first branch leaves the token and the second uses it up: the second
/// does not leave what the first leaves (LUS4023), and the error says where
/// the token went.
#[test]
fn a_branch_that_uses_up_a_token_the_first_leaves_is_refused() {
    let out = refused(
        "a_branch_that_uses_up_a_token_the_first_leaves_is_refused",
        "LUS4023",
        &lus_testkit::program!("a_branch_that_uses_up_a_token_the_first_leaves_is_refused"),
    );
    assert!(
        out.text.contains("this branch does not leave `token`, a `Token`, which the branch that ends at line 5 leaves: `token` went to `take` at line 6"),
        "{}",
        out.text
    );
}

/// A branch that makes a token and leaves it, beside one that makes none
/// (LUS4023): the first branch that falls through gives the tokens the
/// others have to leave.
#[test]
fn a_branch_that_leaves_a_token_the_other_does_not_is_refused() {
    let out = refused(
        "a_branch_that_leaves_a_token_the_other_does_not_is_refused",
        "LUS4023",
        &lus_testkit::program!("a_branch_that_leaves_a_token_the_other_does_not_is_refused"),
    );
    assert!(
        out.text.contains(
            "this branch does not leave `make().token`, a `Token`, which the branch that ends at line 5 leaves"
        ),
        "{}",
        out.text
    );
}

/// A token whose type names a variable of its branch is no token of the
/// scope after the `match` (LUS4023): it leaves in the value of the branch.
#[test]
fn a_token_whose_type_names_its_branch_is_refused() {
    let out = refused(
        "a_token_whose_type_names_its_branch_is_refused",
        "LUS4023",
        &lus_testkit::program!("a_token_whose_type_names_its_branch_is_refused"),
    );
    assert!(
        out.text.contains("give it in the value of the branch"),
        "{}",
        out.text
    );
}

/// A captured token that the body leaves with another type is no token the
/// loop found (LUS4023): it is a state.
#[test]
fn a_loop_that_changes_a_captured_token_is_refused() {
    let out = refused(
        "a_loop_that_changes_a_captured_token_is_refused",
        "LUS4023",
        &lus_testkit::program!("a_loop_that_changes_a_captured_token_is_refused"),
    );
    assert!(out.text.contains("carry it as a state"), "{}", out.text);
}

/// A loop in tail position of a branch ends the branch where it leaves, and
/// still leaves a captured token as it found it at each exit (LUS4023): the
/// other branch using the token up is no excuse (`lang.md` 2.14).
#[test]
fn a_loop_in_tail_position_of_a_branch_that_uses_a_captured_token_is_refused() {
    let out = refused(
        "a_loop_in_tail_position_of_a_branch_that_uses_a_captured_token_is_refused",
        "LUS4023",
        &lus_testkit::program!(
            "a_loop_in_tail_position_of_a_branch_that_uses_a_captured_token_is_refused"
        ),
    );
    assert!(out.text.contains("carry it as a state"), "{}", out.text);
}

/// A call at an exit of a loop is the value of the loop. It may take a
/// captured token only as a `tracked` field of that value (`lang.md` 2.14):
/// `spend` gives a `u64` and uses the token up, as the body would.
#[test]
fn a_call_at_an_exit_that_uses_a_captured_token_up_is_refused() {
    let out = refused(
        "a_call_at_an_exit_that_uses_a_captured_token_up_is_refused",
        "LUS4023",
        &lus_testkit::program!("a_call_at_an_exit_that_uses_a_captured_token_up_is_refused"),
    );
    assert!(out.text.contains("carry it as a state"), "{}", out.text);
}

/// The same loop with the token as a state uses it at its exit.
#[test]
fn a_loop_in_tail_position_of_a_branch_uses_a_token_it_carries() {
    accepted(
        "a_loop_in_tail_position_of_a_branch_uses_a_token_it_carries",
        &lus_testkit::program!("a_loop_in_tail_position_of_a_branch_uses_a_token_it_carries"),
    );
}

/// One exit gives the captured token in the value of the loop and the
/// other leaves it in scope (LUS4023): every exit takes the same tokens.
#[test]
fn two_exits_that_take_different_tokens_are_refused() {
    let out = refused(
        "two_exits_that_take_different_tokens_are_refused",
        "LUS4023",
        &lus_testkit::program!("two_exits_that_take_different_tokens_are_refused"),
    );
    assert!(
        out.text.contains("every exit takes the same tokens"),
        "{}",
        out.text
    );
}

/// A content that names a variable of its branch is no content of the
/// scope after the `match` (LUS4023).
#[test]
fn a_content_that_names_its_branch_is_refused() {
    let out = refused(
        "a_content_that_names_its_branch_is_refused",
        "LUS4023",
        &lus_testkit::program!("a_content_that_names_its_branch_is_refused"),
    );
    assert!(
        out.text.contains("give it in the value of the branch"),
        "{}",
        out.text
    );
}
