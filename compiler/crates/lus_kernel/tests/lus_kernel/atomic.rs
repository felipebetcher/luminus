//! The kernel beside the checker on what stands while an atomic invariant
//! is open (`lang.md` 4.8), on programs written as source. Each program is
//! elaborated over a small library, the passes over the core say what they
//! refuse, and the kernel is asked about every definition whatever they
//! said. The two share no code, so they agree by accident only when both
//! are right.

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

/// What the two say of `main.lus` holding `text` over the library: the
/// codes of the errors of the elaborator and of the passes over the core,
/// and the definitions the kernel refuses, each by its name with the
/// reason.
fn judged(text: &str) -> (Vec<String>, Vec<(String, Why)>) {
    let map = MemoryFiles::with(&lus_testkit::programs::over(
        &lus_testkit::suite_dir!(),
        text,
    ));
    let roots = vec![("std".to_string(), "lib".to_string())];
    let inputs = vec!["main.lus".to_string()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&Memory { map }, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let mut diagnostics = session.diagnostics().to_vec();
        diagnostics.extend(run.diagnostics().iter().cloned());
        diagnostics.extend(lus_elab::passes::run(&mut run));
        let codes: Vec<String> = diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect();
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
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
        let refused = answer
            .err()
            .unwrap_or_default()
            .iter()
            .map(|refusal| {
                let name = cx
                    .signature()
                    .global(refusal.global)
                    .map_or_else(String::new, |decl| ctx.text_of(decl.name));
                (name, refusal.why)
            })
            .collect();
        (codes, refused)
    })
}

/// Both accept the program.
#[track_caller]
fn both_accept(text: &str) {
    assert_eq!(judged(text), (Vec::new(), Vec::new()), "{text}");
}

/// The checker gives LUS4024 once, and the kernel refuses `name` for the
/// rule of an atomic invariant, and nothing else.
#[track_caller]
fn both_refuse(name: &str, text: &str) {
    let expected = (
        vec!["LUS4024".to_string()],
        vec![(name.to_string(), Why::Atomic)],
    );
    assert_eq!(judged(text), expected, "{text}");
}

/// Both refuse `name` for a call that runs and takes or gives an
/// `Opened`, and each of `leave` and `finish`, which run with an `Opened`
/// in the result or among the binders: such a function is refused where it
/// is declared too (`lang.md` 4.8).
#[track_caller]
fn both_refuse_the_call(name: &str, text: &str) {
    let expected = (
        vec!["LUS4024".to_string(); 3],
        vec![
            ("leave".to_string(), Why::Atomic),
            ("finish".to_string(), Why::Atomic),
            (name.to_string(), Why::Atomic),
        ],
    );
    assert_eq!(judged(text), expected, "{text}");
}

// ---- what stands ---------------------------------------------------------------

#[test]
fn one_instruction_stands_with_tracked_calls_and_erased_statements_around_it() {
    both_accept(&lus_testkit::program!(
        "one_instruction_stands_with_tracked_calls_and_erased_statements_around_it"
    ));
}

/// `resolve` runs and compiles to nothing, so it is not a second
/// instruction.
#[test]
fn resolve_stands_beside_the_one_instruction() {
    both_accept(&lus_testkit::program!(
        "resolve_stands_beside_the_one_instruction"
    ));
}

/// The `Opened` is held to the call that takes it, and no longer, though
/// its name stays in scope.
#[test]
fn what_runs_before_the_open_and_after_the_close_is_not_under_the_invariant() {
    both_accept(&lus_testkit::program!(
        "what_runs_before_the_open_and_after_the_close_is_not_under_the_invariant"
    ));
}

/// Nothing has to find a `.Local` invariant closed, so its `Opened` is held
/// across any number of instructions.
#[test]
fn a_local_invariant_is_held_across_several_instructions() {
    both_accept(&lus_testkit::program!(
        "a_local_invariant_is_held_across_several_instructions"
    ));
}

/// An `.Atomic` invariant of a lower level is opened and closed while a
/// `.Local` one is open, each time around one instruction.
#[test]
fn an_atomic_invariant_is_opened_twice_inside_a_local_one() {
    both_accept(&lus_testkit::program!(
        "an_atomic_invariant_is_opened_twice_inside_a_local_one"
    ));
}

// ---- what is refused -----------------------------------------------------------

#[test]
fn a_second_instruction_is_refused() {
    both_refuse(
        "read",
        &lus_testkit::program!("a_second_instruction_is_refused"),
    );
}

#[test]
fn a_sequential_invariant_follows_the_same_rule() {
    both_refuse(
        "read",
        &lus_testkit::program!("a_sequential_invariant_follows_the_same_rule"),
    );
}

/// The checker gives LUS4029 once, and the kernel refuses `read` for the
/// rule of a sequential invariant, and nothing else.
#[track_caller]
fn both_refuse_the_instruction(text: &str) {
    let expected = (
        vec!["LUS4029".to_string()],
        vec![("read".to_string(), Why::Sequential)],
    );
    assert_eq!(judged(text), expected, "{text}");
}

#[test]
fn an_instruction_over_a_listed_cell_stands_under_a_sequential_invariant() {
    both_accept(&lus_testkit::program!(
        "an_instruction_over_a_listed_cell_stands_under_a_sequential_invariant"
    ));
    both_accept(&lus_testkit::program!(
        "an_instruction_over_a_listed_cell_stands_under_a_sequential_invariant_2"
    ));
}

#[test]
fn an_instruction_with_an_order_is_refused_under_a_sequential_invariant() {
    both_refuse_the_instruction(&lus_testkit::program!(
        "an_instruction_with_an_order_is_refused_under_a_sequential_invariant"
    ));
}

#[test]
fn an_instruction_over_a_cell_that_is_not_listed_is_refused() {
    both_refuse_the_instruction(&lus_testkit::program!(
        "an_instruction_over_a_cell_that_is_not_listed_is_refused"
    ));
    both_refuse_the_instruction(&lus_testkit::program!(
        "an_instruction_over_a_cell_that_is_not_listed_is_refused_2"
    ));
}

/// Where two `.Sequential` invariants are open, one inside the other, the
/// instruction is at an address that each of them lists (`lang.md` 4.8):
/// `cell`, which both list, stands, and `other`, which the inner one does
/// not list, is refused.
#[test]
fn under_two_sequential_invariants_the_cell_is_one_both_list() {
    both_accept(&lus_testkit::program!(
        "under_two_sequential_invariants_the_cell_is_one_both_list"
    ));
    both_refuse_the_instruction(&lus_testkit::program!(
        "under_two_sequential_invariants_the_cell_is_one_both_list_2"
    ));
}

/// Two `.Sequential` invariants open one inside the other share one count
/// of instructions (`lang.md` 4.8): the `sequential_load` under the outer one
/// alone is the one instruction of both, and the `sequential_store` under the two
/// is a second.
#[test]
fn two_sequential_invariants_one_inside_the_other_share_the_count() {
    both_refuse(
        "read",
        &lus_testkit::program!("two_sequential_invariants_one_inside_the_other_share_the_count"),
    );
}

#[test]
fn an_atomic_invariant_admits_an_instruction_over_a_sequential_cell() {
    both_accept(&lus_testkit::program!(
        "an_atomic_invariant_admits_an_instruction_over_a_sequential_cell"
    ));
}

#[test]
fn a_call_that_runs_is_refused() {
    both_refuse(
        "read",
        &lus_testkit::program!("a_call_that_runs_is_refused"),
    );
}

#[test]
fn a_match_on_a_value_in_the_program_is_refused() {
    both_refuse(
        "read",
        &lus_testkit::program!("a_match_on_a_value_in_the_program_is_refused"),
    );
}

#[test]
fn a_loop_is_refused() {
    both_refuse("read", &lus_testkit::program!("a_loop_is_refused"));
}

/// The rule is checked at every statement and not where the invariant is
/// closed: a function that gives the `Opened` back is refused at its second
/// instruction.
#[test]
fn code_that_never_closes_is_refused_at_its_second_instruction() {
    both_refuse(
        "leave",
        &lus_testkit::program!("code_that_never_closes_is_refused_at_its_second_instruction"),
    );
}

/// A function holds an `Opened` among its binders from its first statement.
#[test]
fn an_opened_among_the_binders_is_held_from_the_first_statement() {
    both_refuse(
        "finish",
        &lus_testkit::program!("an_opened_among_the_binders_is_held_from_the_first_statement"),
    );
}

// ---- an `Opened` that is passed on ---------------------------------------------

/// An `Opened` whose kind is a parameter is one of an `.Atomic` invariant
/// at some call, so the rule of `lang.md` 4.8 holds of it.
#[test]
fn an_opened_of_a_kind_that_is_a_parameter_follows_the_rule() {
    both_refuse(
        "read",
        &lus_testkit::program!("an_opened_of_a_kind_that_is_a_parameter_follows_the_rule"),
    );
}

/// `pass` takes the `Opened` and gives one in its place, and the invariant
/// is open all along: no `close` stands between the two instructions.
#[test]
fn a_tracked_call_that_takes_an_opened_and_gives_one_keeps_the_count() {
    both_refuse(
        "read",
        &lus_testkit::program!("a_tracked_call_that_takes_an_opened_and_gives_one_keeps_the_count"),
    );
}

/// A call that runs and gives an `Opened` ran its body while the invariant
/// was open, and leaves it open: `leave` ran a load, and the caller runs a
/// store before the `close`. Only a tracked function gives one.
#[test]
fn a_call_that_runs_and_gives_an_opened_is_refused() {
    both_refuse_the_call(
        "read",
        &lus_testkit::program!("a_call_that_runs_and_gives_an_opened_is_refused"),
    );
}

/// A call that runs and takes an `Opened` runs its body while the invariant
/// is open: the caller runs a load, and `finish` runs another before its
/// `close`. Only a tracked function takes one.
#[test]
fn a_call_that_runs_and_takes_an_opened_is_refused() {
    both_refuse_the_call(
        "read",
        &lus_testkit::program!("a_call_that_runs_and_takes_an_opened_is_refused"),
    );
}

/// A list literal is no instruction and stands while the invariant is open
/// (`lang.md` 4.8).
#[test]
fn a_list_literal_stands_while_an_invariant_is_open() {
    both_accept(&lus_testkit::program!(
        "a_list_literal_stands_while_an_invariant_is_open"
    ));
}
