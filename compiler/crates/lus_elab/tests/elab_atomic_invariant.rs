//! What stands while an atomic invariant is open (`lang.md` 4.8), from
//! source: between the call that gives an `Opened` of an `.Atomic` or a
//! `.Sequential` invariant and the call that takes it, tracked calls,
//! statements on erased or tracked values and one atomic instruction pass,
//! and LUS4024 stands at the first statement that breaks the rule.

mod elab_lib;

use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: the numbers, equality, and a type with a tag.
const PRELUDE: &str = "pub Nat = type { pub Zero, pub Succ(pred: Self) };\n\
     pub Unit = 0 type { pub Unit };\n\
     pub Eq = type (T: Type, left: T, right: T) {\n\
     \x20   pub Refl: Self(left, left),\n\
     };\n\
     pub Flag = * type { pub Yes, pub No };\n";

/// The machine: `u64`, and a function that runs.
const MACHINE: &str = "pub extern u64: * Type;\n\
     pub extern work: function (a: u64) -> u64;\n";

/// An invariant over one token: its kinds, its fact, its masks, and `open`
/// and `close` as the library declares them.
const INVARIANT: &str = "pub extern ThreadId: 0 Type;\n\
     pub extern Name: 0 Type;\n\
     pub Kind = 0 type {\n\
     \x20   pub Atomic,\n\
     \x20   pub Local(thread: ThreadId),\n\
     \x20   pub Sequential(cells: Nat),\n\
     };\n\
     pub extern Token: tracked Type;\n\
     pub Held = tracked type { pub Held(token: Token) };\n\
     pub extern Mask: function (thread: ThreadId, bound: Nat) -> tracked Type;\n\
     pub extern Invariant: function (name: Name, kind: Kind, level: Nat) -> 0 Type;\n\
     pub extern Opened: function (name: Name, kind: Kind, thread: ThreadId, bound: Nat)\n\
     \x20   -> tracked Type;\n\
     pub extern open: tracked function (\n\
     \x20   name: Name,\n\
     \x20   kind: Kind,\n\
     \x20   level: Nat,\n\
     \x20   thread: ThreadId,\n\
     \x20   bound: Nat,\n\
     \x20   handle: Invariant(name, kind, level),\n\
     \x20   mask: Mask(thread, bound),\n\
     ) -> (inside: Token, opened: Opened(name, kind, thread, bound), mask: Mask(thread, level));\n\
     pub extern close: tracked function (\n\
     \x20   name: Name,\n\
     \x20   kind: Kind,\n\
     \x20   level: Nat,\n\
     \x20   thread: ThreadId,\n\
     \x20   bound: Nat,\n\
     \x20   handle: Invariant(name, kind, level),\n\
     \x20   opened: Opened(name, kind, thread, bound),\n\
     \x20   inside: Token,\n\
     \x20   mask: Mask(thread, level),\n\
     ) -> (mask: Mask(thread, bound));\n\
     pub extern step: tracked function (inside: Token) -> (inside: Token);\n\
     pub extern wrap: tracked function (inside: Token) -> (held: Held);\n";

/// Two instructions of the target, which take and give the token of the
/// cell they act on.
const ATOMIC: &str = "(Token) = std.invariant;\n\
     pub extern load: function (at: u64, inside: Token) -> (value: u64, inside: Token);\n\
     pub extern store: function (at: u64, value: u64, inside: Token) -> (inside: Token);\n";

/// A prophecy, and `resolve`, which runs and compiles to nothing.
const PROPHECY: &str = "pub extern Prophecy: tracked Type;\n\
     pub extern resolve: function (value: u64, prophecy: Prophecy) -> (prophecy: Prophecy);\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Nat, Eq, Flag) = std.prelude;\n\
     (u64, work) = std.machine;\n\
     (ThreadId, Name, Token, Held, Mask, Invariant, Opened, open, close, step, wrap)\n\
     \x20   = std.invariant;\n\
     (load, store) = std.atomic;\n\
     (Prophecy, resolve) = std.prophecy;\n";

/// The binders every function of a test takes: a cell, and an invariant of
/// some kind with the `Mask` that opens it.
fn binders(kind: &str) -> String {
    format!(
        "cell: u64, name: Name, level: Nat, thread: ThreadId, bound: Nat,\n\
         \x20   shared: Invariant(name, {kind}, level), top: Mask(thread, bound)"
    )
}

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/invariant.lus", INVARIANT),
        ("lib/atomic.lus", ATOMIC),
        ("lib/prophecy.lus", PROPHECY),
        ("main.lus", &main),
    ]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    let codes = diagnostics
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    let text = diagnostics
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect::<Vec<String>>()
        .join("\n");
    (codes, text)
}

/// One run that has to pass.
fn passes(text: &str) {
    let (codes, shown) = run(text);
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
}

/// One run that gives LUS4024 once, and its text.
fn fails(text: &str) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec!["LUS4024".to_string()], "{shown}");
    shown
}

/// A function that opens the invariant, runs `middle`, which leaves a `u64`
/// named `found` and the token named `after`, and closes it.
fn around(kind: &str, middle: &str) -> String {
    format!(
        "read = function ({}, flag: Flag) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         {middle}\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(kind)
    )
}

/// The line of the source an error stands at, as its text shows it.
fn stands_at(shown: &str, line: &str) {
    let at = shown.lines().find(|found| found.contains(" | "));
    assert!(at.is_some_and(|found| found.contains(line)), "{shown}");
}

#[test]
fn one_instruction_passes_with_tracked_calls_and_erased_statements_around_it() {
    passes(&format!(
        "read = function ({}, same: Eq(cell, cell))\n\
         \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (inside = stepped) = step(inside = held);\n\
         \x20   .Refl = same;\n\
         \x20   depth: 0 Nat = level;\n\
         \x20   (held = wrapped) = wrap(inside = stepped);\n\
         \x20   .Held(token = inner) = wrapped;\n\
         \x20   (value = found, inside = after) = load(at = cell, inside = inner);\n\
         \x20   (inside = last) = step(inside = after);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = last, mask = low);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(".Atomic")
    ));
}

/// `resolve` runs and compiles to nothing, so it is not a second
/// instruction.
#[test]
fn resolve_stands_beside_the_one_instruction() {
    passes(&format!(
        "read = function ({}, prophecy: Prophecy)\n\
         \x20   -> (value: u64, told: Prophecy, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = after) = load(at = cell, inside = held);\n\
         \x20   (prophecy = known) = resolve(value = found, prophecy = prophecy);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   (value = found, told = known, mask = back)\n\
         }};\n",
        binders(".Atomic")
    ));
}

#[test]
fn a_second_instruction_is_refused_where_it_stands() {
    let shown = fails(&around(
        ".Atomic",
        "\x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   (inside = after) = store(at = cell, value = found, inside = read);\n",
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "store(at = cell");
    // The other place is the `open` that is still open there.
    let opened = "the invariant that is still open is opened here\n  --> main.lus:9:";
    assert!(shown.contains(opened), "{shown}");
}

/// A `.Sequential` invariant follows the same rule.
#[test]
fn a_sequential_invariant_follows_the_same_rule() {
    let shown = fails(&around(
        ".Sequential(level)",
        "\x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   (inside = after) = store(at = cell, value = found, inside = read);\n",
    ));
    stands_at(&shown, "store(at = cell");
}

#[test]
fn a_call_that_runs_is_refused() {
    let shown = fails(&around(
        ".Atomic",
        "\x20   moved = work(a = cell);\n\
         \x20   (value = found, inside = after) = load(at = moved, inside = held);\n",
    ));
    assert!(shown.contains("a call that runs"), "{shown}");
    stands_at(&shown, "work(a = cell)");
}

/// The first statement that breaks the rule is the error, and no later one.
#[test]
fn only_the_first_statement_that_breaks_the_rule_is_refused() {
    let shown = fails(&around(
        ".Atomic",
        "\x20   moved = work(a = cell);\n\
         \x20   again = work(a = moved);\n\
         \x20   (value = found, inside = after) = load(at = again, inside = held);\n",
    ));
    stands_at(&shown, "work(a = cell)");
}

#[test]
fn a_match_on_a_value_in_the_program_is_refused() {
    let shown = fails(&around(
        ".Atomic",
        "\x20   chosen = match flag {\n\
         \x20       .Yes { cell }\n\
         \x20       .No { cell }\n\
         \x20   };\n\
         \x20   (value = found, inside = after) = load(at = chosen, inside = held);\n",
    ));
    assert!(
        shown.contains("a `match` on a value in the program"),
        "{shown}"
    );
    stands_at(&shown, "match flag");
}

#[test]
fn a_loop_is_refused() {
    let shown = fails(&around(
        ".Atomic",
        "\x20   counted = loop (k: Nat = level) {\n\
         \x20       match k {\n\
         \x20           .Zero { cell }\n\
         \x20           .Succ(lower) { self(k = lower) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   (value = found, inside = after) = load(at = counted, inside = held);\n",
    ));
    assert!(shown.contains("a loop"), "{shown}");
    stands_at(&shown, "loop (k: Nat = level)");
}

/// The rule is checked at every statement and not where the invariant is
/// closed: a function that gives the `Opened` back is refused at its second
/// instruction.
#[test]
fn code_that_never_closes_is_refused_at_its_first_breaking_statement() {
    let shown = fails(&format!(
        "leave = function ({})\n\
         \x20   -> (inside: Token, opened: Opened(name, .Atomic, thread, bound),\n\
         \x20       mask: Mask(thread, level)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   (inside = after) = store(at = cell, value = found, inside = read);\n\
         \x20   (inside = after, opened = key, mask = low)\n\
         }};\n",
        binders(".Atomic")
    ));
    stands_at(&shown, "store(at = cell");
}

/// What runs after the `close` is not under the invariant, though the name
/// of the `Opened` is still in scope there.
#[test]
fn what_runs_after_the_close_is_not_under_the_invariant() {
    passes(&format!(
        "read = function ({}, flag: Flag) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   first = work(a = cell);\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = after) = load(at = first, inside = held);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   more = work(a = found);\n\
         \x20   match flag {{\n\
         \x20       .Yes {{ (value = more, mask = back) }}\n\
         \x20       .No {{ (value = found, mask = back) }}\n\
         \x20   }}\n\
         }};\n",
        binders(".Atomic")
    ));
}

/// Nothing has to find a `.Local` invariant closed, so its `Opened` is held
/// across any number of instructions.
#[test]
fn a_local_invariant_is_held_across_several_instructions() {
    passes(&around(
        ".Local(thread)",
        "\x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   moved = work(a = found);\n\
         \x20   (inside = after) = store(at = cell, value = moved, inside = read);\n",
    ));
}
