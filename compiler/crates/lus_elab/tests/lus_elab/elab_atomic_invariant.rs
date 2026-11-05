//! What stands while an atomic invariant is open (`lang.md` 4.8), from
//! source: between the call that gives an `Opened` of an `.Atomic` or a
//! `.Sequential` invariant and the call that takes it, tracked calls,
//! statements on erased or tracked values and one atomic instruction pass,
//! and LUS4024 stands at the first statement that breaks the rule.

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: the numbers, equality, and a type with a tag.
const PRELUDE: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Unit = ghost type { public Unit };\n\
     public Equal = type (T: Type = _, left: T, right: T) {\n\
     \x20   public Reflexivity: Self(left, left),\n\
     };\n\
     public Flag = free type { public Yes, public No };\n\
     public List = ghost type (T: Type) { public Nil, public Prepend(head: T, tail: Self(T)) };\n";

/// The machine: `u64`, and a function that runs.
const MACHINE: &str = crate::machine!(
    "\
     public external work: function (a: u64) -> u64;\n"
);

/// An invariant over one token: its kinds, its fact, its masks, and `open`
/// and `close` as the library declares them.
const INVARIANT: &str = "(u64) = std.machine;\n\
     public external ThreadId: ghost Type;\n\
     public external Name: ghost Type;\n\
     public Kind = ghost type {\n\
     \x20   public Atomic,\n\
     \x20   public Local(thread: ThreadId),\n\
     \x20   public Sequential(cells: List(u64)),\n\
     };\n\
     public external Token: tracked Type;\n\
     public Held = tracked type { public Held(token: Token) };\n\
     public external Mask: function (thread: ThreadId, bound: Natural) -> tracked Type;\n\
     public external Invariant: function (name: Name, kind: Kind, level: Natural) -> ghost Type;\n\
     public external Opened: function (name: Name, kind: Kind, thread: ThreadId, bound: Natural)\n\
     \x20   -> tracked Type;\n\
     public external open: tracked function (\n\
     \x20   name: Name,\n\
     \x20   kind: Kind,\n\
     \x20   level: Natural,\n\
     \x20   thread: ThreadId,\n\
     \x20   bound: Natural,\n\
     \x20   handle: Invariant(name, kind, level),\n\
     \x20   mask: Mask(thread, bound),\n\
     ) -> (inside: Token, opened: Opened(name, kind, thread, bound), mask: Mask(thread, level));\n\
     public external close: tracked function (\n\
     \x20   name: Name,\n\
     \x20   kind: Kind,\n\
     \x20   level: Natural,\n\
     \x20   thread: ThreadId,\n\
     \x20   bound: Natural,\n\
     \x20   handle: Invariant(name, kind, level),\n\
     \x20   opened: Opened(name, kind, thread, bound),\n\
     \x20   inside: Token,\n\
     \x20   mask: Mask(thread, level),\n\
     ) -> (mask: Mask(thread, bound));\n\
     public external step: tracked function (inside: Token) -> (inside: Token);\n\
     public external wrap: tracked function (inside: Token) -> (held: Held);\n\
     public external pass: tracked function (\n\
     \x20   name: Name, kind: Kind, thread: ThreadId, bound: Natural,\n\
     \x20   opened: Opened(name, kind, thread, bound),\n\
     ) -> (opened: Opened(name, kind, thread, bound));\n";

/// Two instructions of the target, which take and give the token of the
/// cell they act on.
const ATOMIC: &str = "(Token) = std.invariant;\n\
     public external load: function (at: u64, inside: Token) -> (value: u64, inside: Token);\n\
     public external store: function (at: u64, value: u64, inside: Token) -> (inside: Token);\n\
     public external sequential_load: function (at: u64, inside: Token) -> (value: u64, inside: Token);\n\
     public external sequential_store: function (at: u64, value: u64, inside: Token) -> (inside: Token);\n";

/// A prophecy, and `resolve`, which runs and compiles to nothing.
const PROPHECY: &str = "public external Prophecy: tracked Type;\n\
     public external resolve: function (value: u64, prophecy: Prophecy) -> (prophecy: Prophecy);\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Natural, Equal, Flag) = std.prelude;\n\
     (u64, work) = std.machine;\n\
     (ThreadId, Name, Kind, Token, Held, Mask, Invariant, Opened, open, close, step, wrap, pass)\n\
     \x20   = std.invariant;\n\
     (load, store, sequential_load, sequential_store) = std.atomic;\n\
     (Prophecy, resolve) = std.prophecy;\n";

/// The binders every function of a test takes: a cell, and an invariant of
/// some kind with the `Mask` that opens it.
fn binders(kind: &str) -> String {
    format!(
        "cell: u64, name: Name, level: Natural, thread: ThreadId, bound: Natural,\n\
         \x20   shared: Invariant(name, {kind}, level), top: Mask(thread, bound)"
    )
}

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    let main = format!("{NAMES}{text}");
    run_over(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/invariant.lus", INVARIANT),
        ("lib/atomic.lus", ATOMIC),
        ("lib/prophecy.lus", PROPHECY),
        ("main.lus", &main),
    ])
}

/// The same, of the files of a library and of `main.lus`.
fn run_over(files: &[(&str, &str)]) -> (Vec<String>, String) {
    let session = elab_lib::session(files);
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
        "read = function ({}, same: cell == cell)\n\
         \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (inside = stepped) = step(inside = held);\n\
         \x20   .Reflexivity = same;\n\
         \x20   depth: Natural = level;\n\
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
        ".Sequential(.Prepend(cell, .Nil))",
        "\x20   (value = found, inside = read) = sequential_load(at = cell, inside = held);\n\
         \x20   (inside = after) = sequential_store(at = cell, value = found, inside = read);\n",
    ));
    stands_at(&shown, "sequential_store(at = cell");
}

/// One run that gives LUS4029 once, and its text.
fn not_admitted(text: &str) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec!["LUS4029".to_string()], "{shown}");
    shown
}

/// A function `read` with one more address, `other`, that opens an
/// invariant of kind `.Sequential(cells)` around one `sequential_load` of `cell`.
fn around_a_load(cells: &str) -> String {
    format!(
        "read = function (other: u64, {}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = after) = sequential_load(at = cell, inside = held);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(&format!(".Sequential({cells})"))
    )
}

/// Under a `.Sequential(cells)` invariant one instruction over a sequential
/// cell at an address of `cells` passes, wherever the address stands in the
/// list.
#[test]
fn an_instruction_over_a_listed_cell_passes_under_a_sequential_invariant() {
    passes(&around_a_load(".Prepend(cell, .Nil)"));
    passes(&around_a_load(".Prepend(other, .Prepend(cell, .Nil))"));
}

/// An instruction that takes an order is refused under a `.Sequential`
/// invariant, though it is the only one (LUS4029).
#[test]
fn an_instruction_with_an_order_is_refused_under_a_sequential_invariant() {
    let shown = not_admitted(&around(
        ".Sequential(.Prepend(cell, .Nil))",
        "\x20   (value = found, inside = after) = load(at = cell, inside = held);\n",
    ));
    assert!(
        shown.contains("an instruction that is not over a sequential cell"),
        "{shown}"
    );
    stands_at(&shown, "load(at = cell");
    let opened = "the invariant that is still open is opened here\n  --> main.lus:9:";
    assert!(shown.contains(opened), "{shown}");
}

/// An instruction over a sequential cell that the kind does not list is
/// refused (LUS4029): the list is empty, or holds another address.
#[test]
fn an_instruction_over_a_cell_that_is_not_listed_is_refused() {
    for cells in [".Nil", ".Prepend(other, .Nil)"] {
        let shown = not_admitted(&around_a_load(cells));
        assert!(
            shown.contains("that is not one of the cells of the invariant"),
            "{shown}"
        );
        stands_at(&shown, "sequential_load(at = cell");
    }
}

/// A function that holds two `.Sequential` invariants open, the outer one
/// over `cell` and `other` and the inner one over `cell` alone, around one
/// `sequential_load` of `at`.
fn under_two_sequential(at: &str) -> String {
    format!(
        "read = function (other: u64, {}, inner: Name, deep: Natural,\n\
         \x20   narrow: Invariant(inner, .Sequential(.Prepend(cell, .Nil)), deep))\n\
         \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (inside = more, opened = second, mask = lower) = open(handle = narrow, mask = low);\n\
         \x20   (value = found, inside = after) = sequential_load(at = {at}, inside = held);\n\
         \x20   (mask = mid) = close(handle = narrow, opened = second, inside = more, mask = lower);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = mid);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(".Sequential(.Prepend(cell, .Prepend(other, .Nil)))")
    )
}

/// Where two `.Sequential` invariants are open, one inside the other, the
/// instruction is at an address that each of them lists (`lang.md` 4.8):
/// `cell`, which both list, passes, and `other`, which the inner one does
/// not list, is refused (LUS4029).
#[test]
fn under_two_sequential_invariants_the_cell_is_one_both_list() {
    passes(&under_two_sequential("cell"));
    let shown = not_admitted(&under_two_sequential("other"));
    assert!(
        shown.contains("that is not one of the cells of the invariant"),
        "{shown}"
    );
    stands_at(&shown, "sequential_load(at = other");
}

/// Two `.Sequential` invariants open one inside the other share one count
/// of instructions (`lang.md` 4.8), though each instruction is at a cell
/// both list: the `sequential_load` under the outer one alone is the one
/// instruction of both, and the `sequential_store` under the two is refused.
#[test]
fn two_sequential_invariants_one_inside_the_other_share_the_count() {
    let shown = fails(&format!(
        "read = function ({}, inner: Name, deep: Natural,\n\
         \x20   narrow: Invariant(inner, .Sequential(.Prepend(cell, .Nil)), deep))\n\
         \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = read) = sequential_load(at = cell, inside = held);\n\
         \x20   (inside = more, opened = second, mask = lower) = open(handle = narrow, mask = low);\n\
         \x20   (inside = after) = sequential_store(at = cell, value = found, inside = read);\n\
         \x20   (mask = mid) = close(handle = narrow, opened = second, inside = more, mask = lower);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = mid);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(".Sequential(.Prepend(cell, .Nil))")
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "sequential_store(at = cell");
}

/// An `.Atomic` invariant admits an instruction over a sequential cell, as
/// it admits any one instruction.
#[test]
fn an_atomic_invariant_admits_an_instruction_over_a_sequential_cell() {
    passes(&around(
        ".Atomic",
        "\x20   (value = found, inside = after) = sequential_load(at = cell, inside = held);\n",
    ));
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

/// A local function of no binder is a function value: its body runs where
/// it is called, and such a call runs as any other does.
#[test]
fn a_call_of_a_local_function_of_no_binder_is_refused() {
    let shown = fails(&format!(
        "read = function ({}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   later = function () -> u64 {{ work(a = 1) }};\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = after) = load(at = cell, inside = held);\n\
         \x20   got = later();\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   (value = got, mask = back)\n\
         }};\n",
        binders(".Atomic")
    ));
    assert!(shown.contains("a call that runs"), "{shown}");
    stands_at(&shown, "later()");
}

/// Writing a local function down runs nothing, while the invariant is open
/// too: only a call of it runs its body.
#[test]
fn a_local_function_written_while_the_invariant_is_open_passes() {
    passes(&format!(
        "read = function ({}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   later = function () -> u64 {{ work(a = 1) }};\n\
         \x20   (value = found, inside = after) = load(at = cell, inside = held);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   got = later();\n\
         \x20   (value = got, mask = back)\n\
         }};\n",
        binders(".Atomic")
    ));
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
        "\x20   length_field_counts_items = loop (k: Natural = level) {\n\
         \x20       match k {\n\
         \x20           .Zero { cell }\n\
         \x20           .Successor(lower) { self(k = lower) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   (value = found, inside = after) = load(at = length_field_counts_items, inside = held);\n",
    ));
    assert!(shown.contains("a loop"), "{shown}");
    stands_at(&shown, "loop (k: Natural = level)");
}

/// Only a tracked function gives an `Opened`: a function that runs with one
/// in its result is refused where it is declared, whatever its body does.
#[test]
fn a_function_that_runs_and_gives_an_opened_is_refused_where_it_is_declared() {
    let shown = fails(&format!(
        "leave = function ({})\n\
         \x20   -> (inside: Token, opened: Opened(name, .Atomic, thread, bound),\n\
         \x20       mask: Mask(thread, level)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   (inside = read, opened = key, mask = low)\n\
         }};\n",
        binders(".Atomic")
    ));
    assert!(
        shown.contains("a function that runs and gives the `Opened`"),
        "{shown}"
    );
    stands_at(&shown, "leave = function");
}

/// A function that runs and gives an `Opened`, and one that takes one, with
/// no body to refuse.
const LEAVE_AND_FINISH: &str = "external leave: function (\n\
     \x20   cell: u64, name: Name, level: Natural, thread: ThreadId, bound: Natural,\n\
     \x20   shared: Invariant(name, .Atomic, level), top: Mask(thread, bound),\n\
     ) -> (value: u64, inside: Token, opened: Opened(name, .Atomic, thread, bound),\n\
     \x20   mask: Mask(thread, level));\n\
     external finish: function (\n\
     \x20   cell: u64, name: Name, level: Natural, thread: ThreadId, bound: Natural,\n\
     \x20   shared: Invariant(name, .Atomic, level), held: Token,\n\
     \x20   key: Opened(name, .Atomic, thread, bound), low: Mask(thread, level),\n\
     ) -> (value: u64, mask: Mask(thread, bound));\n";

/// A call that runs and gives an `Opened` ran its body while the invariant
/// was open, so it is refused where it stands, with nothing held before it.
#[test]
fn a_call_that_runs_and_gives_an_opened_is_refused_where_it_stands() {
    let shown = fails(&format!(
        "{LEAVE_AND_FINISH}\
         read = function ({}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (value = found, inside = held, opened = key, mask = low)\n\
         \x20       = leave(cell, shared = shared, top = top);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = held, mask = low);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(".Atomic")
    ));
    assert!(
        shown.contains("a call that runs and takes or gives the `Opened`"),
        "{shown}"
    );
    stands_at(&shown, "leave(cell");
}

/// A call that runs and takes an `Opened` runs its body while the invariant
/// is open, so it is refused where it stands, with no instruction before it.
#[test]
fn a_call_that_runs_and_takes_an_opened_is_refused_where_it_stands() {
    let shown = fails(&format!(
        "{LEAVE_AND_FINISH}\
         read = function ({}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, mask = back)\n\
         \x20       = finish(cell, shared = shared, held = held, key = key, low = low);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(".Atomic")
    ));
    assert!(
        shown.contains("a call that runs and takes or gives the `Opened`"),
        "{shown}"
    );
    assert!(
        shown.contains("the invariant that is still open is opened here"),
        "{shown}"
    );
    stands_at(&shown, "finish(cell");
}

/// A function that opens the invariant, runs `before`, passes the `Opened`
/// through a tracked call, runs `after`, which leaves the token named
/// `last`, and closes it.
fn passed_on(before: &str, after: &str) -> String {
    format!(
        "read = function ({}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         {before}\
         \x20   (opened = again) = pass(opened = key);\n\
         {after}\
         \x20   (mask = back) = close(handle = shared, opened = again, inside = last, mask = low);\n\
         \x20   (value = cell, mask = back)\n\
         }};\n",
        binders(".Atomic")
    )
}

/// A tracked call that takes the `Opened` and gives one does not start the
/// count again: the store is a second instruction.
#[test]
fn a_tracked_call_that_takes_an_opened_and_gives_one_keeps_the_count() {
    let shown = fails(&passed_on(
        "\x20   (value = found, inside = read) = load(at = cell, inside = held);\n",
        "\x20   (inside = last) = store(at = cell, value = found, inside = read);\n",
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "store(at = cell");
}

/// With one instruction, the same tracked call stands.
#[test]
fn a_tracked_call_passes_an_opened_on() {
    passes(&passed_on(
        "",
        "\x20   (value = found, inside = last) = load(at = cell, inside = held);\n",
    ));
}

/// An invariant opened inside another shares its count: the instruction
/// that ran under the outer one alone is the one instruction of both, and
/// the second is refused once.
#[test]
fn a_nested_invariant_shares_the_count() {
    let shown = fails(&format!(
        "read = function ({}, inner: Name, deep: Natural, other: Invariant(inner, .Atomic, deep))\n\
         \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   (inside = more, opened = second, mask = lower) = open(handle = other, mask = low);\n\
         \x20   (inside = after) = store(at = cell, value = found, inside = read);\n\
         \x20   (mask = mid) = close(handle = other, opened = second, inside = more, mask = lower);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = mid);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(".Atomic")
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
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

/// An `Opened` whose kind is not forced follows the rule of `.Atomic`
/// (`lang.md` 4.8): the kind is a parameter, and a call gives `.Atomic`.
#[test]
fn a_kind_that_is_a_parameter_follows_the_rule_of_atomic() {
    let shown = fails(&format!(
        "kind_of = function (kind: Kind, {}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   (inside = after) = store(at = cell, value = found, inside = read);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders("kind")
    ));
    assert!(shown.contains("a second atomic instruction"), "{shown}");
    stands_at(&shown, "store(at = cell");
    passes(&format!(
        "kind_of = function (kind: Kind, {}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = after) = load(at = cell, inside = held);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders("kind")
    ));
}

/// Only a tracked function takes an `Opened`: a function that runs with one
/// among its binders is refused at the binder, whether its kind is `.Atomic`
/// or is not forced.
#[test]
fn a_function_that_runs_and_takes_an_opened_is_refused_at_the_binder() {
    for (kinds, kind) in [("", ".Atomic"), ("kind: Kind, ", "kind")] {
        let shown = fails(&format!(
            "finish = function ({kinds}cell: u64, name: Name, level: Natural, thread: ThreadId,\n\
             \x20   bound: Natural, shared: Invariant(name, {kind}, level), held: Token,\n\
             \x20   low: Mask(thread, level), key: Opened(name, {kind}, thread, bound))\n\
             \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
             \x20   (value = found, inside = after) = load(at = cell, inside = held);\n\
             \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
             \x20   (value = found, mask = back)\n\
             }};\n"
        ));
        assert!(
            shown.contains("a function that runs and takes the `Opened`"),
            "{shown}"
        );
        assert!(
            shown.contains("the invariant that is still open comes in here"),
            "{shown}"
        );
        stands_at(&shown, "key: Opened(name");
    }
}

/// A tracked function takes an `Opened` and gives one.
#[test]
fn a_tracked_function_takes_an_opened_and_gives_one() {
    passes(
        "relay = tracked function (name: Name, thread: ThreadId, bound: Natural,\n\
         \x20   key: Opened(name, .Atomic, thread, bound))\n\
         \x20   -> (opened: Opened(name, .Atomic, thread, bound)) {\n\
         \x20   (opened = again) = pass(opened = key);\n\
         \x20   (opened = again)\n\
         };\n",
    );
}

// ---- cells ------------------------------------------------------------------

/// The prelude of the library.
const STD_PRELUDE: &str = include_str!("../../../../../std/prelude.lus");

/// The machine module of the library.
const STD_MACHINE: &str = include_str!("../../../../../std/machine.lus");

/// `memory` as far as a local with an address needs it: the address, the
/// access to its cell, and a function that takes them.
const ADDRESSES: &str = "public external Pointer: function (T: Type) -> free Type;\n\
     public Above = ghost type { Last(n: Natural), More(n: Natural, rest: Self) };\n\
     public Part = ghost type { Whole(n: Natural), Fraction(whole: Natural, rest: Above) };\n\
     public external Access: function (T: Type = _, at: Pointer(T), content: Content(T), part: Part = 1)\n\
     \x20   -> tracked Type;\n\
     public external Gave: function (T: tracked Type = _, token: ghost T, rest: Type) -> ghost Type;\n\
     public external Shell: function (T: Type = _, at: Pointer(T), content: Content(T), part: Part = 1, taken: Type = Unit)\n\
     \x20   -> tracked Type;\n\
     public external write: function (T: linear Type, at: Pointer(T), access: Access(at, .Uninitialized), value: T)\n\
     \x20   -> (access: Access(at, value));\n\
     public external forget: tracked function (T: free Type, at: Pointer(T), content: Content(T),\n\
     \x20   access: Access(at, content)) -> (access: Access(at, .Uninitialized));\n\
     public external peek: function (at: Pointer(u64), held: ghost u64, part: Part,\n\
     \x20   access: Access(at, held, part)) -> (count: u64, access);\n";

/// The codes of one file over the library's prelude and machine, with the
/// invariant, the instructions, and a `memory` with those names.
fn cells(memory: &'static str, names: &str, text: &str) -> (Vec<String>, String) {
    let main = format!(
        "(ThreadId, Name, Token, Mask, Invariant, Opened, open, close) = std.invariant;\n\
         (load, store) = std.atomic;\n\
         ({names}) = std.memory;\n\
         {text}"
    );
    lus_testkit::with_big_stack(move || {
        run_over(&[
            ("lib/prelude.lus", STD_PRELUDE),
            ("lib/machine.lus", STD_MACHINE),
            ("lib/invariant.lus", INVARIANT),
            ("lib/atomic.lus", ATOMIC),
            ("lib/memory.lus", memory),
            ("main.lus", &main),
        ])
    })
}

/// A function over a value of `Kept` that runs `before`, opens the invariant, runs
/// `middle`, which leaves a `u64` named `found` and the token named `after`,
/// closes it, and runs `end`.
fn around_cell(before: &str, middle: &str, end: &str) -> String {
    format!(
        "touch = function ({}, p: Kept) -> (value: u64, p: Kept, mask: Mask(thread, bound)) {{\n\
         {before}\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         {middle}\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         {end}\
         \x20   (value = found, p, mask = back)\n\
         }};\n",
        binders(".Atomic")
    )
}

/// The same with nothing kept but a number.
fn local(before: &str, middle: &str, end: &str) -> String {
    format!("Kept = u64;\n{}", around_cell(before, middle, end))
}

/// One run over the cells that gives LUS4024 once, and its text.
fn cell_fails(memory: &'static str, names: &str, text: &str) -> String {
    let (codes, shown) = cells(memory, names, text);
    assert_eq!(codes, vec!["LUS4024".to_string()], "{shown}");
    shown
}

/// A local with an address has a frame, which is made where it is bound:
/// bound while the invariant is open it is refused, and bound before it is
/// not.
#[test]
fn the_frame_of_a_local_cell_is_refused() {
    let shown = cell_fails(
        ADDRESSES,
        "Pointer, Part, Access, peek",
        &local(
            "",
            "\x20   slot = cell;\n\
         \x20   (value = found, inside = after) = load(at = cell, inside = held);\n",
            "\x20   (count = seen) = peek(at = slot.pointer);\n",
        ),
    );
    assert!(shown.contains("the frame of a local cell"), "{shown}");
    stands_at(&shown, "slot = cell");
    let (codes, shown) = cells(
        ADDRESSES,
        "Pointer, Part, Access, peek",
        &local(
            "\x20   slot = cell;\n",
            "\x20   (value = found, inside = after) = load(at = cell, inside = held);\n",
            "\x20   (count = seen) = peek(at = slot.pointer);\n",
        ),
    );
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
}
