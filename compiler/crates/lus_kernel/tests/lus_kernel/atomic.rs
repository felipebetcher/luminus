//! The kernel beside the checker on what stands while an atomic invariant
//! is open (`lang.md` 4.8), on programs written as source. Each program is
//! elaborated over a small library, the passes over the core say what they
//! refuse, and the kernel is asked about every definition whatever they
//! said. The two share no code, so they agree by accident only when both
//! are right.

use lus_core::ids::GlobalId;
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

/// The prelude: the numbers, equality, and a type with a tag.
const PRELUDE: &str = "\
public Natural = type { public Zero, public Successor(predecessor: Self) };
public Unit = ghost type { public Unit };
public Equal = proposition type (T: Type, left: T, right: T) {
    public Reflexivity: Self(left, left),
};
public Flag = free type { public Yes, public No };
public List = ghost type (T: Type) { public Nil, public Prepend(head: T, tail: Self(T)) };
public external Array: function (T: linear Type, n: Natural) -> linear Type;
";

/// The machine: the integer types as `machine.lus` declares them, and a
/// function that runs.
const MACHINE: &str = "\
public Sign = ghost type { public Unsigned, public Signed };
public Width = ghost type { public Bits8, public Bits16, public Bits32, public Bits64 };
public external MachineInteger: function (sign: Sign, width: Width) -> free Type;
public u64 = MachineInteger(.Unsigned, .Bits64);
public external work: function (a: u64) -> u64;
";

/// An invariant over one token: its kinds, its fact, its masks, and `open`
/// and `close`.
const INVARIANT: &str = "\
(u64) = std.machine;
public external ThreadId: ghost Type;
public external Name: ghost Type;
public Kind = ghost type {
    public Atomic,
    public Local(thread: ThreadId),
    public Sequential(cells: List(u64)),
};
public external Token: tracked Type;
public Held = tracked type { public Held(token: Token) };
public external Mask: function (thread: ThreadId, bound: Natural) -> tracked Type;
public external Invariant: function (name: Name, kind: Kind, level: Natural) -> ghost Type;
public external Opened: function (name: Name, kind: Kind, thread: ThreadId, bound: Natural)
    -> tracked Type;
public external open: tracked function (
    name: Name, kind: Kind, level: Natural, thread: ThreadId, bound: Natural,
    handle: Invariant(name, kind, level),
    mask: Mask(thread, bound),
) -> (inside: Token, opened: Opened(name, kind, thread, bound), mask: Mask(thread, level));
public external close: tracked function (
    name: Name, kind: Kind, level: Natural, thread: ThreadId, bound: Natural,
    handle: Invariant(name, kind, level),
    opened: Opened(name, kind, thread, bound),
    inside: Token,
    mask: Mask(thread, level),
) -> (mask: Mask(thread, bound));
public external step: tracked function (inside: Token) -> (inside: Token);
public external wrap: tracked function (inside: Token) -> (held: Held);
public external pass: tracked function (
    name: Name, kind: Kind, thread: ThreadId, bound: Natural,
    opened: Opened(name, kind, thread, bound),
) -> (opened: Opened(name, kind, thread, bound));
";

/// Two instructions of the target, which take and give the token of the
/// cell they act on.
const ATOMIC: &str = "\
(Token) = std.invariant;
public external load: function (at: u64, inside: Token) -> (value: u64, inside: Token);
public external store: function (at: u64, value: u64, inside: Token) -> (inside: Token);
public external sequential_load: function (at: u64, inside: Token) -> (value: u64, inside: Token);
public external sequential_store: function (at: u64, value: u64, inside: Token) -> (inside: Token);
";

/// A prophecy, and `resolve`, which runs and compiles to nothing.
const PROPHECY: &str = "\
public external Prophecy: tracked Type;
public external resolve: function (value: u64, prophecy: Prophecy) -> (prophecy: Prophecy);
";

/// The names of the library a test writes bare.
const NAMES: &str = "\
(Natural, Equal, Flag) = std.prelude;
(u64, work) = std.machine;
(ThreadId, Name, Kind, Token, Held, Mask, Invariant, Opened, open, close, step, wrap, pass)
    = std.invariant;
(load, store, sequential_load, sequential_store) = std.atomic;
(Prophecy, resolve) = std.prophecy;
";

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
    let main = format!("{NAMES}{text}");
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/invariant.lus", INVARIANT),
        ("lib/atomic.lus", ATOMIC),
        ("lib/prophecy.lus", PROPHECY),
        ("main.lus", &main),
    ]);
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

/// The binders every function of a test takes: a cell, and an invariant of
/// some kind with the `Mask` that opens it.
fn binders(kind: &str) -> String {
    format!(
        "cell: u64, name: Name, level: Natural, thread: ThreadId, bound: Natural,\n\
         \x20   shared: Invariant(name, {kind}, level), top: Mask(thread, bound)"
    )
}

/// A function `read` that opens the invariant, runs `middle`, which leaves
/// a `u64` named `found` and the token named `after`, and closes it.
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
    both_accept(&format!(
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
    both_accept(&format!(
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

/// The `Opened` is held to the call that takes it, and no longer, though
/// its name stays in scope.
#[test]
fn what_runs_before_the_open_and_after_the_close_is_not_under_the_invariant() {
    both_accept(&format!(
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
    both_accept(&around(
        ".Local(thread)",
        "\x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   moved = work(a = found);\n\
         \x20   (inside = after) = store(at = cell, value = moved, inside = read);\n",
    ));
}

/// An `.Atomic` invariant of a lower level is opened and closed while a
/// `.Local` one is open, each time around one instruction.
#[test]
fn an_atomic_invariant_is_opened_twice_inside_a_local_one() {
    both_accept(&format!(
        "read = function ({}, inner: Name, deep: Natural, other: Invariant(inner, .Atomic, deep))\n\
         \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (inside = more, opened = second, mask = lower) = open(handle = other, mask = low);\n\
         \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   (mask = mid) = close(handle = other, opened = second, inside = more, mask = lower);\n\
         \x20   moved = work(a = found);\n\
         \x20   (inside = again, opened = third, mask = lowest) = open(handle = other, mask = mid);\n\
         \x20   (inside = after) = store(at = cell, value = moved, inside = read);\n\
         \x20   (mask = last) = close(handle = other, opened = third, inside = again, mask = lowest);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = last);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(".Local(thread)")
    ));
}

// ---- what is refused -----------------------------------------------------------

#[test]
fn a_second_instruction_is_refused() {
    both_refuse(
        "read",
        &around(
            ".Atomic",
            "\x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
             \x20   (inside = after) = store(at = cell, value = found, inside = read);\n",
        ),
    );
}

#[test]
fn a_sequential_invariant_follows_the_same_rule() {
    both_refuse(
        "read",
        &around(
            ".Sequential(.Prepend(cell, .Nil))",
            "\x20   (value = found, inside = read) = sequential_load(at = cell, inside = held);\n\
             \x20   (inside = after) = sequential_store(at = cell, value = found, inside = read);\n",
        ),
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

#[test]
fn an_instruction_over_a_listed_cell_stands_under_a_sequential_invariant() {
    both_accept(&around_a_load(".Prepend(cell, .Nil)"));
    both_accept(&around_a_load(".Prepend(other, .Prepend(cell, .Nil))"));
}

#[test]
fn an_instruction_with_an_order_is_refused_under_a_sequential_invariant() {
    both_refuse_the_instruction(&around(
        ".Sequential(.Prepend(cell, .Nil))",
        "\x20   (value = found, inside = after) = load(at = cell, inside = held);\n",
    ));
}

#[test]
fn an_instruction_over_a_cell_that_is_not_listed_is_refused() {
    both_refuse_the_instruction(&around_a_load(".Nil"));
    both_refuse_the_instruction(&around_a_load(".Prepend(other, .Nil)"));
}

/// A function `read` that holds two `.Sequential` invariants open, the
/// outer one over `cell` and `other` and the inner one over `cell` alone,
/// around one `sequential_load` of `at`.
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
/// `cell`, which both list, stands, and `other`, which the inner one does
/// not list, is refused.
#[test]
fn under_two_sequential_invariants_the_cell_is_one_both_list() {
    both_accept(&under_two_sequential("cell"));
    both_refuse_the_instruction(&under_two_sequential("other"));
}

/// Two `.Sequential` invariants open one inside the other share one count
/// of instructions (`lang.md` 4.8): the `sequential_load` under the outer one
/// alone is the one instruction of both, and the `sequential_store` under the two
/// is a second.
#[test]
fn two_sequential_invariants_one_inside_the_other_share_the_count() {
    both_refuse(
        "read",
        &format!(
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
        ),
    );
}

#[test]
fn an_atomic_invariant_admits_an_instruction_over_a_sequential_cell() {
    both_accept(&around(
        ".Atomic",
        "\x20   (value = found, inside = after) = sequential_load(at = cell, inside = held);\n",
    ));
}

#[test]
fn a_call_that_runs_is_refused() {
    both_refuse(
        "read",
        &around(
            ".Atomic",
            "\x20   moved = work(a = cell);\n\
             \x20   (value = found, inside = after) = load(at = moved, inside = held);\n",
        ),
    );
}

#[test]
fn a_match_on_a_value_in_the_program_is_refused() {
    both_refuse(
        "read",
        &around(
            ".Atomic",
            "\x20   chosen = match flag {\n\
             \x20       .Yes { cell }\n\
             \x20       .No { cell }\n\
             \x20   };\n\
             \x20   (value = found, inside = after) = load(at = chosen, inside = held);\n",
        ),
    );
}

#[test]
fn a_loop_is_refused() {
    both_refuse(
        "read",
        &around(
            ".Atomic",
            "\x20   length_field_counts_items = loop (go: Flag = flag) { cell };\n\
             \x20   (value = found, inside = after) = load(at = length_field_counts_items, inside = held);\n",
        ),
    );
}

/// The rule is checked at every statement and not where the invariant is
/// closed: a function that gives the `Opened` back is refused at its second
/// instruction.
#[test]
fn code_that_never_closes_is_refused_at_its_second_instruction() {
    both_refuse(
        "leave",
        &format!(
            "leave = function ({})\n\
             \x20   -> (inside: Token, opened: Opened(name, .Atomic, thread, bound),\n\
             \x20       mask: Mask(thread, level)) {{\n\
             \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
             \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
             \x20   (inside = after) = store(at = cell, value = found, inside = read);\n\
             \x20   (inside = after, opened = key, mask = low)\n\
             }};\n",
            binders(".Atomic")
        ),
    );
}

/// A function holds an `Opened` among its binders from its first statement.
#[test]
fn an_opened_among_the_binders_is_held_from_the_first_statement() {
    both_refuse(
        "finish",
        &format!(
            "finish = function ({}, held: Token, key: Opened(name, .Atomic, thread, bound),\n\
             \x20   low: Mask(thread, level))\n\
             \x20   -> (value: u64, mask: Mask(thread, bound), top: Mask(thread, bound)) {{\n\
             \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
             \x20   (inside = after) = store(at = cell, value = found, inside = read);\n\
             \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
             \x20   (value = found, mask = back, top = top)\n\
             }};\n",
            binders(".Atomic")
        ),
    );
}

// ---- an `Opened` that is passed on ---------------------------------------------

/// `leave` opens the invariant, runs one instruction and gives the
/// `Opened` back; `finish` takes an `Opened` with what goes with it, runs
/// one instruction and closes.
fn leave_and_finish() -> String {
    format!(
        "leave = function ({})\n\
         \x20   -> (value: u64, inside: Token, opened: Opened(name, .Atomic, thread, bound),\n\
         \x20       mask: Mask(thread, level)) {{\n\
         \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
         \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
         \x20   (value = found, inside = read, opened = key, mask = low)\n\
         }};\n\
         finish = function (cell: u64, name: Name, level: Natural, thread: ThreadId, bound: Natural,\n\
         \x20   shared: Invariant(name, .Atomic, level), held: Token,\n\
         \x20   key: Opened(name, .Atomic, thread, bound), low: Mask(thread, level))\n\
         \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
         \x20   (value = found, inside = after) = load(at = cell, inside = held);\n\
         \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
         \x20   (value = found, mask = back)\n\
         }};\n",
        binders(".Atomic")
    )
}

/// An `Opened` whose kind is a parameter is one of an `.Atomic` invariant
/// at some call, so the rule of `lang.md` 4.8 holds of it.
#[test]
fn an_opened_of_a_kind_that_is_a_parameter_follows_the_rule() {
    both_refuse(
        "read",
        &format!(
            "read = function (kind: Kind, {})\n\
             \x20   -> (value: u64, mask: Mask(thread, bound)) {{\n\
             \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
             \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
             \x20   (inside = after) = store(at = cell, value = found, inside = read);\n\
             \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
             \x20   (value = found, mask = back)\n\
             }};\n",
            binders("kind")
        ),
    );
}

/// `pass` takes the `Opened` and gives one in its place, and the invariant
/// is open all along: no `close` stands between the two instructions.
#[test]
fn a_tracked_call_that_takes_an_opened_and_gives_one_keeps_the_count() {
    both_refuse(
        "read",
        &format!(
            "read = function ({}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
             \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
             \x20   (value = found, inside = read) = load(at = cell, inside = held);\n\
             \x20   (opened = again) = pass(opened = key);\n\
             \x20   (inside = after) = store(at = cell, value = found, inside = read);\n\
             \x20   (mask = back) = close(handle = shared, opened = again, inside = after, mask = low);\n\
             \x20   (value = found, mask = back)\n\
             }};\n",
            binders(".Atomic")
        ),
    );
}

/// A call that runs and gives an `Opened` ran its body while the invariant
/// was open, and leaves it open: `leave` ran a load, and the caller runs a
/// store before the `close`. Only a tracked function gives one.
#[test]
fn a_call_that_runs_and_gives_an_opened_is_refused() {
    both_refuse_the_call(
        "read",
        &format!(
            "{}read = function ({}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
             \x20   (value = found, inside = held, opened = key, mask = low)\n\
             \x20       = leave(cell, shared = shared, top = top);\n\
             \x20   (inside = after) = store(at = cell, value = found, inside = held);\n\
             \x20   (mask = back) = close(handle = shared, opened = key, inside = after, mask = low);\n\
             \x20   (value = found, mask = back)\n\
             }};\n",
            leave_and_finish(),
            binders(".Atomic")
        ),
    );
}

/// A call that runs and takes an `Opened` runs its body while the invariant
/// is open: the caller runs a load, and `finish` runs another before its
/// `close`. Only a tracked function takes one.
#[test]
fn a_call_that_runs_and_takes_an_opened_is_refused() {
    both_refuse_the_call(
        "read",
        &format!(
            "{}read = function ({}) -> (value: u64, mask: Mask(thread, bound)) {{\n\
             \x20   (inside = held, opened = key, mask = low) = open(handle = shared, mask = top);\n\
             \x20   (value = first, inside = read) = load(at = cell, inside = held);\n\
             \x20   (value = found, mask = back)\n\
             \x20       = finish(cell, shared = shared, held = read, key = key, low = low);\n\
             \x20   (value = found, mask = back)\n\
             }};\n",
            leave_and_finish(),
            binders(".Atomic")
        ),
    );
}

/// A list literal is no instruction and stands while the invariant is open
/// (`lang.md` 4.8).
#[test]
fn a_list_literal_stands_while_an_invariant_is_open() {
    both_accept(&around(
        ".Atomic",
        "\x20   pair: Array(u64, .Successor(.Successor(.Zero))) = [cell, cell];\n\
         \x20   (value = found, inside = after) = load(at = cell, inside = held);\n",
    ));
}
