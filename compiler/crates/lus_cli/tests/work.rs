//! How much work the checking of one definition takes, counted in the calls
//! the checker evaluates: the count LUS9002 limits (`lang.md` section 8).
//! One program gives one count on every machine, so a bound on it says that
//! the work grows as the definition does, where a bound on the time would
//! say how busy the machine was.
//!
//! Each program is checked from its source over the real `std/`.

use std::path::Path;

use lus_elab::{DiskFiles, Files, ReadError, collect, load};
use lus_testkit::{repo_root, with_big_stack};

mod support;

/// The path the program of a test is read at.
const MAIN: &str = "main.lus";

/// The files of the disk, and one program that is not on it.
struct WithMain {
    text: String,
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match path == MAIN {
            true => Ok(self.text.clone()),
            false => DiskFiles.read(path),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        match path == MAIN {
            true => Some(MAIN.to_string()),
            false => DiskFiles.identity(path),
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// What checking one program left: the code of each error of the
/// elaborator, and the most calls one definition of the run took.
struct Checked {
    codes: Vec<String>,
    work: u64,
}

/// Elaborates one program over `std/`.
fn check(text: &str) -> Checked {
    let files = WithMain {
        text: text.to_string(),
    };
    let std = repo_root().join("std");
    with_big_stack(move || {
        let roots = vec![("std".to_string(), path_text(&std))];
        let inputs = vec![MAIN.to_string()];
        let mut session = load(&files, &roots, &inputs);
        collect(&mut session);
        let phase_one: Vec<String> = session
            .diagnostics()
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
        let run = lus_elab::elaborate(&session);
        Checked {
            codes: run
                .diagnostics()
                .iter()
                .map(|diag| diag.code.to_string())
                .collect(),
            work: run.ctx().most_work(),
        }
    })
}

fn path_text(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

/// A function of `count` statements of one shape: a call on its input is
/// compared, and one branch of the `match` writes a line. The input keeps
/// the call from being a closed computation (`lang.md` 2.15).
fn compared(count: usize) -> String {
    let mut text = String::from(
        "(Event, Host, puts) = std.effects;\n\
         id = function (x: u64) -> u64 { x };\n\
         compare = function (done: List(Event), host: Host(done), n: u64) -> (host: Host(append(_, done))) {\n",
    );
    for _ in 0..count {
        text.push_str("    match id(x = n) == 0 { .Yes { } .No { puts(text = \"wrong\"); } };\n");
    }
    text.push_str("};\n");
    text
}

/// The most calls each statement of [`compared`] may take, at twenty, forty,
/// one hundred and sixty and three hundred and twenty statements. They take
/// about 2,040, 1,310, 1,430 and 1,590. At twenty the most work is no more
/// that of `main`: a definition of the library it imports takes about
/// 38,600 calls, with the proofs of the lengths of the lists it gives for
/// arrays (`lang.md` 2.10), the families of its casts closed over what
/// they would capture (3.4), and its proofs bound in a block held under
/// their declared types (section 3).
///
/// Each statement asks for the token of `host` again, and for the access to
/// its literal. What is read of a local is kept with the local: the tokens
/// under it (`lang.md` 4.6), whether it is a hypothesis and whether a field
/// of it is one (`lang.md` 3.1). The block is read once for what is closed
/// (`lang.md` 2.15). Reading the scope again for each request, each goal
/// and each binding took 20,100 calls for each of three hundred and twenty
/// statements.
///
/// What still grows is one call for each access in scope at each request
/// for an access that no candidate answers: where the address of each
/// stands in its array is read again.
const CALLS_PER_COMPARISON: [(usize, u64); 4] =
    [(20, 2_100), (40, 1_400), (160, 1_550), (320, 1_750)];

/// Statements that each end in a `match` are checked one after the other,
/// and not once for each path through the ones before: a check that read
/// every path through the statements would pass any bound.
/// Each statement of a function of `count` statements is checked once,
/// whatever the branches before it.
fn checked_once_whatever_the_branches_before_it((count, most): (usize, u64)) {
    let run = check(&compared(count));
    assert_eq!(run.codes, Vec::<String>::new(), "{count} statements");
    let each = run.work / u64::try_from(count).unwrap_or(1);
    assert!(
        each <= most,
        "{count} statements took {} calls, {each} for each",
        run.work
    );
}

/// A function of `count` statements with a hole at each: every statement
/// asks the checker for one more bound of the same number.
fn decided(count: usize) -> String {
    let mut text =
        String::from("steps = function (start: u64, small: natural(start) < 1000) -> u64 {\n");
    for at in 1..=count {
        text.push_str(&format!("    p{at}: natural(start) < {} = _;\n", 1000 + at));
    }
    text.push_str("    start\n};\n");
    text
}

/// The most calls each statement of [`decided`] may take, at twenty, forty,
/// one hundred and sixty and three hundred and twenty statements. One
/// hundred and sixty and three hundred and twenty take about 105 each;
/// twenty and forty take less than the definition of the library that takes
/// the most, which is what the count of a run is.
///
/// A decided hole holds the hypotheses its certificate names and the locals
/// they mention (`lang.md` section 3), so what is stored for a statement
/// does not grow with the function. A hole is decided under every
/// hypothesis in scope (`lang.md` 3.1), and what it reads of one is read
/// once along the body: its proof and its type under the binders of the
/// hole are kept with the local it is, and by that local the text of its
/// type, whether it holds a read of a content, its proof written with what
/// its hole was decided to, and its reading as a problem of 3.1. So the
/// work of one statement does not grow with the scope. Writing the proof of
/// each hypothesis again for each hole took about three calls for each, and
/// three hundred and twenty statements took 580 calls each; reading all of
/// a hypothesis again took about eighteen, and 1,930 calls each.
const CALLS_PER_HOLE: [(usize, u64); 4] = [(20, 650), (40, 450), (160, 150), (320, 150)];

/// Three hundred and twenty statements with a hole at each check, and the
/// work of one statement does not grow with the hypotheses before it.
/// A hole of a function of `count` statements costs what it reads, and not
/// what the scope holds.
fn costs_what_it_reads_and_not_what_the_scope_holds((count, most): (usize, u64)) {
    let run = check(&decided(count));
    assert_eq!(run.codes, Vec::<String>::new(), "{count} statements");
    let each = run.work / u64::try_from(count).unwrap_or(1);
    assert!(
        each <= most,
        "{count} statements took {} calls, {each} for each",
        run.work
    );
}

/// A function of `count` statements that each bind a fact and ask for one
/// more bound of `start`. A `natural_product` of two terms that are not literals is an
/// atom of its own (`lang.md` 3.1), so the fact of a statement shares no
/// atom with the goal of any hole, nor with the fact of another statement.
fn apart(count: usize) -> String {
    let mut text =
        String::from("steps = function (start: u64, small: natural(start) < 1000) -> u64 {\n");
    for at in 1..=count {
        text.push_str(&format!(
            "    q{at} = zero_is_at_most_every_natural(n = start * {{ start + {at} }});\n"
        ));
        text.push_str(&format!("    p{at}: natural(start) < {} = _;\n", 1000 + at));
    }
    text.push_str("    start\n};\n");
    text
}

/// The most calls each statement of [`apart`] may take, at one hundred and
/// sixty and three hundred and twenty statements. Both take about 260.
///
/// A hole reads every hypothesis in scope (`lang.md` 3.1), and what it
/// reads of one is kept with its local: the hypothesis as the hole writes
/// it, its proof written with every solution, and its reading as a problem
/// of 3.1. Reading the value of each local and writing its proof again for
/// each hole took about three calls for each, and three hundred and twenty
/// statements took 1,050 calls each. Reading each type again as a problem
/// counts no call, but it compared every atom with every other at each
/// hole, and the same statements took two minutes where they take seconds.
const CALLS_PER_HOLE_APART: [(usize, u64); 2] = [(160, 300), (320, 300)];

/// The facts in scope that share no atom with the goal of a hole add
/// nothing to the work of each hole: they are read once along the body.
/// A hole of a function of `count` statements costs nothing for the facts
/// that share no atom with its goal.
fn costs_nothing_for_the_facts_that_share_no_atom_with_its_goal((count, most): (usize, u64)) {
    let run = check(&apart(count));
    assert_eq!(run.codes, Vec::<String>::new(), "{count} statements");
    let each = run.work / u64::try_from(count).unwrap_or(1);
    assert!(
        each <= most,
        "{count} statements took {} calls, {each} for each",
        run.work
    );
}

/// `ArrayList` and `grow` of `std/array_list.lus`: a record behind an address, the facts
/// of five lemmas about its content in scope, and two branches that each
/// store through two fields and mend the record.
const GROW: &str = r#"
memory = std.memory;
(Pointer, Access, Allocator) = std.memory;

public ArrayList = type (T: linear Type, items: List(T), A: Allocator = memory.malloc, instance: A.Instance = A.home(.Unit)) {
    ArrayList(
        count: u64,
        capacity: u64,
        buffer: Pointer(Array(T, capacity)),
        length_ok: count == length(items),
        capacity_ok: natural(count) <= natural(capacity),
        buffer_access: Access(buffer, append(contents(items), [.Uninitialized; truncated_difference(capacity, count)])),
        allocation: A.Owned(instance, buffer, 1),
    ),
};

public grow = function (
    T: linear Type,
    A: constant Allocator,
    instance: A.Instance,
    state: A.State(instance),
    vector: Pointer(ArrayList(T = T, A = A, instance = instance)),
    held: ghost ArrayList(T = T, A = A, instance = instance),
    access: Access(vector, held),
    fits: A.Fits(T),
) -> (
    state,
    after: ghost ArrayList(held.items, A = A, instance = instance),
    access: Access(vector, after),
    room: Maybe(natural(after.count) < natural(after.capacity)),
) {
    count = vector.count;
    capacity = vector.capacity;
    .No = count < capacity else {
        .Yes { (state, room = .Yes) }
    };
    .Ok(value = (sum = double)) = checked_sum(a = capacity, b = capacity) else {
        .Error { (state, room = .No) }
    };
    bigger = double + 1;
    cells = append(contents(held.items), [.Uninitialized; truncated_difference(capacity, count)]);
    nothing_dropped = drop_past_end_is_empty(cells, .Uninitialized, _, n = bigger);
    all_kept = take_past_end_is_whole_list(_, list = cells, n = bigger);
    regrouped = append_is_associative(
        contents(held.items),
        [.Uninitialized; truncated_difference(capacity, count)],
        [.Uninitialized; truncated_difference(bigger, capacity)],
    );
    joined = replicate_splits_at_any_point(
        .Uninitialized,
        _,
        T = Content(T),
        count = truncated_difference(bigger, count),
        first = truncated_difference(capacity, count),
    );
    buffer = vector.buffer;
    (state = resized, made = moved) = A.resize(state, at = buffer, count = bigger, instance = instance, fits = fits);
    match moved {
        .Ok(value = (to)) {
            mutable vector.capacity = bigger;
            mutable vector.buffer = to;
            (state = resized, room = .Yes)
        }
        .Error(reason = old) {
            (state = given, made = got) = A.allocate_array(state = resized, count = bigger, T = T, instance = instance, fits = fits);
            .Some(value = (at = fresh)) = got else {
                .None { (state = given, room = .No) }
            };
            fresh_front = take_of_replicate_is_shorter_replicate(.Uninitialized, _, T = Content(T), m = capacity, n = bigger);
            fresh_back = drop_of_replicate_is_shorter_replicate(capacity, bigger, .Uninitialized, T = Content(T));
            (piece = front, same = front_at) = memory.slice(at = fresh, from = 0, count = capacity);
            memory.move_array(count = capacity, source = buffer, target = front);
            (state = taken) = A.deallocate_array(state = given, at = buffer, instance = instance);
            mutable vector.capacity = bigger;
            mutable vector.buffer = fresh;
            (state = taken, room = .Yes)
        }
    }
};
"#;

/// The most calls `grow` may take. It takes about 2,900,000, with the proofs
/// of the lengths of the lists it gives for arrays (`lang.md` 2.10), and
/// LUS9002 stops a definition at 10,000,000.
const GROW_WORK: u64 = 3_300_000;

/// Every request of `grow` for an access is answered in the scope of some
/// thirty facts, under branches that defined names. What a goal reads of
/// that scope is read once for the goal, and not once for each pair of
/// numbers it compares: the definition stays far from the limit of
/// LUS9002.
fn a_definition_with_many_facts_in_scope_stays_within_the_work_of_one() {
    let grow = check(GROW);
    assert!(
        !grow.codes.iter().any(|code| code == "LUS9002"),
        "{:?}",
        grow.codes
    );
    assert!(grow.work <= GROW_WORK, "`grow` took {} calls", grow.work);
}

/// A function that reads an element of a constant `count` times, at an
/// index it is given. Each read is answered through the `Frozen` of the
/// constant, and its step of `lang.md` 3.1 is a decided proof
/// (`lang.md` 2.15 and 4.6).
fn read_again(count: usize) -> String {
    let mut text = String::from(
        "table: Array(u64, 2) = [0, 1];\n\
         read = function (i: u64, below: natural(i) < 2) -> u64 {\n",
    );
    for read in 0..count {
        text.push_str(&format!("    a{read} = table[i];\n"));
    }
    text.push_str("    a0\n};\n");
    text
}

/// The most calls [`read_again`] may take at five, ten and twenty reads.
/// They take about 39,000, 190,000 and 1,157,000: each hole still reads its
/// whole scope, and the fact of each read names the constant (`lang.md`
/// 2.10), so a hole compares its goal with the fact of every read before
/// it. A decided step that stood applied to every local in scope made each
/// read hold the ones before it, and the work doubled with each read: six
/// reads took 2,700,000 calls.
const CALLS_OF_READS: [(usize, u64); 3] = [(5, 65_000), (10, 245_000), (20, 1_250_000)];

/// A decided proof is closed over the locals it names and no other
/// (`lang.md` 3.1), so a later goal that holds it reads only those.
/// `count` reads of a constant do not hold the reads before them.
fn do_not_hold_the_reads_before_them((count, most): (usize, u64)) {
    let checked = check(&read_again(count));
    assert_eq!(checked.codes, Vec::<String>::new(), "{count} reads");
    assert!(
        checked.work <= most,
        "{count} reads took {} calls",
        checked.work
    );
}

/// Each size of a table, under its count.
fn sizes(table: &[(usize, u64)]) -> Vec<(String, (usize, u64))> {
    table
        .iter()
        .map(|&(count, most)| (count.to_string(), (count, most)))
        .collect()
}

/// One test for each size of a program, named `<check>::<count>`, beside the
/// tests of their own.
fn main() {
    let mut trials = vec![support::plain(
        "a_definition_with_many_facts_in_scope_stays_within_the_work_of_one",
        a_definition_with_many_facts_in_scope_stays_within_the_work_of_one,
    )];
    trials.extend(support::each(
        "a_statement_is_checked_once_whatever_the_branches_before_it",
        sizes(&CALLS_PER_COMPARISON),
        checked_once_whatever_the_branches_before_it,
    ));
    trials.extend(support::each(
        "a_hole_costs_what_it_reads_and_not_what_the_scope_holds",
        sizes(&CALLS_PER_HOLE),
        costs_what_it_reads_and_not_what_the_scope_holds,
    ));
    trials.extend(support::each(
        "a_hole_costs_nothing_for_the_facts_that_share_no_atom_with_its_goal",
        sizes(&CALLS_PER_HOLE_APART),
        costs_nothing_for_the_facts_that_share_no_atom_with_its_goal,
    ));
    trials.extend(support::each(
        "reads_of_a_constant_do_not_hold_the_reads_before_them",
        sizes(&CALLS_OF_READS),
        do_not_hold_the_reads_before_them,
    ));
    support::run(trials)
}
