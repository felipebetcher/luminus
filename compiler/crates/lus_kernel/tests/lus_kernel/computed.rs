//! A constant that a function the checker runs computed (`lang.md` 2.15):
//! the kernel computes the term again, with cells of its own, and compares
//! what it finds with the value form the constant carries. Each program is
//! checked with the library of the repository, and the kernel is asked
//! about the core the checker wrote.

use lus_core::check::CheckInfo;
use lus_core::eval::Cx;
use lus_core::ids::{GlobalId, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::Term;
use lus_core::value::Env;
use lus_kernel::strict::{self, Outcome};
use lus_kernel::typing::{Context, type_of};
use lus_kernel::{Kernel, Refusal, Why};

/// Whether a name is that of the value of a some-type.
type SomeValue<'a> = dyn Fn(lus_core::ids::Name) -> bool + 'a;

/// Checks the file `main.lus` holding `text` with the library of the
/// repository, with no error, and gives `ask` the core of it, the globals
/// the run declares, and those `main.lus` declares.
fn checked<T: Send>(
    name: &str,
    text: &str,
    ask: impl FnOnce(&TermStore, &Signature, &CheckInfo, &[GlobalId], &[GlobalId], &SomeValue) -> T
    + Send,
) -> T {
    checked_past(name, text, &[], ask)
}

/// [`checked`], where the elaborator or the passes over the core may
/// report the codes `past` and still write the core asked of.
fn checked_past<T: Send>(
    name: &str,
    text: &str,
    past: &[&str],
    ask: impl FnOnce(&TermStore, &Signature, &CheckInfo, &[GlobalId], &[GlobalId], &SomeValue) -> T
    + Send,
) -> T {
    elaborated(name, text, past, |cx, info, globals, own, some_value| {
        ask(cx.store(), cx.signature(), info, globals, own, some_value)
    })
}

/// [`checked_past`], giving `ask` the context of the core the checker wrote.
fn elaborated<T: Send>(
    name: &str,
    text: &str,
    past: &[&str],
    ask: impl FnOnce(&Cx, &CheckInfo, &[GlobalId], &[GlobalId], &SomeValue) -> T + Send,
) -> T {
    use lus_elab::{DiskFiles, collect, load};
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-computed-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    let file = dir.join("main.lus");
    if let Err(error) = std::fs::write(&file, text) {
        panic!("cannot write {}: {error}", file.display());
    }
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![dir.to_string_lossy().into_owned()];
    let answer = lus_testkit::with_big_stack(|| {
        let mut session = load(&DiskFiles, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let reported: Vec<_> = run
            .diagnostics()
            .iter()
            .chain(passes.iter())
            .filter(|diag| !past.contains(&diag.code.to_string().as_str()))
            .collect();
        assert!(reported.is_empty(), "{reported:?}");
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| session.path_of(declared.module).ends_with("main.lus"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| ctx.text_of(name) == "self";
        ask(ctx.cx(), run.check_info(), &globals, &own, &some_value)
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// What the kernel says of the definitions of the program. The library is
/// checked on its own, so what the kernel says of it is left out here.
fn through_the_kernel(name: &str, text: &str) -> Result<(), Vec<Refusal>> {
    checked(
        name,
        text,
        |store, signature, info, globals, own, some_value| {
            // No `main` is written in these programs.
            let answer =
                lus_kernel::check_program(store, signature, info, globals, some_value, &[]);
            let refused: Vec<Refusal> = answer
                .err()
                .unwrap_or_default()
                .into_iter()
                .filter(|refusal| own.contains(&refusal.global))
                .collect();
            if refused.is_empty() {
                Ok(())
            } else {
                Err(refused)
            }
        },
    )
}

/// Every `const` of the core, as the term written and its value form, in
/// the order the checker wrote them.
fn constants(store: &TermStore) -> Vec<(TermId, TermId)> {
    (0..store.term_count())
        .filter_map(|at| match store.term(TermId::new(at)) {
            Some(Term::Const(written, form)) => Some((written, form)),
            _ => None,
        })
        .collect()
}

/// The powers of two from 1 to 128, written into an array in a loop.
const POWERS: &str = "(Access) = std.memory;

powers = function () -> const Array(u64, 8) {
    cells: Array(u64, 8) = [0; 8];
    done: (items: ghost Array(u64, 8), filled: Filled(items), access: Access(cells.ref, items)) = loop (
        i: u64 = 0,
        items: ghost Array(u64, 8) = [0; 8],
        filled: Filled(items) = _,
        access: Access(cells.ref, items),
    ) {
        .Yes = i < 8 else {
            .No { }
        };
        (result = bit) = shift_left(a = 1, b = i);
        mut cells[i] = bit;
        self(i = i + 1)
    };
    cells
};
";

#[test]
fn a_function_that_fills_an_array_in_a_loop_is_computed_again() {
    let text = format!("{POWERS}\ntable = powers();\n");
    assert_eq!(through_the_kernel("fills", &text), Ok(()));
}

/// A key given an array literal whose length only 3.1 decides: the term
/// carries the `cast` that proves it, and the value form is the literal,
/// read by its items (`lang.md` 2.15, 3.4).
#[test]
fn a_literal_given_to_a_key_at_a_length_only_arithmetic_decides_is_a_value_form() {
    let text = "(Ref) = std.memory;

pick = function (n: Nat, table: const Array(u32, n), at: u64, in_range: Lt(nat(at), n)) -> u32 {
    table[at]
};

use_it = function (n: Nat, two: Eq(n, 2), x: u32) -> u32 {
    xor(a = x, b = pick(at = 1, n = n, table = [5, 6])).result
};
";
    assert_eq!(through_the_kernel("key_length", text), Ok(()));
}

/// The same at two levels: the literal of each row fits `Array(u32, n)` by
/// its length, and the value form is the bare literal, with no cast of a row
/// in it (`lang.md` 2.10, 2.15).
#[test]
fn a_nested_literal_given_to_a_key_at_a_length_only_arithmetic_decides_is_a_value_form() {
    let text = "(Ref) = std.memory;

pick = function (n: Nat, table: const Array(Array(u32, n), 2), at: u64, in_range: Lt(nat(at), n)) -> u32 {
    table[1][at]
};

use_it = function (n: Nat, two: Eq(n, 2), x: u32) -> u32 {
    xor(a = x, b = pick(at = 1, n = n, table = [[1, 2], [3, 4]])).result
};
";
    assert_eq!(through_the_kernel("nested_key_length", text), Ok(()));
}

/// An address inside static memory is a value form a `const` gives
/// (`lang.md` 2.15): `.ref` of a constant, the address of an element at a
/// closed index inside it, and that of a field.
#[test]
fn the_address_of_a_constant_or_of_a_part_of_one_is_a_value_form() {
    let text = "(Ref) = std.memory;

Pair = type { Pair(left: u64, right: u64) };
pair: Pair = .Pair(left = 1, right = 2);
table: Array(u64, 2) = [1, 2];

whole = function () -> const Ref(Array(u64, 2)) { table.ref };
second = function () -> const Ref(u64) { table[1].ref };
right = function () -> const Ref(u64) { pair.right.ref };

a = whole();
b = second();
c = right();
";
    assert_eq!(through_the_kernel("addresses", text), Ok(()));
}

#[test]
fn a_read_after_a_write_at_an_index_gives_what_was_written() {
    let text = "(Ref) = std.memory;

total = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    first = cells[0];
    mut cells[1] = 8;
    second = cells[1];
    xor(a = first, b = second).result
};

sum = total();
";
    assert_eq!(through_the_kernel("reads", text), Ok(()));
}

#[test]
fn a_write_at_an_index_of_an_array_moved_out_is_computed_again() {
    // The array moved out is `.Uninit`, and a write at an index reads it as
    // `[.Uninit; 3]` (`lang.md` 2.10).
    let text = "memory = std.memory;

refill = function () -> const u64 {
    cells: Array(u64, 3) = [1, 2, 3];
    memory.move_out(at = cells.ref);
    memory.write_at(at = cells.ref, i = 0, value = 7);
    memory.write_at(at = cells.ref, i = 1, value = 8);
    mut cells[2] = 9;
    xor(a = xor(a = cells[0], b = cells[1]).result, b = cells[2]).result
};

mixed = refill();
";
    assert_eq!(through_the_kernel("refill", text), Ok(()));
}

#[test]
fn a_local_with_an_address_is_written_whole_and_read() {
    let text = "bump = function (n: const u64) -> const u64 {
    cell: u64 = n;
    mut cell = xor(a = cell, b = 1).result;
    cell
};

next = bump(n = 6);
";
    assert_eq!(through_the_kernel("whole", text), Ok(()));
}

#[test]
fn a_function_the_checker_runs_that_calls_another_is_computed_again() {
    let text = "half = function (n: const u64) -> const u64 { n / 2 };
quarter = function (n: const u64) -> const u64 {
    once = half(n);
    half(n = once)
};

three = quarter(n = 12);
";
    assert_eq!(through_the_kernel("calls", text), Ok(()));
}

/// Two tables that differ in one cell.
fn two_tables() -> String {
    format!(
        "{POWERS}
others = function () -> const Array(u64, 8) {{
    cells: Array(u64, 8) = [1, 2, 4, 8, 16, 32, 64, 129];
    cells
}};

table = powers();
other = others();
"
    )
}

#[test]
fn a_stored_value_that_differs_from_what_is_computed_does_not_agree() {
    let answers = checked(
        "differs",
        &two_tables(),
        |store, signature, info, _, _, _| {
            let mut kernel = Kernel::new(store, signature, info);
            let cx = Context::new();
            let found = constants(store);
            let [(powers, table), (others, other)] = found.as_slice() else {
                panic!("two constants are expected: {found:?}");
            };
            let ty = type_of(&mut kernel, &cx, *powers).map_err(|refusal| refusal.why)?;
            let mut agree = |term: TermId, form: TermId| {
                strict::agrees(&mut kernel, &cx, term, form, &ty).map_err(|refusal| refusal.why)
            };
            Ok::<_, Why>([
                agree(*powers, *table)?,
                agree(*others, *other)?,
                agree(*powers, *other)?,
                agree(*others, *table)?,
            ])
        },
    );
    assert_eq!(answers, Ok([true, true, false, false]));
}

#[test]
fn a_run_past_its_steps_is_cut_short_and_one_within_them_ends() {
    let text = format!("{POWERS}\ntable = powers();\n");
    let answers = checked("limit", &text, |store, signature, info, _, _, _| {
        let mut kernel = Kernel::new(store, signature, info);
        let cx = Context::new();
        let found = constants(store);
        let [(powers, _)] = found.as_slice() else {
            panic!("one constant is expected: {found:?}");
        };
        let ty = type_of(&mut kernel, &cx, *powers).map_err(|refusal| refusal.why)?;
        let mut run = |limit: u64| {
            strict::normalize_within(&mut kernel, &cx, *powers, &ty, limit)
                .map(|outcome| matches!(outcome, Outcome::Value(_)))
                .map_err(|refusal| refusal.why)
        };
        Ok::<_, Why>([run(40), run(100_000)])
    });
    assert_eq!(answers, Ok([Err(Why::Limit), Ok(true)]));
}

/// Constants whose steps are of every kind: arrays built, read and written
/// whole, at every depth, an element that is an array read and written, the
/// cells of arrays moved by `move_array`, the cell of a local made and ended,
/// a call of a tracked function and a field of what it gives, a write over a
/// full cell, and the heap of the checker opened and closed.
const COUNTED: &str = "(Ref) = std.memory;
memory = std.memory;

rows = function () -> const Array(Array(u64, 2), 3) {
    cells: Array(Array(u64, 2), 3) = [[0; 2]; 3];
    mut cells[1] = [8, 9];
    cells
};

row = function () -> const Array(u64, 2) {
    cells: Array(Array(u64, 2), 3) = [[1, 2], [3, 4], [5, 6]];
    cells[1]
};

through = function () -> const u64 {
    x: u64 = 5;
    at = x.ref;
    mut at.deref = 6;
    at.deref
};

moved = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = (at = from)) = memory.allocate_array(count = 2, T = Array(u64, 2)).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    .Some(value = (at = to)) = memory.allocate_array(count = 2, T = Array(u64, 2)).made else {
        .None { memory.deallocate_array(at = from); memory.close_checker_heap(); 0 }
    };
    mut from[0] = [1, 2];
    mut from[1] = [3, 4];
    memory.move_array(count = 2, source = from, target = to);
    first = to[0];
    second = to[1];
    memory.deallocate_array(at = from);
    memory.deallocate_array(at = to);
    memory.close_checker_heap();
    xor(a = first[0], b = second[1]).result
};

all_rows = rows();
one_row = row();
moves = moved();
read_back = through();
closes: u64 = const {
    heap = memory.checker_heap();
    memory.close_checker_heap(heap = heap);
    7
};
";

#[test]
fn the_kernel_counts_the_steps_the_checker_counted() {
    // Both evaluators run a `const` within the one limit of `lang.md` 2.15,
    // so they count the same steps: what the checker computed within its
    // steps the kernel computes within as many, and not within one fewer.
    let text = format!("{COUNTED}{POWERS}\ntable = powers();\n");
    let answers = elaborated("steps", &text, &[], |cx, info, _, _, some| {
        let mut kernel = Kernel::new(cx.store(), cx.signature(), info);
        kernel.some_value = some;
        let kcx = Context::new();
        let mut answers = Vec::new();
        for (term, _) in constants(cx.store()) {
            let never = |_| false;
            let env = Env::empty();
            let scope = lus_core::strict::Scope {
                env: &env,
                types: &[],
                may_not_end: &never,
                limit: lus_core::strict::STEP_LIMIT,
            };
            let steps = match lus_core::strict::evaluate(cx, &scope, term) {
                Ok((_, steps)) => steps,
                Err(stop) => panic!("the checker did not compute {term:?}: {stop:?}"),
            };
            let ty = match type_of(&mut kernel, &kcx, term) {
                Ok(ty) => ty,
                Err(refusal) => panic!("{term:?} has no type: {:?}", refusal.why),
            };
            let mut run = |limit: u64| {
                strict::normalize_within(&mut kernel, &kcx, term, &ty, limit)
                    .map(|outcome| matches!(outcome, Outcome::Value(_)))
                    .map_err(|refusal| refusal.why)
            };
            answers.push((steps, run(steps), run(steps - 1)));
        }
        answers
    });
    assert_eq!(answers.len(), 6, "{answers:?}");
    for (steps, within, short) in answers {
        assert_eq!(
            (within, short),
            (Ok(true), Err(Why::Limit)),
            "{steps} steps"
        );
    }
}

// ---- the checker's memory, places inside a cell ------------------------------------

#[test]
fn the_address_of_a_field_reads_and_writes_that_field() {
    let text = "(Ref) = std.memory;
Point = type { Point(x: u64, y: u64) };

sum = function () -> const u64 {
    p: Point = .Point(x = 1, y = 2);
    at = p.ref;
    mut at.x = 5;
    first = at.x;
    second = at.y;
    xor(a = first, b = second).result
};

s = sum();
";
    assert_eq!(through_the_kernel("field", text), Ok(()));
}

#[test]
fn a_record_is_built_field_by_field_in_a_cell_of_the_checker() {
    let text = "memory = std.memory;
Header = type { Header(length: u64, kind: u64) };

build = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = (at)) = memory.allocate(T = Header).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    mut at.length = 4;
    mut at.kind = 3;
    header = at.deref;
    memory.deallocate(at);
    memory.close_checker_heap();
    xor(a = header.length, b = header.kind).result
};

s = build();
";
    assert_eq!(through_the_kernel("record", text), Ok(()));
}

#[test]
fn the_address_index_gives_reads_and_writes_that_element() {
    let text = "(Ref) = std.memory;

pick = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    at = cells[2].ref;
    mut at.deref = 9;
    xor(a = cells[2], b = cells[1]).result
};

s = pick();
";
    assert_eq!(through_the_kernel("index", text), Ok(()));
}

#[test]
fn the_address_slice_gives_is_a_range_of_the_array() {
    let text = "(Ref) = std.memory;
memory = std.memory;

pick = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    (piece) = memory.slice(at = cells.ref, from = 1, count = 2);
    mut piece[0] = 8;
    xor(a = piece[1], b = cells[1]).result
};

s = pick();
";
    assert_eq!(through_the_kernel("slice", text), Ok(()));
}

#[test]
fn a_cell_of_the_heap_is_allocated_and_freed_in_the_checker() {
    let text = "memory = std.memory;

boxed = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = (at)) = memory.allocate(T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    mut at.deref = 7;
    got = at.deref;
    memory.deallocate(at);
    memory.close_checker_heap();
    got
};

s = boxed();
";
    assert_eq!(through_the_kernel("heap", text), Ok(()));
}

#[test]
fn move_array_moves_the_cells_of_one_array_of_the_heap_into_another() {
    let text = "(Ref) = std.memory;
memory = std.memory;

moved = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = (at = from)) = memory.allocate_array(count = 2, T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    .Some(value = (at = to)) = memory.allocate_array(count = 2, T = u64).made else {
        .None { memory.deallocate_array(at = from); memory.close_checker_heap(); 0 }
    };
    mut from[0] = 5;
    mut from[1] = 6;
    memory.move_array(count = 2, source = from, target = to);
    first = to[0];
    second = to[1];
    memory.deallocate_array(at = from);
    memory.deallocate_array(at = to);
    memory.close_checker_heap();
    xor(a = first, b = second).result
};

s = moved();
";
    assert_eq!(through_the_kernel("moved", text), Ok(()));
}

#[test]
fn a_vec_grows_and_is_read_in_the_checker() {
    let text = "memory = std.memory;
vec = std.vec;

sum = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = numbers) = vec.new(cap = 1, T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    .Yes = vec.grow(vector = numbers.ref).room else {
        .No { vec.deallocate(vector = numbers); memory.close_checker_heap(); 0 }
    };
    vec.push(vector = numbers.ref, item = 7);
    .Yes = vec.grow(vector = numbers.ref).room else {
        .No {
            vec.clear(vector = numbers.ref);
            vec.deallocate(vector = numbers);
            memory.close_checker_heap();
            0
        }
    };
    vec.push(vector = numbers.ref, item = 8);
    (got = first) = vec.get(vector = numbers.ref, index = 0);
    (got = second) = vec.get(vector = numbers.ref, index = 1);
    vec.clear(vector = numbers.ref);
    vec.deallocate(vector = numbers);
    memory.close_checker_heap();
    xor(a = first, b = second).result
};

s = sum();
";
    assert_eq!(through_the_kernel("vec", text), Ok(()));
}

#[test]
fn alloca_is_computed_in_the_checker() {
    // `lang.md` 2.15: `alloca` makes an array in the checker's memory. The
    // checker reads the `}` of an `alloca` apart from its run and reports
    // what it ends there; the constant it computed is asked of the strict
    // evaluator all the same.
    let text = "(Ref) = std.memory;
memory = std.memory;

stack = function () -> const u64 {
    (at) = memory.alloca(count = 4, T = u64);
    mut at[0] = 3;
    at[0]
};

s = stack();
";
    let agreed = checked_past(
        "alloca",
        text,
        &["LUS4001"],
        |store, signature, info, _, _, some| {
            let mut kernel = Kernel::new(store, signature, info);
            kernel.some_value = some;
            let cx = Context::new();
            let found = constants(store);
            let [(term, form)] = found.as_slice() else {
                panic!("one constant is expected: {found:?}");
            };
            let ty = type_of(&mut kernel, &cx, *form).map_err(|refusal| refusal.why)?;
            strict::agrees(&mut kernel, &cx, *term, *form, &ty).map_err(|refusal| refusal.why)
        },
    );
    assert_eq!(agreed, Ok(true));
}
