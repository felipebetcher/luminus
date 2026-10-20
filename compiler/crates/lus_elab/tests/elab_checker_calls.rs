//! Calls of functions the checker runs, against the real library (`lang.md`
//! 2.15): a function whose result is `const U` runs in the checker with the
//! checker's memory, and its call stands for the value form it gives.

use lus_core::ids::TermId;
use lus_core::print::print_term;
use lus_core::term::Term;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};

/// The disk with one file that is not on it, so that the silent
/// `import prelude` finds `std/prelude.lus` and nothing of `std/` is
/// written to.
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

/// The errors of the checker in a source that stands in the library, and
/// each term the checker computed, with its value form, as they are written.
fn own(text: &str) -> (Vec<String>, Vec<(String, String)>) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/a_checker_call_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        let mut elaboration = top::elaborate(&session);
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        diagnostics.extend(passes::run(&mut elaboration));
        let file = session
            .modules()
            .iter()
            .find(|module| {
                session
                    .path_of(module.id)
                    .ends_with("a_checker_call_of_a_test.lus")
            })
            .map(|module| module.file);
        let errors = diagnostics
            .iter()
            .filter(|diagnostic| Some(diagnostic.loc.file) == file)
            .map(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.message))
            .collect();
        let ctx = elaboration.ctx();
        let store = ctx.cx().store();
        let names = |name| ctx.text_of(name);
        let show = |term| print_term(store, ctx.cx().signature(), &names, term);
        let mut computed = Vec::new();
        for at in 0..store.term_count() {
            if let Some(Term::Const(written, value)) = store.term(TermId::new(at)) {
                computed.push((show(written), show(value)));
            }
        }
        (errors, computed)
    })
}

/// The value form the checker computed for the term written `written`.
fn value_of(computed: &[(String, String)], written: &str) -> String {
    computed
        .iter()
        .find(|(term, _)| term == written)
        .map(|(_, value)| value.clone())
        .unwrap_or_else(|| panic!("nothing computed `{written}`: {computed:?}"))
}

/// A function that fills an array in the checker's memory and gives it.
const POWERS: &str = "(Access) = std.memory;

powers = function () -> const Array(u64, 8) {
    cells: Array(u64, 8) = [0; 8];
    done: (items: 0 Array(u64, 8), filled: Filled(items), access: Access(cells.ref, items)) = loop (
        i: u64 = 0,
        items: 0 Array(u64, 8) = [0; 8],
        filled: Filled(items) = _,
        access: Access(cells.ref, items),
    ) {
        .Yes = i < 8 else {
            .No { }
        };
        bit = 1 << i;
        mut cells[i] = bit;
        self(i = i + 1)
    };
    cells
};
";

#[test]
fn a_function_that_fills_an_array_in_a_loop_gives_the_array() {
    let (errors, computed) = own(&format!("{POWERS}\ntable = powers();\n"));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(
        value_of(&computed, "powers()"),
        "[1, 2, 4, 8, 16, 32, 64, 128]"
    );
}

#[test]
fn a_function_the_checker_runs_reads_what_it_wrote() {
    // An element is written over, and the read after it gives what was
    // written.
    let (errors, computed) = own("(Ref) = std.memory;

total = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    first = cells[0];
    mut cells[1] = 8;
    second = cells[1];
    first ^ second
};

sum = total();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "total()"), "9");
}

#[test]
fn a_function_the_checker_runs_writes_at_an_index_of_an_array_moved_out() {
    // The array moved out is `.Uninit`, which a write at an index reads as
    // `[.Uninit; 3]` (`lang.md` 2.10): each element is written in its cell.
    let (errors, computed) = own("memory = std.memory;

refill = function () -> const u64 {
    cells: Array(u64, 3) = [1, 2, 3];
    memory.move_out(at = cells.ref, full = .Full(_));
    memory.write_at(at = cells.ref, i = 0, value = 7);
    memory.write_at(at = cells.ref, i = 1, value = 8);
    mut cells[2] = 9;
    cells[0] ^ cells[1] ^ cells[2]
};

mixed = refill();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "refill()"), "6");
}

#[test]
fn a_function_the_checker_runs_calls_another() {
    let (errors, computed) = own("half = function (n: const u64) -> const u64 { n / 2 };
quarter = function (n: const u64) -> const u64 {
    once = half(n);
    half(n = once)
};

three = quarter(n = 12);
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "quarter(n = 12)"), "3");
    // The calls inside the body are part of what is run: nothing is
    // computed for them alone.
    assert_eq!(computed.len(), 1, "{computed:?}");
}

#[test]
fn a_binder_in_the_program_of_a_function_the_checker_runs_is_a_const() {
    let errors = own("half = function (n: u64) -> const u64 { n / 2 };\n").0;
    assert_eq!(
        errors,
        vec!["LUS2033: `half` runs in the checker: write `n: const u64`".to_string()]
    );
    // An erased binder is the checker's already.
    let errors = own("pick = function (n: Nat, m: const u64) -> const u64 { m };\n").0;
    assert_eq!(errors, Vec::<String>::new());
}

#[test]
fn a_call_the_checker_runs_in_a_loop_that_runs_is_refused() {
    let errors = own("half = function (n: const u64) -> const u64 { n / 2 };
pub run = function (count: u64) -> u64 {
    loop (i: u64 = 0, total: u64 = 0) {
        .Yes = i < count else {
            .No { total }
        };
        step = half(n = 12);
        self(i = i + 1, total = total ^ step)
    }
};
")
    .0;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with(
            "LUS2034: `half` runs in the checker, and this call stands in the body of a loop that runs"
        ),
        "{errors:?}"
    );
}

#[test]
fn a_call_the_checker_runs_that_reaches_an_extern_is_stuck_at_it() {
    let errors = own("extern mystery: function (n: u64) -> u64;
ask = function (n: const u64) -> const u64 { mystery(n) };

answer = ask(n = 4);
")
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS2029: this call runs in the checker, and it is stuck at `mystery`, an extern with no equation"
                .to_string()
        ]
    );
}

#[test]
fn a_call_the_checker_runs_is_cut_short_at_the_limit() {
    let errors = own("count = function () -> const u64 {
    loop (i: u64 = 0) {
        .Yes = i < 100000000 else {
            .No { i }
        };
        self(i = i + 1)
    }
};

many = count();
")
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS9005: the evaluation of this call, which the checker runs, was cut short at the limit of 10,000,000 steps"
                .to_string()
        ]
    );
}

#[test]
fn an_address_of_the_checkers_memory_does_not_leave_it() {
    let errors = own("(Ref) = std.memory;

leak = function () -> const Ref(u64) {
    cell: u64 = 0;
    cell.ref
};

address = leak();
")
    .0;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2035"), "{errors:?}");
}

#[test]
fn the_address_of_a_field_reads_and_writes_that_field() {
    let (errors, computed) = own("(Ref) = std.memory;
Point = type { Point(x: u64, y: u64) };

sum = function () -> const u64 {
    p: Point = .Point(x = 1, y = 2);
    at = p.ref;
    mut at.x = 5;
    first = at.x;
    second = at.y;
    first ^ second
};

s = sum();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "sum()"), "7");
}

#[test]
fn a_record_is_built_field_by_field_in_a_cell_of_the_checker() {
    // The cell is empty, so its access is cut into empty fields, and the
    // record is whole once both are written (`lang.md` 2.10).
    let (errors, computed) = own("memory = std.memory;
Header = type { Header(length: u64, kind: u64) };

build = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = (at)) = memory.alloc(T = Header).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    mut at.length = 4;
    mut at.kind = 3;
    header = at.deref;
    memory.free(at);
    memory.close_checker_heap();
    header.length ^ header.kind
};

s = build();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "build()"), "7");
}

#[test]
fn an_address_inside_a_cell_of_the_checker_does_not_leave_it() {
    for leak in ["cells[1].ref", "point.y.ref"] {
        let errors = own(&format!(
            "(Ref) = std.memory;
Point = type {{ Point(x: u64, y: u64) }};

leak = function () -> const Ref(u64) {{
    cells: Array(u64, 2) = [1, 2];
    point: Point = .Point(x = 1, y = 2);
    {leak}
}};

address = leak();
"
        ))
        .0;
        assert_eq!(errors.len(), 1, "{leak}: {errors:?}");
        assert!(errors[0].starts_with("LUS2035"), "{leak}: {errors:?}");
    }
}

#[test]
fn the_address_index_gives_reads_and_writes_that_element() {
    let (errors, computed) = own("(Ref) = std.memory;

pick = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    at = cells[2].ref;
    mut at.deref = 9;
    cells[2] ^ cells[1]
};

s = pick();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "pick()"), "11");
}

#[test]
fn the_address_slice_gives_is_a_range_of_the_array() {
    let (errors, computed) = own("(Ref) = std.memory;
memory = std.memory;

pick = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    (piece) = memory.slice(at = cells.ref, from = 1, count = 2);
    mut piece[0] = 8;
    piece[1] ^ cells[1]
};

s = pick();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "pick()"), "11");
}

#[test]
fn a_cell_of_the_heap_is_allocated_and_freed_in_the_checker() {
    let (errors, computed) = own("memory = std.memory;

boxed = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = (at)) = memory.alloc(T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    mut at.deref = 7;
    got = at.deref;
    memory.free(at);
    memory.close_checker_heap();
    got
};

s = boxed();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "boxed()"), "7");
}

#[test]
fn move_array_moves_the_cells_of_one_array_of_the_heap_into_another() {
    let (errors, computed) = own("(Ref) = std.memory;
memory = std.memory;

moved = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = (at = from)) = memory.alloc_array(count = 2, T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    .Some(value = (at = to)) = memory.alloc_array(count = 2, T = u64).made else {
        .None { memory.free_array(at = from); memory.close_checker_heap(); 0 }
    };
    mut from[0] = 5;
    mut from[1] = 6;
    memory.move_array(count = 2, source = from, target = to);
    first = to[0];
    second = to[1];
    memory.free_array(at = from);
    memory.free_array(at = to);
    memory.close_checker_heap();
    first ^ second
};

s = moved();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "moved()"), "3");
}

#[test]
fn a_vec_grows_and_is_read_in_the_checker() {
    // The second `grow` finds the block full and resizes it.
    let (errors, computed) = own("memory = std.memory;
vec = std.vec;

sum = function () -> const u64 {
    heap = memory.checker_heap();
    .Some(value = numbers) = vec.new(cap = 1, T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    .Yes = vec.grow(vector = numbers.ref).room else {
        .No { vec.free(vector = numbers); memory.close_checker_heap(); 0 }
    };
    vec.push(vector = numbers.ref, item = 7);
    .Yes = vec.grow(vector = numbers.ref).room else {
        .No {
            vec.clear(vector = numbers.ref);
            vec.free(vector = numbers);
            memory.close_checker_heap();
            0
        }
    };
    vec.push(vector = numbers.ref, item = 8);
    (got = first) = vec.get(vector = numbers.ref, index = 0);
    (got = second) = vec.get(vector = numbers.ref, index = 1);
    vec.clear(vector = numbers.ref);
    vec.free(vector = numbers);
    memory.close_checker_heap();
    first ^ second
};

s = sum();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "sum()"), "15");
}

#[test]
fn alloca_is_computed_in_the_checker() {
    // The cell of an `alloca` is the cell of a local of `Array(T, n)`,
    // empty, and written cell by cell (`lang.md` 4.2).
    let (errors, computed) = own("(Ref) = std.memory;
memory = std.memory;

stack = function () -> const u64 {
    (at) = memory.alloca(count = 4, T = u64);
    mut at[0] = 3;
    mut at[2] = 5;
    at[0] ^ at[2]
};

s = stack();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "stack()"), "6");
}

#[test]
fn the_cell_of_an_alloca_ends_at_the_end_of_its_block() {
    // Twenty turns each take an `alloca` of a million cells apart: past the
    // bound of the checker's memory, two to the twenty-fourth cells, if the
    // cell of a turn did not end at the `}` of its body.
    let (errors, computed) = own("(Ref) = std.memory;
memory = std.memory;

churn = function () -> const u64 {
    loop (i: u64 = 0, last: u64 = 0) {
        .Yes = i < 20 else {
            .No { last }
        };
        (at) = memory.alloca(count = 1000000, T = u64);
        mut at[7] = i;
        got = at[7];
        self(i = i + 1, last = got)
    }
};

s = churn();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "churn()"), "19");
}

/// A loop whose body writes a local of a thousand cells whole, `turns`
/// times.
fn churn(turns: u64) -> String {
    format!(
        "(Ref) = std.memory;

big: Array(u64, 1000) = [0; 1000];

churn = function () -> const u64 {{
    loop (i: u64 = 0, last: u64 = 0) {{
        .Yes = i < {turns} else {{
            .No {{ last }}
        }};
        cells: Array(u64, 1000) = big;
        mut cells[3] = i;
        got = cells[3];
        self(i = i + 1, last = got)
    }}
}};

s = churn();
"
    )
}

#[test]
fn a_cell_written_whole_is_a_step() {
    // Each cell of an array written whole is a step (`lang.md` 2.15): four
    // thousand writes of a thousand cells fit in the limit, and twenty
    // thousand do not.
    let (errors, computed) = own(&churn(4000));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "churn()"), "3999");
    let errors = own(&churn(20000)).0;
    assert_eq!(
        errors,
        vec![
            "LUS9005: the evaluation of this call, which the checker runs, was cut short at the limit of 10,000,000 steps"
                .to_string()
        ]
    );
}

#[test]
fn a_cell_of_the_heap_ends_at_its_free() {
    // Twenty arrays of a million empty cells: past the bound of the
    // checker's memory, two to the twenty-fourth cells, if a cell freed did
    // not end. An empty cell allocated is built from no value, so it costs
    // no step of its own.
    let (errors, computed) = own("(Ref) = std.memory;
memory = std.memory;

churn = function () -> const u64 {
    heap = memory.checker_heap();
    turned = loop (i: u64 = 0) {
        .Yes = i < 20 else {
            .No { i }
        };
        .Some(value = (at)) = memory.alloc_array(count = 1000000, T = u64).made else {
            .None { i }
        };
        memory.free_array(at);
        self(i = i + 1)
    };
    memory.close_checker_heap();
    turned
};

s = churn();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "churn()"), "20");
}

#[test]
fn a_cell_of_the_checker_holds_a_value_and_not_bytes() {
    // `retype`, and a view of the bytes of a cell, which is one, have no
    // equation in the checker's memory (`lang.md` 2.15).
    let stuck = "LUS2029: this call runs in the checker, and it is stuck at `retype`, an extern with no equation";
    let errors = own("memory = std.memory;

cast = function () -> const u64 {
    cell: u64 = 7;
    other = memory.retype(at = cell.ref, U = u64);
    7
};

s = cast();
")
    .0;
    assert_eq!(errors, vec![stuck.to_string()]);
    let errors = own("bytes = std.bytes;

view = function () -> const u8 {
    cell: u64 = 7;
    raw = bytes.bytes_of(at = cell.ref);
    first = raw[0];
    bytes.value(b = first)
};

s = view();
")
    .0;
    assert_eq!(errors, vec![stuck.to_string()]);
}

#[test]
fn a_local_function_whose_result_is_const_runs_in_the_checker() {
    let (errors, computed) = own("(Ref) = std.memory;

pub run = function (x: u64) -> u64 {
    total = function () -> const u64 {
        cells: Array(u64, 2) = [1, 2];
        mut cells[0] = 5;
        cells[0] ^ cells[1]
    };
    k = total();
    x ^ k
};
");
    assert_eq!(errors, Vec::<String>::new());
    // The printer names the local by its level: the one call is computed.
    let values: Vec<&str> = computed.iter().map(|(_, value)| value.as_str()).collect();
    assert_eq!(values, vec!["7"]);
}

#[test]
fn a_local_function_the_checker_runs_is_stuck_at_a_variable_it_captures() {
    let errors = own("pub run = function (x: u64) -> u64 {
    mix = function (n: const u64) -> const u64 { x ^ n };
    mix(n = 1)
};
")
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS2029: this call runs in the checker, and it is stuck at `x`, a parameter"
                .to_string()
        ]
    );
}

#[test]
fn a_call_of_a_local_function_the_checker_runs_in_a_loop_that_runs_is_refused() {
    let errors = own("pub run = function (count: u64) -> u64 {
    half = function (n: const u64) -> const u64 { n / 2 };
    loop (i: u64 = 0, total: u64 = 0) {
        .Yes = i < count else {
            .No { total }
        };
        step = half(n = 12);
        self(i = i + 1, total = total ^ step)
    }
};
")
    .0;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with(
            "LUS2034: `half` runs in the checker, and this call stands in the body of a loop that runs"
        ),
        "{errors:?}"
    );
}
