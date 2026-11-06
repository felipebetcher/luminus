//! Calls of functions the checker runs, against the real library (`lang.md`
//! 2.15): a function whose result is `constant U` runs in the checker with the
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

powers = function () -> constant Array(u64, 8) {
    cells: Array(u64, 8) = [0; 8];
    done: (items: ghost Array(u64, 8), filled: Filled(items), access: Access(cells.pointer, items)) = loop (
        i: u64 = 0,
        items: ghost Array(u64, 8) = [0; 8],
        filled: Filled(items) = _,
        access: Access(cells.pointer, items),
    ) {
        .Yes = i < 8 else {
            .No { }
        };
        (result = bit) = shift_left(a = 1, b = i);
        mutable cells[i] = bit;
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
    let (errors, computed) = own("(Pointer) = std.memory;

total = function () -> constant u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    first = cells[0];
    mutable cells[1] = 8;
    second = cells[1];
    xor(a = first, b = second).result
};

sum = total();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "total()"), "9");
}

#[test]
fn a_function_the_checker_runs_writes_at_an_index_of_an_array_moved_out() {
    // The array moved out is `.Uninitialized`, which a write at an index reads as
    // `[.Uninitialized; 3]` (`lang.md` 2.10): each element is written in its cell.
    let (errors, computed) = own("memory = std.memory;

refill = function () -> constant u64 {
    cells: Array(u64, 3) = [1, 2, 3];
    memory.move_out(at = cells.pointer);
    memory.write_at(at = cells.pointer, i = 0, value = 7);
    memory.write_at(at = cells.pointer, i = 1, value = 8);
    mutable cells[2] = 9;
    xor(a = xor(a = cells[0], b = cells[1]).result, b = cells[2]).result
};

mixed = refill();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "refill()"), "6");
}

#[test]
fn a_function_the_checker_runs_calls_another() {
    let (errors, computed) = own(
        "half = function (n: constant u64) -> constant u64 { n / 2 };
quarter = function (n: constant u64) -> constant u64 {
    once = half(n);
    half(n = once)
};

three = quarter(n = 12);
",
    );
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "quarter(n = 12)"), "3");
    // The calls inside the body are part of what is run: nothing is
    // computed for them alone.
    assert_eq!(computed.len(), 1, "{computed:?}");
}

#[test]
fn a_binder_in_the_program_of_a_function_the_checker_runs_is_a_const() {
    let errors = own("half = function (n: u64) -> constant u64 { n / 2 };\n").0;
    assert_eq!(
        errors,
        vec!["LUS2033: `half` runs in the checker: write `n: constant u64`".to_string()]
    );
    // An erased binder is the checker's already.
    let errors = own("pick = function (n: Natural, m: constant u64) -> constant u64 { m };\n").0;
    assert_eq!(errors, Vec::<String>::new());
}

#[test]
fn a_call_the_checker_runs_in_a_loop_that_runs_is_refused() {
    let errors = own(
        "half = function (n: constant u64) -> constant u64 { n / 2 };
public run = function (count: u64) -> u64 {
    loop (i: u64 = 0, total: u64 = 0) {
        .Yes = i < count else {
            .No { total }
        };
        step = half(n = 12);
        self(i = i + 1, total = xor(a = total, b = step).result)
    }
};
",
    )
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
    let errors = own("external mystery: function (n: u64) -> u64;
ask = function (n: constant u64) -> constant u64 { mystery(n) };

answer = ask(n = 4);
")
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS2029: this call runs in the checker, and it is stuck at `mystery`, an external with no equation"
                .to_string()
        ]
    );
}

#[test]
fn a_call_the_checker_runs_is_cut_short_at_the_limit() {
    let errors = own("count = function () -> constant u64 {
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
    let errors = own("(Pointer) = std.memory;

leak = function () -> constant Pointer(u64) {
    cell: u64 = 0;
    cell.pointer
};

address = leak();
")
    .0;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2035"), "{errors:?}");
}

#[test]
fn the_address_of_a_field_reads_and_writes_that_field() {
    let (errors, computed) = own("(Pointer) = std.memory;
Point = type { Point(x: u64, y: u64) };

sum = function () -> constant u64 {
    p: Point = .Point(x = 1, y = 2);
    at = p.pointer;
    mutable at.x = 5;
    first = at.x;
    second = at.y;
    xor(a = first, b = second).result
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

build = function () -> constant u64 {
    heap = memory.checker_heap();
    .Some(value = (at)) = memory.allocate(T = Header).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    mutable at.length = 4;
    mutable at.kind = 3;
    header = at.dereference;
    memory.deallocate(at);
    memory.close_checker_heap();
    xor(a = header.length, b = header.kind).result
};

s = build();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "build()"), "7");
}

#[test]
fn an_address_inside_a_cell_of_the_checker_does_not_leave_it() {
    for leak in ["cells[1].pointer", "point.y.pointer"] {
        let errors = own(&format!(
            "(Pointer) = std.memory;
Point = type {{ Point(x: u64, y: u64) }};

leak = function () -> constant Pointer(u64) {{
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
    let (errors, computed) = own("(Pointer) = std.memory;

pick = function () -> constant u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    at = cells[2].pointer;
    mutable at.dereference = 9;
    xor(a = cells[2], b = cells[1]).result
};

s = pick();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "pick()"), "11");
}

#[test]
fn the_address_slice_gives_is_a_range_of_the_array() {
    let (errors, computed) = own("(Pointer) = std.memory;
memory = std.memory;

pick = function () -> constant u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    (piece) = memory.slice(at = cells.pointer, from = 1, count = 2);
    mutable piece[0] = 8;
    xor(a = piece[1], b = cells[1]).result
};

s = pick();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "pick()"), "11");
}

#[test]
fn a_cell_of_the_heap_is_allocated_and_freed_in_the_checker() {
    let (errors, computed) = own("memory = std.memory;

boxed = function () -> constant u64 {
    heap = memory.checker_heap();
    .Some(value = (at)) = memory.allocate(T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    mutable at.dereference = 7;
    got = at.dereference;
    memory.deallocate(at);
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
    let (errors, computed) = own("(Pointer) = std.memory;
memory = std.memory;

moved = function () -> constant u64 {
    heap = memory.checker_heap();
    .Some(value = (at = from)) = memory.allocate_array(count = 2, T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    .Some(value = (at = to)) = memory.allocate_array(count = 2, T = u64).made else {
        .None { memory.deallocate_array(at = from); memory.close_checker_heap(); 0 }
    };
    mutable from[0] = 5;
    mutable from[1] = 6;
    memory.move_array(count = 2, source = from, target = to);
    first = to[0];
    second = to[1];
    memory.deallocate_array(at = from);
    memory.deallocate_array(at = to);
    memory.close_checker_heap();
    xor(a = first, b = second).result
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
array_list = std.array_list;

sum = function () -> constant u64 {
    heap = memory.checker_heap();
    .Some(value = numbers) = array_list.new(capacity = 1, T = u64).made else {
        .None { memory.close_checker_heap(); 0 }
    };
    .Yes = array_list.grow(vector = numbers.pointer).room else {
        .No { array_list.deallocate(vector = numbers); memory.close_checker_heap(); 0 }
    };
    array_list.push(vector = numbers.pointer, item = 7);
    .Yes = array_list.grow(vector = numbers.pointer).room else {
        .No {
            array_list.clear(vector = numbers.pointer);
            array_list.deallocate(vector = numbers);
            memory.close_checker_heap();
            0
        }
    };
    array_list.push(vector = numbers.pointer, item = 8);
    (got = first) = array_list.get(vector = numbers.pointer, index = 0);
    (got = second) = array_list.get(vector = numbers.pointer, index = 1);
    array_list.clear(vector = numbers.pointer);
    array_list.deallocate(vector = numbers);
    memory.close_checker_heap();
    xor(a = first, b = second).result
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
    let (errors, computed) = own("(Pointer) = std.memory;
memory = std.memory;

stack = function () -> constant u64 {
    (at) = memory.alloca(count = 4, T = u64);
    mutable at[0] = 3;
    mutable at[2] = 5;
    xor(a = at[0], b = at[2]).result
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
    let (errors, computed) = own("(Pointer) = std.memory;
memory = std.memory;

churn = function () -> constant u64 {
    loop (i: u64 = 0, last: u64 = 0) {
        .Yes = i < 20 else {
            .No { last }
        };
        (at) = memory.alloca(count = 1000000, T = u64);
        mutable at[7] = i;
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
        "(Pointer) = std.memory;

big: Array(u64, 1000) = [0; 1000];

churn = function () -> constant u64 {{
    loop (i: u64 = 0, last: u64 = 0) {{
        .Yes = i < {turns} else {{
            .No {{ last }}
        }};
        cells: Array(u64, 1000) = big;
        mutable cells[3] = i;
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
    let (errors, computed) = own("(Pointer) = std.memory;
memory = std.memory;

churn = function () -> constant u64 {
    heap = memory.checker_heap();
    turned = loop (i: u64 = 0) {
        .Yes = i < 20 else {
            .No { i }
        };
        .Some(value = (at)) = memory.allocate_array(count = 1000000, T = u64).made else {
            .None { i }
        };
        memory.deallocate_array(at);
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
    let stuck = "LUS2029: this call runs in the checker, and it is stuck at `retype`, an external with no equation";
    let errors = own("memory = std.memory;

cast = function () -> constant u64 {
    cell: u64 = 7;
    other = memory.retype(at = cell.pointer, U = u64);
    7
};

s = cast();
")
    .0;
    assert_eq!(errors, vec![stuck.to_string()]);
    let errors = own("bytes = std.bytes;

view = function () -> constant u8 {
    cell: u64 = 7;
    raw = bytes.bytes_of(at = cell.pointer);
    first = raw[0];
    bytes.value(b = first)
};

s = view();
")
    .0;
    assert_eq!(errors, vec![stuck.to_string()]);
}

/// What `lang.md` 2.15 says of a result `constant U` anywhere but on the type
/// of a definition at the top level, of a declared function or of a local
/// function a block binds by its name.
const CONST_RESULT: &str = "LUS2018: a result `constant U` stands only on the type of a definition \
     at the top level, of a declared function or of a local function a block binds by its name, \
     since the checker never runs a function value: bind this function to a name, or write it at \
     the top level";

#[test]
fn a_local_function_whose_result_is_const_runs_in_the_checker() {
    let errors = own("public run = function (x: u64) -> u64 {
    total = function () -> constant u64 { 7 };
    k = total();
    xor(a = x, b = k).result
};
")
    .0;
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_local_function_whose_result_is_const_names_no_local() {
    let errors = own("public run = function (x: u64, n: constant u64) -> u64 {
    total = function () -> constant u64 { n };
    k = total();
    xor(a = x, b = k).result
};
")
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS2018: a local function whose result is `constant U` names `n`, a local of the \
             scope: the checker runs it apart from the scope, so give `n` to it as a binder"
                .to_string()
        ]
    );
}

#[test]
fn a_parameter_whose_function_type_has_a_const_result_is_refused() {
    let errors = own(
        "public run = function (f: function (n: u64) -> constant u64, x: u64) -> u64 {
    f(n = x)
};
",
    )
    .0;
    assert_eq!(errors, vec![CONST_RESULT.to_string()]);
}

#[test]
fn a_function_a_definition_gives_back_with_a_const_result_is_refused() {
    let errors = own(
        "public make = function () -> function (n: u64) -> constant u64 {
    function (n: u64) -> constant u64 { n }
};
",
    )
    .0;
    assert_eq!(errors, vec![CONST_RESULT.to_string()]);
}
