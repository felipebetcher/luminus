//! The facts the lowering reads from the types of an instance: `total` from
//! what the checker found may not end (`lang.md` 2.8) and from what each
//! function calls, and on a runtime `Ptr` parameter what the permissions and
//! blocks over it give (`lang.md` 4): not null from a binder at any mark,
//! and how many bytes may be read when the function frees nothing and the
//! binder is at `1` or `*`, since a binder at `0` may name what was freed
//! (`lang.md` 1.3). `noalias` is never written: a permission follows the
//! value of an address, and `eq_ptr` with `cast` gives it to another name of
//! the same address. Nor is `readonly`: another permission may be over an
//! address computed from the parameter, and write through it.
//!
//! Each program is checked as `lus check` does and lowered for one target.
//! A function is reached from `main` as a value handed to `keep`, which
//! calls nothing, so that a function over a permission `main` cannot make
//! is still lowered.

use std::path::Path;

use lus_backend::layout::Target;
use lus_backend::lower::{LowerError, lower};
use lus_backend::rir::print::print_program;
use lus_backend::rir::{Function, ParamFacts, Program, Ty};
use lus_core::ids::{GlobalId, Name};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The disk, and one more file in memory at a path of its own.
struct WithMain {
    main: Option<(String, String)>,
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match &self.main {
            Some((at, text)) if at == path => Ok(text.clone()),
            _ => DiskFiles.read(path),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        match &self.main {
            Some((at, _)) if at == path => Some(path.to_string()),
            _ => DiskFiles.identity(path),
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// Checks a program over the library and lowers it for `Arm64Apple`. The
/// program is `text` when it is given, and the file at `path` when not.
fn lower_text(text: Option<&str>, path: &str) -> Result<Program, Vec<LowerError>> {
    let text = text.map(str::to_string);
    let path = path.to_string();
    with_big_stack(move || {
        let root = repo_root();
        let std = root.join("std").to_string_lossy().into_owned();
        let at = match text {
            Some(_) => Path::new(&std)
                .join("..")
                .join("main.lus")
                .to_string_lossy()
                .into_owned(),
            None => root.join(&path).to_string_lossy().into_owned(),
        };
        let files = WithMain {
            main: text.map(|text| (at.clone(), text)),
        };
        let mut session = load(
            &files,
            &[("std".to_string(), std)],
            std::slice::from_ref(&at),
        );
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let errors = passes::run(&mut run);
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(errors.is_empty(), "{errors:?}");
        let texts = run.ctx().name_texts().to_vec();
        let count = run.ctx().cx().signature().global_count() as usize;
        let mut qualified = vec![String::new(); count];
        for declared in run.declared() {
            let module = session.name_of(declared.module).to_string();
            for index in declared.globals.0..declared.globals.1 {
                let bare = run
                    .ctx()
                    .cx()
                    .signature()
                    .global(GlobalId::new(index))
                    .and_then(|decl| texts.get(decl.name.0 as usize).cloned())
                    .unwrap_or_default();
                if let Some(slot) = qualified.get_mut(index as usize) {
                    *slot = format!("{module}.{bare}");
                }
            }
        }
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| run.ctx().text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let [main] = mains.as_slice() else {
            panic!("definitions named main: {mains:?}");
        };
        let main = *main;
        let info = run.check_info().clone();
        let (cx, levels) = run.ctx_mut().core_mut();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        let global_name = move |id: GlobalId| {
            qualified
                .get(id.index() as usize)
                .cloned()
                .unwrap_or_default()
        };
        lower(
            cx,
            levels,
            &info,
            &names,
            &global_name,
            main,
            Target::Arm64Apple,
        )
    })
}

/// The lowered program, or a test that fails with what the lowering said.
fn lowered(text: &str) -> Program {
    match lower_text(Some(text), "") {
        Ok(program) => program,
        Err(errors) => panic!("the lowering said: {errors:?}"),
    }
}

/// The one function of that name.
fn function<'a>(program: &'a Program, name: &str) -> &'a Function {
    program
        .functions
        .iter()
        .find(|function| function.name == name)
        .unwrap_or_else(|| panic!("no function {name} in\n{}", print_program(program)))
}

/// The facts of each parameter of a function, one for each, all off when the
/// function has none.
fn params(function: &Function) -> Vec<ParamFacts> {
    let count = function.params().len();
    if function.facts.params.is_empty() {
        return vec![ParamFacts::default(); count];
    }
    assert_eq!(function.facts.params.len(), count, "{}", function.name);
    function.facts.params.clone()
}

/// The facts of an address, spelled out. `noalias` and `readonly` are never
/// among them.
fn facts(nonnull: bool, dereferenceable: u64) -> ParamFacts {
    ParamFacts {
        noalias: false,
        readonly: false,
        nonnull,
        dereferenceable,
    }
}

/// No fact.
const NONE: ParamFacts = ParamFacts {
    noalias: false,
    readonly: false,
    nonnull: false,
    dereferenceable: 0,
};

/// One function for each row, each reached from `main` through `keep`.
const ROWS: &str = r#"
import memory (Ptr, CellPerm, ArrayPerm, Block, CellState, Fraction, read);
import effects (World, puts);
import vec (Vec, get);

keep = function (F: Type, * f: F) -> u64 {
    0;
};

cell_owned = function (* p: Ptr(u64), v: u64, 1 perm: CellPerm(u64, p, init(v), whole))
    -> CellPerm(u64, p, init(v), whole) {
    perm;
};

array_owned = function (* p: Ptr(u64), 1 perm: ArrayPerm(u64, p, replicate(3, uninit), whole))
    -> ArrayPerm(u64, p, replicate(3, uninit), whole) {
    perm;
};

frozen_read = function (* p: Ptr(u64), v: u64, 1 perm: CellPerm(u64, p, init(v), frozen))
    -> tuple (* got: u64, 1 perm: CellPerm(u64, p, init(v), frozen)) {
    (got, same, perm) = read(p, perm, copy_u64);
    (got, perm);
};

any_part = function (part: Fraction, * p: Ptr(u64), v: u64, 1 perm: CellPerm(u64, p, init(v), part))
    -> CellPerm(u64, p, init(v), part) {
    perm;
};

two_addresses = function (
    * p: Ptr(u64),
    * q: Ptr(u64),
    v: u64,
    1 perm: CellPerm(u64, p, init(v), whole),
) -> CellPerm(u64, p, init(v), whole) {
    perm;
};

no_permission = function (* p: Ptr(u64)) -> Ptr(u64) {
    p;
};

block_only = function (* p: Ptr(u64), 1 block: Block(u64, p, 2)) -> Block(u64, p, 2) {
    block;
};

shared_block = function (
    * p: Ptr(u64),
    v: u64,
    1 perm: CellPerm(u64, p, init(v), frozen),
    1 block: Block(u64, p, 4),
) -> tuple (1 perm: CellPerm(u64, p, init(v), frozen), 1 block: Block(u64, p, 4)) {
    (perm, block);
};

pair_cell = function (
    * p: Ptr(tuple (* first: u64, * second: u64)),
    v: tuple (* first: u64, * second: u64),
    1 perm: CellPerm(tuple (* first: u64, * second: u64), p, init(v), whole),
) -> CellPerm(tuple (* first: u64, * second: u64), p, init(v), whole) {
    perm;
};

erased_permission = function (* p: Ptr(u64), v: u64, perm: CellPerm(u64, p, init(v), whole)) -> u64 {
    0;
};

erased_block = function (* p: Ptr(u64), block: Block(u64, p, 2)) -> u64 {
    0;
};

large_erased_block = function (
    * p: Ptr(u64),
    v: u64,
    block: Block(u64, p, 64),
    1 perm: CellPerm(u64, p, init(v), whole),
) -> CellPerm(u64, p, init(v), whole) {
    perm;
};

erased_field = function (
    1 r: tuple r (* base: Ptr(u64), v: u64, perm: CellPerm(u64, r.base, init(r.v), whole)),
) -> tuple r (* base: Ptr(u64), v: u64, perm: CellPerm(u64, r.base, init(r.v), whole)) {
    r;
};

owned_field = function (
    1 r: tuple r (* base: Ptr(u64), v: u64, 1 perm: CellPerm(u64, r.base, init(r.v), whole)),
) -> tuple r (* base: Ptr(u64), v: u64, 1 perm: CellPerm(u64, r.base, init(r.v), whole)) {
    r;
};

path_of_a_record = function (
    * r: tuple (* base: Ptr(u64), * n: u64),
    v: u64,
    1 perm: CellPerm(u64, r.base, init(v), whole),
) -> CellPerm(u64, r.base, init(v), whole) {
    perm;
};

probe = function (
    items: List(u64),
    1 vector: Vec(u64, items),
    * index: u64,
    in_bounds: Lt(nat(index), length(items)),
) -> tuple (* got: u64, 1 vector: Vec(u64, items)) {
    (got, same, vector) = get(vector, index, copy_u64, in_bounds: in_bounds);
    (got, vector);
};

spin = function (1 world: World) -> World {
    loop around(world) unbounded {
        around(puts(world, "again"));
    };
};

calls_spin = function (1 world: World) -> World {
    spin(world);
};

main = function (1 world: World) -> World {
    a = keep(cell_owned);
    b = keep(array_owned);
    c = keep(frozen_read);
    d = keep(any_part);
    e = keep(two_addresses);
    f = keep(no_permission);
    g = keep(block_only);
    h = keep(shared_block);
    i = keep(erased_permission);
    j = keep(path_of_a_record);
    k = keep(probe);
    l = keep(calls_spin);
    m = keep(pair_cell);
    n = keep(erased_block);
    o = keep(large_erased_block);
    q = keep(erased_field);
    r = keep(owned_field);
    sum = a + b + c + d + e + f + g + h + i + j + k + l + m + n + o + q + r;
    match sum == 0 {
        yes(_) => puts(world, "zero"),
        no(_) => puts(world, "not zero"),
    };
};
"#;

#[test]
#[ignore = "waits for the externs table of the backend"]
fn an_owned_whole_cell_is_nonnull_and_dereferenceable_and_nothing_more() {
    let program = lowered(ROWS);
    let cell = function(&program, "main_dcell__owned");
    assert_eq!(params(cell), vec![facts(true, 8)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn an_array_of_three_cells_is_twenty_four_bytes() {
    let program = lowered(ROWS);
    let array = function(&program, "main_darray__owned");
    assert_eq!(params(array), vec![facts(true, 24)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_frozen_permission_is_not_readonly() {
    let program = lowered(ROWS);
    let frozen = function(&program, "main_dfrozen__read");
    assert_eq!(params(frozen), vec![facts(true, 8)]);
    assert!(!print_program(&program).contains("readonly"));
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_permission_of_a_part_that_is_a_variable_may_write() {
    let program = lowered(ROWS);
    let any = function(&program, "main_dany__part");
    assert_eq!(params(any), vec![facts(true, 8)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn only_the_address_under_the_permission_has_facts() {
    let program = lowered(ROWS);
    let two = function(&program, "main_dtwo__addresses");
    assert_eq!(params(two), vec![facts(true, 8), NONE]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn an_address_with_no_permission_has_no_fact() {
    let program = lowered(ROWS);
    let bare = function(&program, "main_dno__permission");
    assert_eq!(params(bare), vec![NONE]);
    assert!(bare.facts.params.is_empty());
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_block_alone_is_nonnull_and_dereferenceable_and_nothing_more() {
    let program = lowered(ROWS);
    let block = function(&program, "main_dblock__only");
    assert_eq!(params(block), vec![facts(true, 16)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_block_over_a_frozen_cell_the_largest_count_wins() {
    let program = lowered(ROWS);
    let shared = function(&program, "main_dshared__block");
    assert_eq!(params(shared), vec![facts(true, 32)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_cell_of_a_record_is_as_large_as_its_struct() {
    let program = lowered(ROWS);
    let pair = function(&program, "main_dpair__cell");
    assert_eq!(params(pair), vec![facts(true, 16)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn an_erased_permission_is_nonnull_and_not_dereferenceable() {
    let program = lowered(ROWS);
    let erased = function(&program, "main_derased__permission");
    assert_eq!(params(erased), vec![facts(true, 0)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_block_at_zero_is_nonnull_and_the_same_block_at_one_is_dereferenceable() {
    let program = lowered(ROWS);
    let erased = function(&program, "main_derased__block");
    assert_eq!(params(erased), vec![facts(true, 0)]);
    let owned = function(&program, "main_dblock__only");
    assert_eq!(params(owned), vec![facts(true, 16)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_live_binder_gives_its_count_and_one_at_zero_does_not() {
    let program = lowered(ROWS);
    let mixed = function(&program, "main_dlarge__erased__block");
    assert_eq!(params(mixed), vec![facts(true, 8)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn an_erased_field_of_a_record_at_one_is_nonnull_and_not_dereferenceable() {
    let program = lowered(ROWS);
    let erased = function(&program, "main_derased__field");
    assert_eq!(params(erased), vec![facts(true, 0)]);
    let owned = function(&program, "main_downed__field");
    assert_eq!(params(owned), vec![facts(true, 8)]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_permission_over_a_field_of_a_record_parameter_gives_that_leaf_its_facts() {
    let program = lowered(ROWS);
    let path = function(&program, "main_dpath__of__a__record");
    let tys: Vec<Ty> = path.params().iter().map(|(_, ty)| *ty).collect();
    assert_eq!(tys, vec![Ty::Ptr, Ty::I64]);
    assert_eq!(params(path), vec![facts(true, 8), NONE]);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn the_base_of_a_vec_is_nonnull_and_nothing_more() {
    let program = lowered(ROWS);
    let get = program
        .functions
        .iter()
        .find(|function| function.name.starts_with("vec_dget"))
        .unwrap_or_else(|| panic!("no vec.get in\n{}", print_program(&program)));
    let probe = function(&program, "main_dprobe");
    for function in [get, probe] {
        let tys: Vec<Ty> = function.params().iter().map(|(_, ty)| *ty).collect();
        assert_eq!(tys, vec![Ty::Ptr, Ty::I64, Ty::I64, Ty::I64]);
        assert_eq!(
            params(function),
            vec![facts(true, 0), NONE, NONE, NONE],
            "{}",
            function.name
        );
        assert!(function.facts.total, "{}", function.name);
    }
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn what_may_not_end_is_not_total_and_the_rest_is() {
    let program = lowered(ROWS);
    let not_total = ["main_dspin", "main_dcalls__spin", "main_dmain"];
    for function in &program.functions {
        let wanted = !not_total.contains(&function.name.as_str());
        assert_eq!(function.facts.total, wanted, "{}", function.name);
    }
    let text = print_program(&program);
    assert!(text.contains("function main_dcell__owned(v0: ptr nonnull deref 8) -> () total {"));
    assert!(text.contains("function main_dspin() -> () {"));
    assert!(!text.contains("noalias"));
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn main_of_hello_is_total() {
    let program = match lower_text(None, "compiler/tests/build/hello/main.lus") {
        Ok(program) => program,
        Err(errors) => panic!("the lowering said: {errors:?}"),
    };
    let main = function(&program, "main_dmain");
    assert!(main.facts.total);
    assert!(main.facts.params.is_empty());
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_lambda_and_a_local_function_take_the_answer_of_their_definition() {
    let text = r#"
(Host, puts) = std.effects;

apply = function (f: function (x: u64) -> u64, x: u64) -> u64 {
    f(x)
};

main = function (host: ref Host) {
    offset: u64 = 3;
    shifted = apply(f = function (x) { offset }, x = 4);
    counted = function (n: u64) -> u64 {
        n
    };
    match shifted == 3 {
        .Yes { puts(ref host, text = "three"); }
        .No { puts(ref host, text = "not three"); }
    };
    match counted(n = 1) == 1 {
        .Yes { puts(ref host, text = "one"); }
        .No { puts(ref host, text = "not one"); }
    }
};
"#;
    let program = lowered(text);
    let lambdas: Vec<&Function> = program
        .functions
        .iter()
        .filter(|function| function.name.starts_with("main_dmain_dlambda"))
        .collect();
    assert!(!lambdas.is_empty(), "{}", print_program(&program));
    assert!(
        program
            .functions
            .iter()
            .any(|function| function.cycle.is_some()),
        "{}",
        print_program(&program)
    );
    for function in &program.functions {
        // `apply` calls through a code address, and `main` calls `apply`.
        let wanted = !(function.name.starts_with("main_dapply") || function.name == "main_dmain");
        assert_eq!(function.facts.total, wanted, "{}", function.name);
    }
}

/// Programs where what a function calls decides whether it returns and
/// whether it may free.
const CALLS: &str = r#"
import memory (Ptr, CellPerm, Block, CellState, Heap, free_cell, clear_cell);
import effects (World, puts, exit);

apply = function (* f: function (1 world: World) -> World, 1 world: World) -> World {
    f(world);
};

calls_apply = function (1 world: World) -> World {
    apply(function (world) { puts(world, "hi"); }, world);
};

stops = function (1 world: World) -> World {
    exit(world, 2);
};

says = function (1 world: World) -> World {
    puts(world, "said");
};

frees = function (
    1 heap: Heap,
    * p: Ptr(u64),
    1 block: Block(u64, p, 1),
    1 perm: CellPerm(u64, p, uninit, whole),
) -> Heap {
    free_cell(heap, p, block, perm);
};

calls_frees = function (
    1 heap: Heap,
    * p: Ptr(u64),
    1 block: Block(u64, p, 1),
    1 perm: CellPerm(u64, p, uninit, whole),
) -> Heap {
    frees(heap, p, block, perm);
};

keeps = function (* p: Ptr(u64), 1 block: Block(u64, p, 1), 1 perm: CellPerm(u64, p, uninit, whole))
    -> tuple (1 block: Block(u64, p, 1), 1 perm: CellPerm(u64, p, uninit, whole)) {
    (block, perm);
};

keep = function (F: Type, * f: F) -> u64 {
    0;
};

main = function (1 world: World) -> World {
    a = keep(calls_apply);
    b = keep(stops);
    c = keep(says);
    d = keep(calls_frees);
    e = keep(keeps);
    sum = a + b + c + d + e;
    match sum == 0 {
        yes(_) => puts(world, "zero"),
        no(_) => puts(world, "not zero"),
    };
};
"#;

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_call_through_a_code_address_or_of_what_does_not_return_is_not_total() {
    let program = lowered(CALLS);
    for (name, wanted) in [
        ("main_dapply", false),
        ("main_dcalls__apply", false),
        ("main_dstops", false),
        ("main_dsays", true),
        ("main_dfrees", true),
        ("main_dcalls__frees", true),
        ("main_dkeeps", true),
        ("main_dmain", true),
    ] {
        let found = program
            .functions
            .iter()
            .find(|function| {
                function.name == name || function.name.starts_with(&format!("{name}_d"))
            })
            .unwrap_or_else(|| panic!("no function {name} in\n{}", print_program(&program)));
        assert_eq!(found.facts.total, wanted, "{}", found.name);
    }
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_function_that_may_free_has_no_dereferenceable() {
    let program = lowered(CALLS);
    let frees = function(&program, "main_dfrees");
    assert_eq!(params(frees), vec![facts(true, 0)]);
    let calls = function(&program, "main_dcalls__frees");
    assert_eq!(params(calls), vec![facts(true, 0)]);
    let keeps = function(&program, "main_dkeeps");
    assert_eq!(params(keeps), vec![facts(true, 8)]);
}
