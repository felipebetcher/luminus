//! The table of externs (`lang.md` 5): each extern of the library that the
//! backend knows is written in place, and every other one is a C symbol.
//!
//! Each test elaborates `std/` with a source of its own beside it, plans the
//! calls it makes with the types of the real library, writes them into a
//! `main` by hand, verifies the program and runs it through the interpreter.

use lus_backend::layout::Target;
use lus_backend::lower::LowerError;
use lus_backend::lower::erase::Presence;
use lus_backend::lower::externs::{ExternArg, ExternCall, Externs, Lowered, Plan, Row};
use lus_backend::lower::leaves::Leaves;
use lus_backend::rir::build::FunctionBuilder;
use lus_backend::rir::interp::{Outcome, Steps, run};
use lus_backend::rir::verify::verify;
use lus_backend::rir::{
    BlockId, CArg, CType, End, FuncId, Lay, Op, Program, Ty, ValueId, VariantId,
};
use lus_core::eval::{Cx, close_body, eval, force};
use lus_core::ids::{GlobalId, Lvl, Mark, Name, Origin, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::Unfold;
use lus_core::value::{Args, Env, Head, Value};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, top};

/// The modules of the library, every one of them.
const LIBRARY: [&str; 8] = [
    "prelude.lus",
    "machine.lus",
    "effects.lus",
    "memory.lus",
    "pool.lus",
    "chain.lus",
    "vec.lus",
    "rc.lus",
];

/// The name of the module of the source of the tests.
const MODULE: &str = "externs_of_a_test";

/// A record of two leaves, and externs the program declares itself: two of
/// them have the names of externs of the library.
const SOURCE: &str = "\
import effects (World, Str);

pub Point = type Point {
    point(* x: u64, * y: u64);
};

pub extern putchar: function (1 world: World, * c: u64) -> World;
pub extern read: function (* p: Point, * n: u64) -> Point;
pub extern puts: function (* text: Str) -> u64;
";

/// The disk with one file that is not on it, beside the library.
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

/// The core of the run, with the text of every name and the qualified name
/// of every global the elaborator declared.
struct Lib<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    texts: Vec<String>,
    qualified: Vec<String>,
}

impl Lib<'_> {
    fn name(&self, name: Name) -> String {
        self.texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    }

    /// The global of a qualified name.
    fn global(&self, qualified: &str) -> GlobalId {
        let found: Vec<GlobalId> = self
            .qualified
            .iter()
            .enumerate()
            .filter(|(_, name)| *name == qualified)
            .map(|(index, _)| GlobalId::new(index as u32))
            .collect();
        assert_eq!(found.len(), 1, "globals named {qualified}");
        found[0]
    }

    /// The one type former of that name.
    fn former(&self, text: &str) -> TypeConId {
        let signature = self.cx.signature();
        let found: Vec<TypeConId> = (0..signature.type_con_count())
            .map(TypeConId::new)
            .filter(|id| {
                signature
                    .type_con(*id)
                    .is_some_and(|decl| self.name(decl.name) == text)
            })
            .collect();
        assert_eq!(found.len(), 1, "type formers named {text}");
        found[0]
    }

    fn u64(&self) -> Value {
        Value::Rigid(Head::Global(self.global("machine.u64")), Vec::new())
    }

    fn point(&self) -> Value {
        Value::TypeCon(self.former("Point"), Args::from(Vec::new()))
    }

    /// A new `axiom` of a closed type: a value nothing is known of, which is
    /// all an erased argument or a runtime one needs to give the types of the
    /// binders after it.
    fn stand_in(&mut self, ty: &Value) -> Value {
        let term = quote(self.cx, Lvl(0), ty, QuoteMode::Folded).expect("a closed type");
        let id = self.cx.signature_mut().add_global(GlobalDecl {
            name: Name(0),
            ty: term,
            body: None,
            unfold: Unfold::Opaque,
            kind: GlobalKind::Extern,
        });
        Value::Rigid(Head::Global(id), Vec::new())
    }
}

/// Runs a test over the library with the source of the tests beside it.
fn with_library(work: impl FnOnce(&mut Lib) + Send) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/{MODULE}.lus");
        let files = WithSource {
            path: path.clone(),
            text: SOURCE.to_string(),
        };
        let mut inputs: Vec<String> = LIBRARY
            .iter()
            .map(|name| format!("{library}/{name}"))
            .collect();
        inputs.push(path);
        let mut session = load(&files, &[("std".to_string(), library)], &inputs);
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let shown: Vec<String> = run
            .diagnostics()
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect();
        assert!(shown.is_empty(), "{shown:#?}");
        let texts = run.ctx().name_texts().to_vec();
        let count = run.ctx().cx().signature().global_count() as usize;
        let mut qualified = vec![String::new(); count];
        for declared in run.declared() {
            let module = session.name_of(declared.module);
            for index in declared.globals.0..declared.globals.1 {
                let bare = run
                    .ctx()
                    .cx()
                    .signature()
                    .global(GlobalId::new(index))
                    .map(|decl| texts[decl.name.0 as usize].clone())
                    .unwrap_or_default();
                qualified[index as usize] = format!("{module}.{bare}");
            }
        }
        let (cx, levels) = run.ctx_mut().core_mut();
        let mut lib = Lib {
            cx,
            levels,
            texts,
            qualified,
        };
        work(&mut lib);
    });
}

/// The table of leaves, the table of externs, and the core they read.
struct Case<'l, 'a> {
    lib: &'l mut Lib<'a>,
    table: Leaves,
    externs: Externs,
}

impl<'l, 'a> Case<'l, 'a> {
    fn new(lib: &'l mut Lib<'a>) -> Self {
        let qualified = lib.qualified.clone();
        let global_name = move |id: GlobalId| {
            qualified
                .get(id.index() as usize)
                .cloned()
                .unwrap_or_default()
        };
        let externs = Externs::new(lib.cx, &global_name);
        Case {
            lib,
            table: Leaves::new(),
            externs,
        }
    }

    /// Plans a call of an extern, given by its qualified name, at the types
    /// given for its `Type` binders in order. Every other argument is a
    /// stand-in, since only the types matter here.
    fn try_plan(&mut self, qualified: &str, types: &[Value]) -> Result<Plan, LowerError> {
        let id = self.lib.global(qualified);
        let ty = self.lib.cx.signature().global(id).expect("a global").ty;
        let pi = eval(self.lib.cx, &Env::empty(), ty).expect("the type evaluates");
        let Value::Pi(closure, _) = force(self.lib.cx, pi).expect("the type forces") else {
            panic!("{qualified} is no function");
        };
        let binders = self
            .lib
            .cx
            .store()
            .telescope(closure.telescope)
            .expect("a telescope")
            .to_vec();
        let mut given = types.iter();
        let mut env = closure.env.clone();
        let mut values = Vec::new();
        let mut args = Vec::new();
        for binder in binders {
            let ty = eval(self.lib.cx, &env, binder.ty).expect("a binder's type");
            let ty = force(self.lib.cx, ty).expect("a binder's type forces");
            let (value, presence) = if let Value::Sort(..) = ty {
                let value = given.next().expect("a type for each `Type` binder").clone();
                (value, Presence::Erased)
            } else {
                let value = self.lib.stand_in(&ty);
                let presence = if binder.mark_shim() == Mark::Erased {
                    Presence::Erased
                } else if self.leaves(&ty).is_empty() {
                    Presence::Empty
                } else {
                    Presence::Leaves
                };
                (value, presence)
            };
            args.push(ExternArg {
                presence,
                ty,
                value: Some(value.clone()),
            });
            env = env.push(value.clone());
            values.push(value);
        }
        let result = close_body(self.lib.cx, &closure, &values, 0).expect("the result type");
        let call = ExternCall {
            extern_id: id,
            origin: Origin(1),
            depth: Lvl(0),
            args: &args,
            result: &result,
        };
        let texts = self.lib.texts.clone();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        self.externs
            .plan(self.lib.cx, self.lib.levels, &names, &mut self.table, &call)
    }

    fn plan(&mut self, qualified: &str, types: &[Value]) -> Plan {
        self.try_plan(qualified, types)
            .unwrap_or_else(|error| panic!("{qualified} is planned: {error:?}"))
    }

    fn leaves(&mut self, ty: &Value) -> Vec<Ty> {
        let texts = self.lib.texts.clone();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        self.table
            .leaves_of(self.lib.cx, self.lib.levels, &names, Lvl(0), ty)
            .expect("the type has leaves")
    }

    /// The `Option` variant of the program whose `some` holds `held`, and
    /// the numbers of `some` and `none`.
    fn option(&self, held: Ty) -> (VariantId, u32, u32) {
        let program = self.table.builder().program();
        for (index, def) in program.variants.iter().enumerate() {
            let number = |name: &str| def.ctors.iter().position(|ctor| ctor.name == name);
            if let (Some(some), Some(none)) = (number("some"), number("none"))
                && def.ctors[some].fields == [held]
            {
                return (VariantId::new(index as u32), some as u32, none as u32);
            }
        }
        panic!("no Option holds {held:?}");
    }

    /// Declares `main` and gives the builder of its body, with the entry
    /// block open.
    fn main(&mut self) -> (FuncId, FunctionBuilder<'_>, BlockId) {
        let builder = self.table.builder_mut();
        let main = builder
            .declare_function("main", Vec::new())
            .expect("main is declared");
        let mut function = builder.function(main).expect("main opens");
        let (entry, _) = function.block(&[]).expect("an entry");
        (main, function, entry)
    }

    /// The program with `main` as its start, verified.
    fn finish(self, main: FuncId) -> Program {
        let mut table = self.table;
        table.builder_mut().set_main(main).expect("main is set");
        let (_, builder) = table.into_parts();
        let program = builder.finish().expect("the program is whole");
        if let Err(errors) = verify(&program) {
            panic!("the program does not verify: {errors:#?}");
        }
        program
    }
}

fn run_it(program: &Program) -> Outcome {
    run(program, Target::Arm64Apple, Steps::DEFAULT).expect("the program runs")
}

fn constant(function: &mut FunctionBuilder<'_>, value: u64) -> ValueId {
    function.op(Op::ConstI64(value)).expect("a constant")[0]
}

fn emit(
    plan: &Plan,
    function: &mut FunctionBuilder<'_>,
    at: BlockId,
    args: &[Vec<ValueId>],
) -> Lowered {
    plan.emit(function, at, args)
        .unwrap_or_else(|error| panic!("the call is written: {error:?}"))
}

/// Calls `exit` with a status, which ends the block.
fn exit_with(exit: &Plan, function: &mut FunctionBuilder<'_>, at: BlockId, status: ValueId) {
    let done = emit(exit, function, at, &[vec![], vec![status]]);
    assert!(done.ended);
    assert!(done.leaves.is_empty());
}

/// A switch on a decision that exits with 1 when it holds and 0 when not.
fn exit_on(exit: &Plan, function: &mut FunctionBuilder<'_>, at: BlockId, decision: ValueId) {
    let (yes, _) = function.block(&[]).expect("a block");
    let one = constant(function, 1);
    exit_with(exit, function, yes, one);
    let (no, _) = function.block(&[]).expect("a block");
    let zero = constant(function, 0);
    exit_with(exit, function, no, zero);
    function.at(at).expect("back");
    function
        .end(End::Switch {
            on: decision,
            arms: vec![(0, yes), (1, no)],
        })
        .expect("the switch");
}

/// Every instruction of `main`.
fn ops(program: &Program) -> Vec<Op> {
    program.functions[0]
        .blocks
        .iter()
        .flat_map(|block| block.insts.iter().map(|inst| inst.op.clone()))
        .collect()
}

fn symbol_named(program: &Program, name: &str) -> usize {
    program
        .symbols
        .iter()
        .position(|symbol| symbol.name == name)
        .unwrap_or_else(|| panic!("no symbol {name}"))
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn every_row_is_found_once_and_a_program_extern_is_none() {
    with_library(|lib| {
        let case = Case::new(lib);
        for row in Row::ALL {
            let id = case.lib.global(row.qualified_name());
            assert_eq!(case.externs.row(id), Some(row), "{row:?}");
        }
        for name in ["putchar", "read", "puts"] {
            let id = case.lib.global(&format!("{MODULE}.{name}"));
            assert_eq!(case.externs.row(id), None, "{name}");
        }
        let axiom = case.lib.global("machine.nat");
        assert_eq!(case.externs.row(axiom), None);
    });
}

/// `lt_u64` or `eq_u64` on two constants, and a switch that exits with 1 or 0.
fn compare(qualified: &str, a: u64, b: u64) -> (i32, Program) {
    let mut found = (-1, Program::default());
    let qualified = qualified.to_string();
    with_library(|lib| {
        let mut case = Case::new(lib);
        let compare = case.plan(&qualified, &[]);
        let exit = case.plan("effects.exit", &[]);
        let (main, mut function, entry) = case.main();
        let (a, b) = (constant(&mut function, a), constant(&mut function, b));
        let got = emit(&compare, &mut function, entry, &[vec![a], vec![b]]);
        assert!(!got.ended);
        assert_eq!(got.block, entry);
        exit_on(&exit, &mut function, entry, got.leaves[0]);
        function.finish().expect("main is whole");
        let program = case.finish(main);
        found = (run_it(&program).exit, program);
    });
    found
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn lt_u64_is_one_less_and_its_dec_switches() {
    let (status, program) = compare("machine.lt_u64", 3, 5);
    assert_eq!(status, 1);
    assert!(ops(&program).iter().any(|op| matches!(op, Op::Less { .. })));
    // The variant is the program's `Dec`, whose first constructor is `yes`.
    let dec = program
        .variants
        .iter()
        .find(|def| def.ctors.iter().any(|ctor| ctor.name == "yes"))
        .expect("a Dec");
    assert_eq!(dec.ctors[0].name, "yes");
    assert_eq!(compare("machine.lt_u64", 5, 3).0, 0);
    assert_eq!(compare("machine.lt_u64", 4, 4).0, 0);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn eq_u64_is_one_equal() {
    let (status, program) = compare("machine.eq_u64", 9, 9);
    assert_eq!(status, 1);
    assert!(
        ops(&program)
            .iter()
            .any(|op| matches!(op, Op::Equal { .. }))
    );
    assert_eq!(compare("machine.eq_u64", 9, 8).0, 0);
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn the_operators_are_one_instruction_each_and_do_not_wrap() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let add = case.plan("machine.add_u64", &[]);
        let sub = case.plan("machine.sub_u64", &[]);
        let half = case.plan("machine.half_u64", &[]);
        let succ = case.plan("machine.succ_u64", &[]);
        let exit = case.plan("effects.exit", &[]);
        let (main, mut function, entry) = case.main();
        let (twenty, two) = (constant(&mut function, 20), constant(&mut function, 22));
        let sum = emit(
            &add,
            &mut function,
            entry,
            &[vec![twenty], vec![two], vec![]],
        );
        assert_eq!(sum.leaves.len(), 1);
        let two = constant(&mut function, 2);
        let diff = emit(&sub, &mut function, entry, &[sum.leaves, vec![two], vec![]]);
        let halved = emit(&half, &mut function, entry, &[diff.leaves]);
        let next = emit(&succ, &mut function, entry, &[halved.leaves, vec![]]);
        exit_with(&exit, &mut function, entry, next.leaves[0]);
        function.finish().expect("main is whole");
        let program = case.finish(main);
        // ((20 + 22) - 2) / 2 + 1
        assert_eq!(run_it(&program).exit, 21);
        let ops = ops(&program);
        let adds: Vec<bool> = ops
            .iter()
            .filter_map(|op| match op {
                Op::Add { no_wrap, .. } => Some(*no_wrap),
                _ => None,
            })
            .collect();
        assert_eq!(adds, vec![true, true]);
        assert!(ops.contains(&Op::ConstI64(1)));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::Sub { no_wrap: true, .. }))
        );
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::ShiftRight { by: 1, .. }))
        );
    });
}

/// `add_u64_checked` of two constants, exiting with the sum or with 7 on an
/// overflow.
fn checked_sum(a: u64, b: u64) -> (i32, Program) {
    let mut found = (-1, Program::default());
    with_library(|lib| {
        let mut case = Case::new(lib);
        let checked = case.plan("machine.add_u64_checked", &[]);
        let exit = case.plan("effects.exit", &[]);
        let (option, some, none) = case.option(Ty::I64);
        let (main, mut function, entry) = case.main();
        let (a, b) = (constant(&mut function, a), constant(&mut function, b));
        let got = emit(&checked, &mut function, entry, &[vec![a], vec![b]]);
        assert_ne!(got.block, entry);
        assert_eq!(got.leaves.len(), 1);
        let (fits, sum) = function.block(&[Ty::I64]).expect("a block");
        exit_with(&exit, &mut function, fits, sum[0]);
        let (over, _) = function.block(&[]).expect("a block");
        let seven = constant(&mut function, 7);
        exit_with(&exit, &mut function, over, seven);
        function.at(got.block).expect("the join");
        function
            .end(End::Switch {
                on: got.leaves[0],
                arms: vec![(some, fits), (none, over)],
            })
            .expect("the switch");
        function.finish().expect("main is whole");
        let program = case.finish(main);
        // The prelude's `Option` starts with `none`, so the sum is made into
        // it from the checked variant, whose first constructor holds it.
        let def = program.variant(option).expect("the Option");
        assert_eq!(def.ctors[none as usize].name, "none");
        assert_eq!(none, 0);
        found = (run_it(&program).exit, program);
    });
    found
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn add_u64_checked_gives_none_on_an_overflow() {
    let (status, program) = checked_sum(u64::MAX, 1);
    assert_eq!(status, 7);
    assert!(
        ops(&program)
            .iter()
            .any(|op| matches!(op, Op::AddChecked { .. }))
    );
    assert_eq!(checked_sum(40, 2).0, 42);
    assert_eq!(checked_sum(u64::MAX - 1, 1).0, 255);
}

/// Opens the `some` of an allocation into a block that takes the address,
/// and exits with 9 on `none`. Gives the block and the address.
fn unwrap_some(
    case_option: (VariantId, u32, u32),
    exit: &Plan,
    function: &mut FunctionBuilder<'_>,
    got: &Lowered,
) -> (BlockId, ValueId) {
    let (_, some, none) = case_option;
    let (has, address) = function.block(&[Ty::Ptr]).expect("a block");
    let (failed, _) = function.block(&[]).expect("a block");
    let nine = constant(function, 9);
    exit_with(exit, function, failed, nine);
    function.at(got.block).expect("the join");
    function
        .end(End::Switch {
            on: got.leaves[0],
            arms: vec![(some, has), (none, failed)],
        })
        .expect("the switch");
    function.at(has).expect("the some");
    (has, address[0])
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_cell_of_u64_is_allocated_written_read_taken_and_freed() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let word = case.lib.u64();
        let alloc = case.plan("memory.alloc_cell", std::slice::from_ref(&word));
        let write = case.plan("memory.write", std::slice::from_ref(&word));
        let read = case.plan("memory.read", std::slice::from_ref(&word));
        let take = case.plan("memory.take_cell", std::slice::from_ref(&word));
        let free = case.plan("memory.free_cell", std::slice::from_ref(&word));
        let exit = case.plan("effects.exit", &[]);
        let option = case.option(Ty::Ptr);
        let (main, mut function, entry) = case.main();
        let got = emit(&alloc, &mut function, entry, &[vec![], vec![]]);
        let (has, cell) = unwrap_some(option, &exit, &mut function, &got);
        let value = constant(&mut function, 42);
        let written = emit(
            &write,
            &mut function,
            has,
            &[vec![], vec![cell], vec![], vec![value]],
        );
        assert!(written.leaves.is_empty());
        let copy = emit(
            &read,
            &mut function,
            has,
            &[vec![], vec![cell], vec![], vec![], vec![], vec![]],
        );
        let taken = emit(
            &take,
            &mut function,
            has,
            &[vec![], vec![cell], vec![], vec![]],
        );
        assert_eq!((copy.leaves.len(), taken.leaves.len()), (1, 1));
        let freed = emit(
            &free,
            &mut function,
            has,
            &[vec![], vec![], vec![cell], vec![], vec![]],
        );
        assert!(freed.leaves.is_empty());
        let both = function
            .op(Op::Add {
                a: copy.leaves[0],
                b: taken.leaves[0],
                no_wrap: false,
            })
            .expect("a sum")[0];
        exit_with(&exit, &mut function, has, both);
        function.finish().expect("main is whole");
        let program = case.finish(main);
        assert_eq!(run_it(&program).exit, 84);
        let ops = ops(&program);
        let malloc = symbol_named(&program, "malloc");
        let free = symbol_named(&program, "free");
        assert_eq!(program.symbols[malloc].params, vec![CType::Leaf(Ty::I64)]);
        assert_eq!(program.symbols[malloc].result, Some(CType::Leaf(Ty::Ptr)));
        assert_eq!(program.symbols[free].params, vec![CType::Leaf(Ty::Ptr)]);
        assert!(ops.contains(&Op::SizeOf(Lay::Leaf(Ty::I64))));
        assert!(ops.iter().any(|op| matches!(op, Op::Equal { .. })));
        assert!(ops.contains(&Op::ConstNull));
        let loads = ops
            .iter()
            .filter(|op| matches!(op, Op::Load { .. }))
            .count();
        let stores = ops
            .iter()
            .filter(|op| matches!(op, Op::Store { .. }))
            .count();
        assert_eq!((loads, stores), (2, 1));
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn an_array_of_three_u64_is_filled_moved_summed_and_freed() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let word = case.lib.u64();
        let types = std::slice::from_ref(&word);
        let alloc = case.plan("memory.alloc_array", types);
        let at = case.plan("memory.at", types);
        let write = case.plan("memory.write", types);
        let read = case.plan("memory.read", types);
        let moved = case.plan("memory.move_array", types);
        let free = case.plan("memory.free_array", types);
        let exit = case.plan("effects.exit", &[]);
        let option = case.option(Ty::Ptr);
        let (main, mut function, entry) = case.main();
        let three = constant(&mut function, 3);
        let first = emit(&alloc, &mut function, entry, &[vec![], vec![], vec![three]]);
        let (block, source) = unwrap_some(option, &exit, &mut function, &first);
        for (index, value) in [(0, 10), (1, 20), (2, 30)] {
            let index = constant(&mut function, index);
            let place = emit(
                &at,
                &mut function,
                block,
                &[vec![], vec![source], vec![index]],
            );
            let value = constant(&mut function, value);
            emit(
                &write,
                &mut function,
                block,
                &[vec![], place.leaves, vec![], vec![value]],
            );
        }
        let second = emit(&alloc, &mut function, block, &[vec![], vec![], vec![three]]);
        let (block, target) = unwrap_some(option, &exit, &mut function, &second);
        let none = emit(
            &moved,
            &mut function,
            block,
            &[
                vec![],
                vec![],
                vec![source],
                vec![target],
                vec![],
                vec![],
                vec![three],
                vec![],
            ],
        );
        assert!(none.leaves.is_empty());
        let mut sum = constant(&mut function, 0);
        for index in 0..3 {
            let index = constant(&mut function, index);
            let place = emit(
                &at,
                &mut function,
                block,
                &[vec![], vec![target], vec![index]],
            );
            let got = emit(
                &read,
                &mut function,
                block,
                &[vec![], place.leaves, vec![], vec![], vec![], vec![]],
            );
            sum = function
                .op(Op::Add {
                    a: sum,
                    b: got.leaves[0],
                    no_wrap: false,
                })
                .expect("a sum")[0];
        }
        for base in [source, target] {
            emit(
                &free,
                &mut function,
                block,
                &[vec![], vec![], vec![base], vec![], vec![], vec![]],
            );
        }
        exit_with(&exit, &mut function, block, sum);
        function.finish().expect("main is whole");
        let program = case.finish(main);
        assert_eq!(run_it(&program).exit, 60);
        let ops = ops(&program);
        assert!(ops.iter().any(|op| matches!(op, Op::MulChecked { .. })));
        assert!(ops.iter().any(|op| matches!(
            op,
            Op::ElemAddr {
                of: Lay::Leaf(Ty::I64),
                in_bounds: false,
                ..
            }
        )));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::Mul { no_wrap: false, .. }))
        );
        let memmove = symbol_named(&program, "memmove");
        let call = ops
            .iter()
            .find_map(|op| match op {
                Op::CallSymbol { symbol, args } if symbol.index() as usize == memmove => {
                    Some(args.clone())
                }
                _ => None,
            })
            .expect("a call of memmove");
        // C's memmove takes the destination first.
        assert!(matches!(
            call.as_slice(),
            [CArg::Leaf(_), CArg::Leaf(_), CArg::Leaf(_)]
        ));
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn an_array_too_large_to_count_in_bytes_is_none() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let word = case.lib.u64();
        let alloc = case.plan("memory.alloc_array", std::slice::from_ref(&word));
        let exit = case.plan("effects.exit", &[]);
        let option = case.option(Ty::Ptr);
        let (main, mut function, entry) = case.main();
        let huge = constant(&mut function, u64::MAX / 4);
        let got = emit(&alloc, &mut function, entry, &[vec![], vec![], vec![huge]]);
        let (block, _) = unwrap_some(option, &exit, &mut function, &got);
        let one = constant(&mut function, 1);
        exit_with(&exit, &mut function, block, one);
        function.finish().expect("main is whole");
        let program = case.finish(main);
        assert_eq!(run_it(&program).exit, 9);
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn null_cast_ptr_and_eq_ptr_are_moves_and_one_equal() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let (word, point) = (case.lib.u64(), case.lib.point());
        let null = case.plan("memory.null", std::slice::from_ref(&word));
        let cast = case.plan("memory.cast_ptr", &[word.clone(), point.clone()]);
        let eq = case.plan("memory.eq_ptr", std::slice::from_ref(&point));
        let exit = case.plan("effects.exit", &[]);
        let (main, mut function, entry) = case.main();
        let zero = emit(&null, &mut function, entry, &[vec![]]);
        assert_eq!(zero.leaves.len(), 1);
        let same = emit(
            &cast,
            &mut function,
            entry,
            &[vec![], vec![], zero.leaves.clone()],
        );
        assert_eq!(same.leaves, zero.leaves);
        let other = emit(&null, &mut function, entry, &[vec![]]);
        let equal = emit(
            &eq,
            &mut function,
            entry,
            &[vec![], same.leaves, other.leaves],
        );
        exit_on(&exit, &mut function, entry, equal.leaves[0]);
        function.finish().expect("main is whole");
        let program = case.finish(main);
        assert_eq!(run_it(&program).exit, 1);
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_record_of_two_leaves_is_two_stores_and_two_loads() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let point = case.lib.point();
        let types = std::slice::from_ref(&point);
        let alloc = case.plan("memory.alloc_cell", types);
        let write = case.plan("memory.write", types);
        let read = case.plan("memory.read", types);
        let free = case.plan("memory.free_cell", types);
        let exit = case.plan("effects.exit", &[]);
        let option = case.option(Ty::Ptr);
        let (main, mut function, entry) = case.main();
        let got = emit(&alloc, &mut function, entry, &[vec![], vec![]]);
        let (has, cell) = unwrap_some(option, &exit, &mut function, &got);
        let (x, y) = (constant(&mut function, 5), constant(&mut function, 37));
        emit(
            &write,
            &mut function,
            has,
            &[vec![], vec![cell], vec![], vec![x, y]],
        );
        let copy = emit(
            &read,
            &mut function,
            has,
            &[vec![], vec![cell], vec![], vec![], vec![], vec![]],
        );
        assert_eq!(copy.leaves.len(), 2);
        emit(
            &free,
            &mut function,
            has,
            &[vec![], vec![], vec![cell], vec![], vec![]],
        );
        let sum = function
            .op(Op::Add {
                a: copy.leaves[0],
                b: copy.leaves[1],
                no_wrap: false,
            })
            .expect("a sum")[0];
        exit_with(&exit, &mut function, has, sum);
        function.finish().expect("main is whole");
        let program = case.finish(main);
        assert_eq!(run_it(&program).exit, 42);
        let ops = ops(&program);
        let fields: Vec<u32> = ops
            .iter()
            .filter_map(|op| match op {
                Op::FieldAddr { field, .. } => Some(*field),
                _ => None,
            })
            .collect();
        assert_eq!(fields, vec![0, 1, 0, 1]);
        let loads = ops
            .iter()
            .filter(|op| matches!(op, Op::Load { .. }))
            .count();
        let stores = ops
            .iter()
            .filter(|op| matches!(op, Op::Store { .. }))
            .count();
        assert_eq!((loads, stores), (2, 2));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::SizeOf(Lay::Struct(_))))
        );
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn puts_writes_a_string_and_gives_no_leaf() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let puts = case.plan("effects.puts", &[]);
        let text = case.table.builder_mut().string(b"hello");
        let (main, mut function, entry) = case.main();
        let address = function.op(Op::ConstString(text)).expect("a string")[0];
        let done = emit(&puts, &mut function, entry, &[vec![], vec![address]]);
        assert!(done.leaves.is_empty());
        assert!(!done.ended);
        function.end(End::Return(Vec::new())).expect("the return");
        function.finish().expect("main is whole");
        let program = case.finish(main);
        let outcome = run_it(&program);
        assert_eq!(outcome.output, b"hello\n");
        assert_eq!(outcome.exit, 0);
        let puts = &program.symbols[symbol_named(&program, "puts")];
        assert_eq!(puts.params, vec![CType::Leaf(Ty::Ptr)]);
        assert_eq!(puts.result, Some(CType::Int));
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn exit_ends_the_block_with_its_status() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let exit = case.plan("effects.exit", &[]);
        let (main, mut function, entry) = case.main();
        let three = constant(&mut function, 3);
        exit_with(&exit, &mut function, entry, three);
        // Nothing may follow: the block has its end.
        assert!(function.op(Op::ConstI64(0)).is_err());
        function.finish().expect("main is whole");
        let program = case.finish(main);
        assert_eq!(run_it(&program).exit, 3);
        assert_eq!(program.functions[0].blocks[0].end, End::Unreachable);
        let exit = &program.symbols[symbol_named(&program, "exit")];
        assert_eq!(exit.params, vec![CType::Int]);
        assert_eq!(exit.result, None);
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_program_extern_is_a_symbol_with_the_c_types_of_its_leaves() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let putchar = case.plan(&format!("{MODULE}.putchar"), &[]);
        let (main, mut function, entry) = case.main();
        let letter = constant(&mut function, u64::from(b'A'));
        let done = emit(&putchar, &mut function, entry, &[vec![], vec![letter]]);
        // The `World` of the result has no leaf, so the C function gives none.
        assert!(done.leaves.is_empty());
        function.end(End::Return(Vec::new())).expect("the return");
        function.finish().expect("main is whole");
        let program = case.finish(main);
        let symbol = &program.symbols[symbol_named(&program, "putchar")];
        assert_eq!(symbol.params, vec![CType::Leaf(Ty::I64)]);
        assert_eq!(symbol.result, None);
        assert_eq!(run_it(&program).output, b"A");
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn an_extern_named_as_one_of_the_library_is_a_symbol_and_a_record_crosses_as_a_struct() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let read = case.plan(&format!("{MODULE}.read"), &[]);
        let (main, mut function, entry) = case.main();
        let (x, y, n) = (
            constant(&mut function, 1),
            constant(&mut function, 2),
            constant(&mut function, 3),
        );
        let got = emit(&read, &mut function, entry, &[vec![x, y], vec![n]]);
        assert_eq!(got.leaves.len(), 2);
        function.end(End::Return(Vec::new())).expect("the return");
        function.finish().expect("main is whole");
        let program = case.finish(main);
        let index = symbol_named(&program, "read");
        let symbol = &program.symbols[index];
        let Some(CType::Struct(point)) = symbol.result else {
            panic!("the result is not the struct of Point: {:?}", symbol.result);
        };
        assert_eq!(
            symbol.params,
            vec![CType::Struct(point), CType::Leaf(Ty::I64)]
        );
        assert_eq!(program.layouts[point.index() as usize].fields.len(), 2);
        let ops = ops(&program);
        assert!(ops.contains(&Op::CallSymbol {
            symbol: lus_backend::rir::SymbolId::new(index as u32),
            args: vec![CArg::Struct(point, vec![x, y]), CArg::Leaf(n)],
        }));
        // No load: `read` of another module is not the instruction.
        assert!(!ops.iter().any(|op| matches!(op, Op::Load { .. })));
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn one_c_name_with_two_prototypes_is_refused() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        case.plan("effects.puts", &[]);
        let other = case.try_plan(&format!("{MODULE}.puts"), &[]);
        assert!(
            matches!(other, Err(LowerError::SymbolHasTwoTypes { .. })),
            "{other:?}"
        );
        assert_eq!(other.err().map(|error| error.code()), Some(6006));
        // The same one again is the same symbol.
        case.plan("effects.puts", &[]);
        let count = case
            .table
            .builder()
            .program()
            .symbols
            .iter()
            .filter(|symbol| symbol.name == "puts")
            .count();
        assert_eq!(count, 1);
    });
}

#[test]
#[ignore = "waits for the externs table of the backend"]
fn a_call_with_the_wrong_leaves_is_an_error_and_no_panic() {
    with_library(|lib| {
        let mut case = Case::new(lib);
        let add = case.plan("machine.add_u64", &[]);
        let (_, mut function, entry) = case.main();
        let one = constant(&mut function, 1);
        let short = add.emit(&mut function, entry, &[vec![one], vec![one]]);
        assert!(matches!(short, Err(LowerError::Internal { .. })));
        let wide = add.emit(&mut function, entry, &[vec![one, one], vec![one], vec![]]);
        assert!(matches!(wide, Err(LowerError::Internal { .. })));
    });
}
