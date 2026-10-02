//! The table of externs (`lang.md` 5): each extern of the library that the
//! backend knows is written in place, and every other one is a C symbol.
//!
//! Each test declares, in the core, the externs it calls under the qualified
//! names of the library, plans the calls with the types a call would give,
//! writes them into a `main` by hand, verifies the program and runs it
//! through the interpreter.

use std::collections::BTreeMap;

use lus_backend::layout::Target;
use lus_backend::lower::LowerError;
use lus_backend::lower::erase::Presence;
use lus_backend::lower::externs::{ExternArg, ExternCall, Externs, Lowered, Plan, Row};
use lus_backend::lower::leaves::Leaves;
use lus_backend::rir::build::FunctionBuilder;
use lus_backend::rir::interp::{Outcome, Steps, run};
use lus_backend::rir::verify::verify;
use lus_backend::rir::{BlockId, CArg, CType, End, FuncId, Lay, Op, Program, Ty, ValueId};
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Class, GlobalId, Lvl, Name, Origin, TermId};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::term::{Place, Unfold, Written};
use lus_core::testing::Memory;
use lus_core::value::{Env, Value};

/// The core the tests plan against: the declarations of `memory.lus`, the
/// variants the externs give back, and the externs themselves under their
/// qualified names.
struct Core {
    /// The builder, which keeps the text of every name.
    m: Memory,
    cx: Cx,
    levels: LevelGraph,
    qualified: BTreeMap<GlobalId, String>,
    types: BTreeMap<&'static str, Value>,
}

/// The externs of the library the tests call, and a type of no interest for
/// each: the table reads only its name.
const LIBRARY: [&str; 20] = [
    "machine.lt_u64",
    "machine.eq_u64",
    "machine.add_u64",
    "machine.succ_u64",
    "machine.sub_u64",
    "machine.half_u64",
    "machine.add_u64_checked",
    "memory.alloc",
    "memory.alloc_array",
    "memory.resize_array",
    "memory.free",
    "memory.free_array",
    "memory.free_libc",
    "memory.split",
    "memory.join",
    "memory.whole",
    "memory.move_array",
    "memory.alloca",
    "effects.puts",
    "effects.exit",
];

impl Core {
    /// Every declaration, and the types the tests give by name: `u64`,
    /// `Str`, `Host`, `Ptr(u64)`, `Ref(u64)`, `Mut(u64)`, `Ref(Str)`,
    /// `Ref(Host)`, `Option(Ptr(u64))`, `Result(u64, Proof)`,
    /// `Result(Ptr(u64), Ptr(u64))`, `Bit` and `Pair`.
    fn new() -> Core {
        let mut m = Memory::new();
        let mut qualified = BTreeMap::new();
        for name in LIBRARY {
            let short = name.rsplit('.').next().unwrap_or(name);
            let word = m.u64_ty;
            let id =
                m.b.declare_global(short, word, None, Unfold::Opaque, GlobalKind::Extern);
            qualified.insert(id, name.to_string());
        }
        // The operators are found through the builtins.
        let one = m.b.sort_of(lus_core::term::SortClass::One);
        let host = m.b.declare("Host", one);
        let sort = m.b.sort();
        let t = m.b.written(Written::None, "T", sort);
        let option = m.b.declare_type("Option", &[t], &[]);
        m.b.declare_ctor(option, "None", &[], &[]);
        let tv = m.b.var(0);
        let value = m.b.written(Written::None, "value", tv);
        m.b.declare_ctor(option, "Some", &[value], &[]);
        let sort = m.b.sort();
        let t = m.b.written(Written::None, "T", sort);
        let sort = m.b.sort();
        let e = m.b.written(Written::None, "E", sort);
        let result = m.b.declare_type("Result", &[t, e], &[]);
        let tv = m.b.var(1);
        let value = m.b.written(Written::None, "value", tv);
        m.b.declare_ctor(result, "Ok", &[value], &[]);
        let ev = m.b.var(0);
        let reason = m.b.written(Written::None, "reason", ev);
        m.b.declare_ctor(result, "Error", &[reason], &[]);
        let proof = m.b.declare_type_of("Proof", &[], &[], Some(Class::Zero));
        m.b.declare_ctor(proof, "Mk", &[], &[]);
        let bit = m.b.declare_type_of("Bit", &[], &[], Some(Class::Many));
        m.b.declare_ctor(bit, "yes", &[], &[]);
        m.b.declare_ctor(bit, "no", &[], &[]);
        let pair = m.b.declare_type("Pair", &[], &[]);
        let word = m.u64_ty;
        let x = m.b.written(Written::None, "x", word);
        let word = m.u64_ty;
        let y = m.b.written(Written::None, "y", word);
        m.b.declare_ctor(pair, "pair", &[x, y], &[]);

        let mut terms: Vec<(&'static str, TermId)> = Vec::new();
        let word = m.u64_ty;
        terms.push(("u64", word));
        let text = m.b.global(m.str_type);
        terms.push(("Str", text));
        let token = m.b.global(host);
        terms.push(("Host", token));
        // Every address of a test points into the allocation `whole`.
        let alloc = m.b.global(m.whole);
        let ptr = m.ptr_of(word, m.heap, alloc);
        terms.push(("Ptr(u64)", ptr));
        let fixed = m.b.place(Place::Static);
        let reader = m.b.ref_ty(word, fixed);
        terms.push(("Ref(u64)", reader));
        let fixed = m.b.place(Place::Static);
        let writer = m.b.mut_ty(word, fixed);
        terms.push(("Mut(u64)", writer));
        let fixed = m.b.place(Place::Static);
        let string = m.b.ref_ty(text, fixed);
        terms.push(("Ref(Str)", string));
        let fixed = m.b.place(Place::Static);
        let lent_token = m.b.ref_ty(token, fixed);
        terms.push(("Ref(Host)", lent_token));
        let head = m.b.type_con(option);
        let maybe = m.b.app(head, &[ptr]);
        terms.push(("Option(Ptr(u64))", maybe));
        let head = m.b.type_con(result);
        let why = m.b.type_con(proof);
        let sum = m.b.app(head, &[word, why]);
        terms.push(("Result(u64, Proof)", sum));
        let head = m.b.type_con(result);
        let resized = m.b.app(head, &[ptr, ptr]);
        terms.push(("Result(Ptr(u64), Ptr(u64))", resized));
        let bit = m.b.type_con(bit);
        terms.push(("Bit", bit));
        let pair = m.b.type_con(pair);
        terms.push(("Pair", pair));
        let unit = m.b.declare_type_of("Unit", &[], &[], Some(Class::Many));
        m.b.declare_ctor(unit, "unit", &[], &[]);
        let unit = m.b.type_con(unit);
        terms.push(("Unit", unit));
        terms.push(("Place", m.place_ty));

        let levels = m.b.level_graph();
        let mut cx = m.b.take_cx();
        let mut types = BTreeMap::new();
        for (name, term) in terms {
            let value = eval(&cx, &Env::empty(), term).expect("a type evaluates");
            types.insert(name, value);
        }
        // `lt_u64`, `eq_u64`, `add_u64`, `sub_u64` and `half_u64` are the
        // operators of the checker, which the builtins name.
        let named = |qualified: &BTreeMap<GlobalId, String>, name: &str| {
            qualified
                .iter()
                .find(|(_, found)| *found == name)
                .map(|(id, _)| *id)
        };
        let builtins = cx.signature_mut().builtins_mut();
        builtins.lt_u64 = named(&qualified, "machine.lt_u64");
        builtins.eq_u64 = named(&qualified, "machine.eq_u64");
        builtins.add_u64 = named(&qualified, "machine.add_u64");
        builtins.sub_u64 = named(&qualified, "machine.sub_u64");
        builtins.half_u64 = named(&qualified, "machine.half_u64");
        Core {
            m,
            cx,
            levels,
            qualified,
            types,
        }
    }

    fn ty(&self, name: &str) -> Value {
        self.types
            .get(name)
            .cloned()
            .unwrap_or_else(|| panic!("no type {name}"))
    }

    fn global(&self, qualified: &str) -> GlobalId {
        self.qualified
            .iter()
            .find(|(_, name)| *name == qualified)
            .map(|(id, _)| *id)
            .unwrap_or_else(|| panic!("no extern {qualified}"))
    }

    /// Declares an extern of the program, not of the library.
    fn declare(&mut self, name: &str) -> GlobalId {
        let name_id = self.m.b.name(name);
        let ty = self
            .cx
            .store_mut()
            .add(lus_core::term::Term::U64(0), Origin::CHECKER);
        let id = self
            .cx
            .signature_mut()
            .add_global(lus_core::signature::GlobalDecl {
                name: name_id,
                ty,
                body: None,
                unfold: Unfold::Opaque,
                kind: GlobalKind::Extern,
            });
        self.qualified.insert(id, format!("program.{name}"));
        id
    }
}

/// One argument of a planned call: its presence, its type, and, for a
/// `Type` binder, the type given.
fn arg(presence: Presence, ty: Value, value: Option<Value>) -> ExternArg {
    ExternArg {
        presence,
        ty,
        value,
    }
}

/// The table of leaves, the table of externs, and the core they read.
struct Case {
    core: Core,
    table: Leaves,
    externs: Externs,
}

impl Case {
    fn new(core: Core) -> Case {
        let qualified = core.qualified.clone();
        let global_name = move |id: GlobalId| qualified.get(&id).cloned().unwrap_or_default();
        let externs = Externs::new(&core.cx, &global_name);
        Case {
            core,
            table: Leaves::new(),
            externs,
        }
    }

    fn try_plan(
        &mut self,
        id: GlobalId,
        args: &[ExternArg],
        result: &Value,
    ) -> Result<Plan, LowerError> {
        let call = ExternCall {
            extern_id: id,
            origin: Origin(1),
            depth: Lvl(0),
            args,
            result,
        };
        let b = &self.core.m.b;
        let names = |name: Name| b.text(name);
        self.externs.plan(
            &mut self.core.cx,
            &mut self.core.levels,
            &names,
            &mut self.table,
            &call,
        )
    }

    /// Plans a call of an extern of the library.
    fn plan(&mut self, qualified: &str, args: &[ExternArg], result: &str) -> Plan {
        let id = self.core.global(qualified);
        let result = self.core.ty(result);
        self.try_plan(id, args, &result)
            .unwrap_or_else(|error| panic!("{qualified} is planned: {error:?}"))
    }

    /// An argument that holds nothing at runtime.
    fn erased(&self) -> ExternArg {
        arg(Presence::Erased, self.core.ty("u64"), None)
    }

    /// A `Type` argument.
    fn of_type(&self, name: &str) -> ExternArg {
        arg(
            Presence::Erased,
            self.core.ty("u64"),
            Some(self.core.ty(name)),
        )
    }

    /// A runtime argument of that type.
    fn runtime(&self, name: &str) -> ExternArg {
        arg(Presence::Leaves, self.core.ty(name), None)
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

    /// The variant a type is, and the number of each constructor by name.
    fn variant(&mut self, name: &str) -> (lus_backend::rir::VariantId, BTreeMap<String, u32>) {
        let ty = self.core.ty(name);
        let b = &self.core.m.b;
        let names = |name: Name| b.text(name);
        let leaves = self
            .table
            .leaves_of(
                &mut self.core.cx,
                &mut self.core.levels,
                &names,
                Lvl(0),
                &ty,
            )
            .expect("the type has leaves");
        let [Ty::Variant(id)] = leaves[..] else {
            panic!("{name} is no variant");
        };
        let def = self
            .table
            .builder()
            .program()
            .variant(id)
            .expect("the variant")
            .clone();
        let numbers = def
            .ctors
            .iter()
            .enumerate()
            .map(|(number, ctor)| (ctor.name.clone(), number as u32))
            .collect();
        (id, numbers)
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

/// `exit(host, status)`, planned.
fn exit_plan(case: &mut Case) -> Plan {
    let host = arg(Presence::Leaves, case.core.ty("Ref(Host)"), None);
    let status = case.runtime("u64");
    case.plan("effects.exit", &[host, status], "Unit")
}

/// Ends a block with `exit(status)`.
fn exit_with(exit: &Plan, function: &mut FunctionBuilder<'_>, at: BlockId, status: ValueId) {
    let done = emit(exit, function, at, &[vec![], vec![status]]);
    assert!(done.ended);
    assert!(done.leaves.is_empty());
}

#[test]
fn every_row_is_found_by_its_name_and_a_program_extern_is_none() {
    let mut core = Core::new();
    let own = core.declare("puts");
    let case = Case::new(core);
    // The library of this file declares no `Ref`: its rows are the ones of
    // the library where a place is read and written by the lowering of the
    // body (`lang.md` 2.10).
    let rows: Vec<Row> = Row::all().filter(|row| row.in_library(false)).collect();
    for row in &rows {
        let id = case.core.global(row.qualified_name());
        assert_eq!(case.externs.row(id), Some(*row), "{}", row.qualified_name());
    }
    assert_eq!(case.externs.row(own), None);
    // The reads, the writes and the addresses of cells are rows only where
    // an address is a `Ref`, and the casts and the null address are none.
    let names: Vec<&str> = rows.iter().map(|row| row.qualified_name()).collect();
    for gone in ["memory.read", "memory.write", "memory.at", "memory.null"] {
        assert!(!names.contains(&gone), "{gone}");
    }
    let with_refs: Vec<&str> = Row::all()
        .filter(|row| row.in_library(true))
        .map(Row::qualified_name)
        .collect();
    for (name, there) in [
        ("memory.read", true),
        ("memory.set_at", true),
        ("memory.slice", true),
        ("memory.split", false),
        ("memory.whole", false),
    ] {
        assert_eq!(with_refs.contains(&name), there, "{name}");
    }
}

#[test]
fn the_operators_are_one_instruction_each_and_do_not_wrap() {
    let mut case = Case::new(Core::new());
    let word = || arg(Presence::Leaves, Value::U64(0), None);
    let proof = || arg(Presence::Erased, Value::U64(0), None);
    let add = case.plan("machine.add_u64", &[word(), word(), proof()], "u64");
    let sub = case.plan("machine.sub_u64", &[word(), word(), proof()], "u64");
    let succ = case.plan("machine.succ_u64", &[word(), proof()], "u64");
    let half = case.plan("machine.half_u64", &[word()], "u64");
    let less = case.plan("machine.lt_u64", &[word(), word()], "Bit");
    let exit = exit_plan(&mut case);
    let (main, mut function, entry) = case.main();
    let (a, b) = (constant(&mut function, 40), constant(&mut function, 4));
    let sum = emit(&add, &mut function, entry, &[vec![a], vec![b], vec![]]);
    let diff = emit(
        &sub,
        &mut function,
        entry,
        &[sum.leaves.clone(), vec![b], vec![]],
    );
    let next = emit(&succ, &mut function, entry, &[diff.leaves.clone(), vec![]]);
    let halved = emit(
        &half,
        &mut function,
        entry,
        std::slice::from_ref(&next.leaves),
    );
    let small = emit(&less, &mut function, entry, &[vec![b], vec![a]]);
    assert_eq!(small.leaves.len(), 1);
    exit_with(&exit, &mut function, entry, halved.leaves[0]);
    function.finish().expect("main is whole");
    let program = case.finish(main);
    // (40 + 4 - 4 + 1) / 2 is 20.
    assert_eq!(run_it(&program).exit, 20);
    let ops = ops(&program);
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::Add { no_wrap: true, .. }))
    );
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::Sub { no_wrap: true, .. }))
    );
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::ShiftRight { by: 1, .. }))
    );
    assert!(ops.iter().any(|op| matches!(op, Op::Less { .. })));
}

#[test]
fn add_u64_checked_builds_the_programs_result() {
    for (a, b, status) in [(2, 3, 5), (u64::MAX, 1, 99)] {
        let mut case = Case::new(Core::new());
        let checked = case.plan(
            "machine.add_u64_checked",
            &[case.runtime("u64"), case.runtime("u64")],
            "Result(u64, Proof)",
        );
        let exit = exit_plan(&mut case);
        let (result, numbers) = case.variant("Result(u64, Proof)");
        let (main, mut function, entry) = case.main();
        let (x, y) = (constant(&mut function, a), constant(&mut function, b));
        let got = emit(&checked, &mut function, entry, &[vec![x], vec![y]]);
        let (ok, held) = function.block(&[Ty::I64]).expect("a block");
        exit_with(&exit, &mut function, ok, held[0]);
        let (error, _) = function.block(&[]).expect("a block");
        let over = constant(&mut function, 99);
        exit_with(&exit, &mut function, error, over);
        function.at(got.block).expect("back");
        function
            .end(End::Switch {
                on: got.leaves[0],
                arms: vec![(numbers["Ok"], ok), (numbers["Error"], error)],
            })
            .expect("the switch");
        function.finish().expect("main is whole");
        let program = case.finish(main);
        assert_eq!(run_it(&program).exit, status);
        assert!(ops(&program).iter().any(|op| matches!(
            op,
            Op::Make { variant, .. } if *variant == result
        )));
    }
}

/// `alloc(u64, heap)` or `alloc_array(u64, heap, count)`, then a switch on
/// the `Option`: `None` exits with 1, and `Some` gives the block and the
/// address.
fn allocated(
    function: &mut FunctionBuilder<'_>,
    at: BlockId,
    plan: &Plan,
    args: &[Vec<ValueId>],
    exit: &Plan,
    numbers: &BTreeMap<String, u32>,
) -> (BlockId, ValueId) {
    let got = emit(plan, function, at, args);
    let (some, fields) = function.block(&[Ty::Ptr]).expect("a block");
    let (none, _) = function.block(&[]).expect("a block");
    let one = constant(function, 1);
    exit_with(exit, function, none, one);
    function.at(got.block).expect("back");
    function
        .end(End::Switch {
            on: got.leaves[0],
            arms: vec![(numbers["None"], none), (numbers["Some"], some)],
        })
        .expect("the switch");
    function.at(some).expect("the address");
    (some, fields[0])
}

#[test]
fn a_cell_is_malloc_of_its_size_tested_against_null_and_freed() {
    let mut case = Case::new(Core::new());
    let alloc = case.plan(
        "memory.alloc",
        &[case.of_type("u64"), case.erased()],
        "Option(Ptr(u64))",
    );
    let free = case.plan(
        "memory.free",
        &[
            case.of_type("u64"),
            case.erased(),
            case.runtime("Ptr(u64)"),
            case.erased(),
        ],
        "Unit",
    );
    let exit = exit_plan(&mut case);
    let (_, numbers) = case.variant("Option(Ptr(u64))");
    let (main, mut function, entry) = case.main();
    let (has, cell) = allocated(
        &mut function,
        entry,
        &alloc,
        &[vec![], vec![]],
        &exit,
        &numbers,
    );
    let value = constant(&mut function, 42);
    function
        .op(Op::Store {
            to: cell,
            value,
            volatile: false,
            unaligned: false,
        })
        .expect("a store");
    let read = function
        .op(Op::Load {
            from: cell,
            ty: Ty::I64,
            volatile: false,
            unaligned: false,
        })
        .expect("a load")[0];
    let freed = emit(
        &free,
        &mut function,
        has,
        &[vec![], vec![], vec![cell], vec![]],
    );
    assert!(freed.leaves.is_empty());
    exit_with(&exit, &mut function, has, read);
    function.finish().expect("main is whole");
    let program = case.finish(main);
    assert_eq!(run_it(&program).exit, 42);
    let malloc = &program.symbols[symbol_named(&program, "malloc")];
    assert_eq!(malloc.params, vec![CType::Leaf(Ty::I64)]);
    assert_eq!(malloc.result, Some(CType::Leaf(Ty::Ptr)));
    let free = &program.symbols[symbol_named(&program, "free")];
    assert_eq!(free.params, vec![CType::Leaf(Ty::Ptr)]);
    let ops = ops(&program);
    assert!(ops.contains(&Op::SizeOf(Lay::Leaf(Ty::I64))));
    assert!(ops.contains(&Op::ConstNull));
}

#[test]
fn an_array_is_malloc_of_the_checked_product_and_too_large_a_count_is_none() {
    for (count, status) in [(3, 7), (u64::MAX, 1)] {
        let mut case = Case::new(Core::new());
        let alloc = case.plan(
            "memory.alloc_array",
            &[case.of_type("u64"), case.erased(), case.runtime("u64")],
            "Option(Ptr(u64))",
        );
        let free = case.plan(
            "memory.free_array",
            &[
                case.of_type("u64"),
                case.erased(),
                case.erased(),
                case.runtime("Ptr(u64)"),
                case.erased(),
            ],
            "Unit",
        );
        let exit = exit_plan(&mut case);
        let (_, numbers) = case.variant("Option(Ptr(u64))");
        let (main, mut function, entry) = case.main();
        let many = constant(&mut function, count);
        let (has, block) = allocated(
            &mut function,
            entry,
            &alloc,
            &[vec![], vec![], vec![many]],
            &exit,
            &numbers,
        );
        emit(
            &free,
            &mut function,
            has,
            &[vec![], vec![], vec![], vec![block], vec![]],
        );
        let seven = constant(&mut function, 7);
        exit_with(&exit, &mut function, has, seven);
        function.finish().expect("main is whole");
        let program = case.finish(main);
        assert_eq!(run_it(&program).exit, status);
        assert!(
            ops(&program)
                .iter()
                .any(|op| matches!(op, Op::MulChecked { .. }))
        );
    }
}

#[test]
fn resize_is_realloc_of_the_checked_product_and_gives_the_block_back_on_failure() {
    let mut case = Case::new(Core::new());
    let resize = case.plan(
        "memory.resize_array",
        &[
            case.of_type("u64"),
            case.erased(),
            case.erased(),
            case.runtime("Ptr(u64)"),
            case.runtime("u64"),
            case.erased(),
        ],
        "Result(Ptr(u64), Ptr(u64))",
    );
    let (result, _) = case.variant("Result(Ptr(u64), Ptr(u64))");
    let (main, mut function, entry) = case.main();
    let block = function.op(Op::ConstNull).expect("an address")[0];
    let count = constant(&mut function, 4);
    let got = emit(
        &resize,
        &mut function,
        entry,
        &[vec![], vec![], vec![], vec![block], vec![count], vec![]],
    );
    assert_eq!(got.leaves.len(), 1);
    function.at(got.block).expect("the join");
    function.end(End::Return(Vec::new())).expect("the return");
    function.finish().expect("main is whole");
    let program = case.finish(main);
    let realloc = &program.symbols[symbol_named(&program, "realloc")];
    assert_eq!(
        realloc.params,
        vec![CType::Leaf(Ty::Ptr), CType::Leaf(Ty::I64)]
    );
    assert_eq!(realloc.result, Some(CType::Leaf(Ty::Ptr)));
    let ops = ops(&program);
    assert!(ops.iter().any(|op| matches!(op, Op::MulChecked { .. })));
    // `Ok` of the new address and of the block kept, `Error` of the old one.
    let made: Vec<u32> = ops
        .iter()
        .filter_map(|op| match op {
            Op::Make {
                variant,
                ctor,
                fields,
            } if *variant == result && fields.len() == 1 => Some(*ctor),
            _ => None,
        })
        .collect();
    assert_eq!(made, vec![0, 0, 1]);
}

/// The address of element `index` of the array of `u64` at `base`.
fn element(function: &mut FunctionBuilder<'_>, base: ValueId, index: u64) -> ValueId {
    let index = constant(function, index);
    function
        .op(Op::ElemAddr {
            base,
            of: Lay::Leaf(Ty::I64),
            index,
            in_bounds: true,
        })
        .expect("an element")[0]
}

fn store(function: &mut FunctionBuilder<'_>, to: ValueId, value: u64) {
    let value = constant(function, value);
    function
        .op(Op::Store {
            to,
            value,
            volatile: false,
            unaligned: false,
        })
        .expect("a store");
}

fn load(function: &mut FunctionBuilder<'_>, from: ValueId) -> ValueId {
    function
        .op(Op::Load {
            from,
            ty: Ty::I64,
            volatile: false,
            unaligned: false,
        })
        .expect("a load")[0]
}

/// A switch on a `Result(Ptr(u64), Ptr(u64))`: the block of `.Ok` with its
/// address, and the block of `.Error` with its own.
fn on_result(
    function: &mut FunctionBuilder<'_>,
    got: &Lowered,
    numbers: &BTreeMap<String, u32>,
) -> ((BlockId, ValueId), (BlockId, ValueId)) {
    let (ok, kept) = function.block(&[Ty::Ptr]).expect("a block");
    let (error, same) = function.block(&[Ty::Ptr]).expect("a block");
    function.at(got.block).expect("back");
    function
        .end(End::Switch {
            on: got.leaves[0],
            arms: vec![(numbers["Ok"], ok), (numbers["Error"], error)],
        })
        .expect("the switch");
    ((ok, kept[0]), (error, same[0]))
}

/// `alloc_array`, `resize_array` and `free_array` of `u64`, planned.
fn array_plans(case: &mut Case) -> (Plan, Plan, Plan) {
    let alloc = case.plan(
        "memory.alloc_array",
        &[case.of_type("u64"), case.erased(), case.runtime("u64")],
        "Option(Ptr(u64))",
    );
    let resize = case.plan(
        "memory.resize_array",
        &[
            case.of_type("u64"),
            case.erased(),
            case.erased(),
            case.runtime("Ptr(u64)"),
            case.runtime("u64"),
            case.erased(),
        ],
        "Result(Ptr(u64), Ptr(u64))",
    );
    let free = case.plan(
        "memory.free_array",
        &[
            case.of_type("u64"),
            case.erased(),
            case.erased(),
            case.runtime("Ptr(u64)"),
            case.erased(),
        ],
        "Unit",
    );
    (alloc, resize, free)
}

#[test]
fn resize_runs_keeps_the_prefix_and_to_zero_bytes_is_malloc_of_zero() {
    // buf = alloc_array(u64, 2); buf[0] = 11; buf[1] = 22;
    // grown = resize_array(buf, 4): its cells 0 and 1 kept, cell 3 written 5;
    // none = resize_array(grown, 0): `malloc(0)`, then `free(grown)`
    // (`lang.md` 4.2 and 5); free_array(none); exit(22 + 5).
    let mut case = Case::new(Core::new());
    let (alloc, resize, free) = array_plans(&mut case);
    let exit = exit_plan(&mut case);
    let (_, options) = case.variant("Option(Ptr(u64))");
    let (_, results) = case.variant("Result(Ptr(u64), Ptr(u64))");
    let (main, mut function, entry) = case.main();
    let two = constant(&mut function, 2);
    let (has, buf) = allocated(
        &mut function,
        entry,
        &alloc,
        &[vec![], vec![], vec![two]],
        &exit,
        &options,
    );
    let first = element(&mut function, buf, 0);
    store(&mut function, first, 11);
    let second = element(&mut function, buf, 1);
    store(&mut function, second, 22);
    let four = constant(&mut function, 4);
    let got = emit(
        &resize,
        &mut function,
        has,
        &[vec![], vec![], vec![], vec![buf], vec![four], vec![]],
    );
    let ((grown, wide), (lost, _)) = on_result(&mut function, &got, &results);
    function.at(lost).expect("the failure");
    let status = constant(&mut function, 2);
    exit_with(&exit, &mut function, lost, status);
    function.at(grown).expect("the grown block");
    let kept = element(&mut function, wide, 1);
    let kept = load(&mut function, kept);
    let last = element(&mut function, wide, 3);
    store(&mut function, last, 5);
    let last = load(&mut function, last);
    let zero = constant(&mut function, 0);
    let got = emit(
        &resize,
        &mut function,
        grown,
        &[vec![], vec![], vec![], vec![wide], vec![zero], vec![]],
    );
    let ((emptied, none), (lost, _)) = on_result(&mut function, &got, &results);
    function.at(lost).expect("the failure");
    let status = constant(&mut function, 3);
    exit_with(&exit, &mut function, lost, status);
    function.at(emptied).expect("the empty block");
    emit(
        &free,
        &mut function,
        emptied,
        &[vec![], vec![], vec![], vec![none], vec![]],
    );
    let sum = function
        .op(Op::Add {
            a: kept,
            b: last,
            no_wrap: true,
        })
        .expect("a sum")[0];
    exit_with(&exit, &mut function, emptied, sum);
    function.finish().expect("main is whole");
    let program = case.finish(main);
    // The interpreter frees what `realloc` moved from and what `free` took,
    // so a block used after either, or freed twice, stops the run.
    assert_eq!(run_it(&program).exit, 27);
    let ops = ops(&program);
    let calls = |name: &str| {
        ops.iter()
            .filter(|op| {
                matches!(op, Op::CallSymbol { symbol, .. }
                if program.symbols[symbol.index() as usize].name == name)
            })
            .count()
    };
    // Each resize is a `realloc` for a size that is not zero and a
    // `malloc(0)` then a `free` for one that is: the size is tested first,
    // so no `realloc` is asked for zero bytes.
    assert_eq!(calls("realloc"), 2);
    assert_eq!(calls("malloc"), 3);
    assert_eq!(calls("free"), 3);
}

#[test]
fn resize_past_what_a_word_counts_gives_the_same_block_with_its_content() {
    // buf = alloc_array(u64, 1); buf[0] = 9;
    // resize_array(buf, u64::MAX) overflows: `.Error(buf)`, and buf[0] is 9.
    let mut case = Case::new(Core::new());
    let (alloc, resize, free) = array_plans(&mut case);
    let exit = exit_plan(&mut case);
    let (_, options) = case.variant("Option(Ptr(u64))");
    let (_, results) = case.variant("Result(Ptr(u64), Ptr(u64))");
    let (main, mut function, entry) = case.main();
    let one = constant(&mut function, 1);
    let (has, buf) = allocated(
        &mut function,
        entry,
        &alloc,
        &[vec![], vec![], vec![one]],
        &exit,
        &options,
    );
    let first = element(&mut function, buf, 0);
    store(&mut function, first, 9);
    let many = constant(&mut function, u64::MAX);
    let got = emit(
        &resize,
        &mut function,
        has,
        &[vec![], vec![], vec![], vec![buf], vec![many], vec![]],
    );
    let ((grown, _), (same, back)) = on_result(&mut function, &got, &results);
    function.at(grown).expect("the success");
    let status = constant(&mut function, 2);
    exit_with(&exit, &mut function, grown, status);
    function.at(same).expect("the error block");
    let first = element(&mut function, back, 0);
    let value = load(&mut function, first);
    emit(
        &free,
        &mut function,
        same,
        &[vec![], vec![], vec![], vec![back], vec![]],
    );
    exit_with(&exit, &mut function, same, value);
    function.finish().expect("main is whole");
    let program = case.finish(main);
    assert_eq!(run_it(&program).exit, 9);
}

#[test]
fn split_moves_the_left_and_addresses_the_right_and_join_and_whole_are_moves() {
    let mut case = Case::new(Core::new());
    let split = case.plan(
        "memory.split",
        &[
            case.of_type("u64"),
            case.erased(),
            case.erased(),
            case.erased(),
            case.runtime("Ptr(u64)"),
            case.runtime("u64"),
            case.erased(),
        ],
        "Pair",
    );
    let mut join_args = vec![case.of_type("u64")];
    join_args.extend((0..5).map(|_| case.erased()));
    join_args.push(case.runtime("Ptr(u64)"));
    join_args.push(case.runtime("Ptr(u64)"));
    let join = case.plan("memory.join", &join_args, "Ptr(u64)");
    let whole = case.plan(
        "memory.whole",
        &[
            case.of_type("u64"),
            case.erased(),
            case.erased(),
            case.runtime("Ptr(u64)"),
        ],
        "Ptr(u64)",
    );
    let (main, mut function, entry) = case.main();
    let base = function.op(Op::ConstNull).expect("an address")[0];
    let at = constant(&mut function, 2);
    let parts = emit(
        &split,
        &mut function,
        entry,
        &[vec![], vec![], vec![], vec![], vec![base], vec![at], vec![]],
    );
    let [left, right] = parts.leaves[..] else {
        panic!("split gives two addresses: {:?}", parts.leaves);
    };
    assert_eq!(left, base);
    let mut args: Vec<Vec<ValueId>> = vec![vec![]; 6];
    args.push(vec![left]);
    args.push(vec![right]);
    let joined = emit(&join, &mut function, entry, &args);
    assert_eq!(joined.leaves, vec![left]);
    let again = emit(
        &whole,
        &mut function,
        entry,
        &[vec![], vec![], vec![], vec![left]],
    );
    assert_eq!(again.leaves, vec![left]);
    function.end(End::Return(Vec::new())).expect("the return");
    function.finish().expect("main is whole");
    let program = case.finish(main);
    let ops = ops(&program);
    assert!(ops.iter().any(|op| matches!(
        op,
        Op::ElemAddr {
            in_bounds: true,
            of: Lay::Leaf(Ty::I64),
            ..
        }
    )));
}

#[test]
fn alloca_is_an_array_on_the_stack_and_move_array_is_memmove_of_the_product() {
    let mut case = Case::new(Core::new());
    let alloca = case.plan(
        "memory.alloca",
        &[case.of_type("u64"), case.runtime("u64")],
        "Ptr(u64)",
    );
    let move_args = [
        case.of_type("u64"),
        case.erased(),
        case.runtime("u64"),
        case.erased(),
        case.erased(),
        case.runtime("Mut(u64)"),
        case.runtime("Mut(u64)"),
        case.erased(),
        case.erased(),
    ];
    let moved = case.plan("memory.move_array", &move_args, "Unit");
    let exit = exit_plan(&mut case);
    let (main, mut function, entry) = case.main();
    let two = constant(&mut function, 2);
    let src = emit(&alloca, &mut function, entry, &[vec![], vec![two]]).leaves[0];
    let dst = emit(&alloca, &mut function, entry, &[vec![], vec![two]]).leaves[0];
    let (five, six) = (constant(&mut function, 5), constant(&mut function, 6));
    let zero = constant(&mut function, 0);
    let one = constant(&mut function, 1);
    for (index, value) in [(zero, five), (one, six)] {
        let at = function
            .op(Op::ElemAddr {
                base: src,
                of: Lay::Leaf(Ty::I64),
                index,
                in_bounds: true,
            })
            .expect("an address")[0];
        function
            .op(Op::Store {
                to: at,
                value,
                volatile: false,
                unaligned: false,
            })
            .expect("a store");
    }
    let mut args: Vec<Vec<ValueId>> = vec![vec![], vec![], vec![two], vec![], vec![]];
    args.push(vec![src]);
    args.push(vec![dst]);
    args.push(vec![]);
    args.push(vec![]);
    emit(&moved, &mut function, entry, &args);
    let at = function
        .op(Op::ElemAddr {
            base: dst,
            of: Lay::Leaf(Ty::I64),
            index: one,
            in_bounds: true,
        })
        .expect("an address")[0];
    let got = function
        .op(Op::Load {
            from: at,
            ty: Ty::I64,
            volatile: false,
            unaligned: false,
        })
        .expect("a load")[0];
    exit_with(&exit, &mut function, entry, got);
    function.finish().expect("main is whole");
    let program = case.finish(main);
    assert_eq!(run_it(&program).exit, 6);
    let ops = ops(&program);
    assert!(ops.iter().any(|op| matches!(op, Op::Alloca { .. })));
    let memmove = &program.symbols[symbol_named(&program, "memmove")];
    // `memmove(void *, const void *, size_t)`.
    assert_eq!(
        memmove.params,
        vec![CType::Leaf(Ty::Ptr), CType::ConstPtr, CType::Leaf(Ty::I64)]
    );
}

#[test]
fn puts_writes_a_string_and_the_host_is_no_leaf() {
    let mut case = Case::new(Core::new());
    let host = arg(Presence::Leaves, case.core.ty("Ref(Host)"), None);
    let text = case.runtime("Ref(Str)");
    let puts = case.plan("effects.puts", &[host, text], "Unit");
    let exit = exit_plan(&mut case);
    let bytes = case.table.builder_mut().string(b"hello");
    let (main, mut function, entry) = case.main();
    let address = function.op(Op::ConstString(bytes)).expect("a string")[0];
    let done = emit(&puts, &mut function, entry, &[vec![], vec![address]]);
    assert!(done.leaves.is_empty());
    assert!(!done.ended);
    let three = constant(&mut function, 3);
    exit_with(&exit, &mut function, entry, three);
    // Nothing may follow `exit`: the block has its end.
    assert!(function.op(Op::ConstI64(0)).is_err());
    function.finish().expect("main is whole");
    let program = case.finish(main);
    let outcome = run_it(&program);
    assert_eq!(outcome.output, b"hello\n");
    assert_eq!(outcome.exit, 3);
    let puts = &program.symbols[symbol_named(&program, "puts")];
    // `puts(const char *)`: C reads the text and never writes it.
    assert_eq!(puts.params, vec![CType::ConstPtr]);
    assert_eq!(puts.result, Some(CType::Int));
    let exit = &program.symbols[symbol_named(&program, "exit")];
    assert_eq!(exit.params, vec![CType::Int]);
}

#[test]
fn the_hidden_place_before_a_lend_parameter_is_not_counted() {
    // `puts(host: Ref Host, text: Ref Str)` is, in the core, four binders:
    // a hidden `c: 0 Place` before each lend written with a type
    // (`lang.md` 4.6). The table reads the two the library writes.
    let mut case = Case::new(Core::new());
    let hidden = case.core.ty("Place");
    let place = || arg(Presence::Erased, hidden.clone(), None);
    let args = [
        place(),
        arg(Presence::Leaves, case.core.ty("Ref(Host)"), None),
        place(),
        case.runtime("Ref(Str)"),
    ];
    let puts = case.plan("effects.puts", &args, "Unit");
    let exit = case.plan(
        "effects.exit",
        &[
            place(),
            arg(Presence::Leaves, case.core.ty("Ref(Host)"), None),
            case.runtime("u64"),
        ],
        "Unit",
    );
    let bytes = case.table.builder_mut().string(b"hidden");
    let (main, mut function, entry) = case.main();
    let address = function.op(Op::ConstString(bytes)).expect("a string")[0];
    // One list of leaves for each binder, the hidden ones counted.
    assert!(matches!(
        puts.emit(&mut function, entry, &[vec![], vec![address]]),
        Err(LowerError::Internal { .. })
    ));
    emit(
        &puts,
        &mut function,
        entry,
        &[vec![], vec![], vec![], vec![address]],
    );
    let four = constant(&mut function, 4);
    let done = emit(&exit, &mut function, entry, &[vec![], vec![], vec![four]]);
    assert!(done.ended);
    function.finish().expect("main is whole");
    let program = case.finish(main);
    let outcome = run_it(&program);
    assert_eq!(outcome.output, b"hidden\n");
    assert_eq!(outcome.exit, 4);
}

#[test]
fn a_program_extern_crosses_a_lend_and_a_pointer_as_addresses_and_a_token_as_nothing() {
    let mut core = Core::new();
    let own = core.declare("store");
    let mut case = Case::new(core);
    let args = [
        arg(Presence::Leaves, case.core.ty("Ref(Host)"), None),
        case.runtime("Ref(u64)"),
        case.runtime("Mut(u64)"),
        case.runtime("Ptr(u64)"),
        case.runtime("Pair"),
        case.erased(),
    ];
    let result = case.core.ty("u64");
    let plan = case.try_plan(own, &args, &result).expect("a symbol");
    let (main, mut function, entry) = case.main();
    let null = function.op(Op::ConstNull).expect("an address")[0];
    let (x, y) = (constant(&mut function, 1), constant(&mut function, 2));
    let got = emit(
        &plan,
        &mut function,
        entry,
        &[
            vec![],
            vec![null],
            vec![null],
            vec![null],
            vec![x, y],
            vec![],
        ],
    );
    assert_eq!(got.leaves.len(), 1);
    function.end(End::Return(Vec::new())).expect("the return");
    function.finish().expect("main is whole");
    let program = case.finish(main);
    let symbol = &program.symbols[symbol_named(&program, "store")];
    // A reader is `const u64 *`, a writer and a `Ptr` are `u64 *`.
    let [
        CType::ConstPtr,
        CType::Leaf(Ty::Ptr),
        CType::Leaf(Ty::Ptr),
        CType::Struct(pair),
    ] = symbol.params[..]
    else {
        panic!("{:?}", symbol.params);
    };
    assert_eq!(symbol.result, Some(CType::Leaf(Ty::I64)));
    assert!(ops(&program).iter().any(|op| matches!(
        op,
        Op::CallSymbol { args, .. } if args.last() == Some(&CArg::Struct(pair, vec![x, y]))
    )));
}

#[test]
fn one_c_name_with_two_prototypes_is_refused_and_const_counts() {
    let mut core = Core::new();
    let reads = core.declare("peek");
    let writes = core.declare("peek");
    let mut case = Case::new(core);
    let result = case.core.ty("u64");
    let reader = [case.runtime("Ref(u64)")];
    let writer = [case.runtime("Mut(u64)")];
    case.try_plan(reads, &reader, &result).expect("the first");
    // `const u64 *` and `u64 *` are two prototypes (`lang.md` 5).
    let other = case.try_plan(writes, &writer, &result);
    let Err(LowerError::SymbolHasTwoTypes { first, second, .. }) = &other else {
        panic!("{other:?}");
    };
    // The error carries the two prototypes apart, so its message does too.
    assert_eq!(first.0, vec![CType::ConstPtr]);
    assert_eq!(second.0, vec![CType::Leaf(Ty::Ptr)]);
    assert_ne!(first, second);
    assert_eq!(other.err().map(|error| error.code()), Some(6006));
    // The same one again is the same symbol.
    case.try_plan(reads, &reader, &result).expect("the same");
    let count = case
        .table
        .builder()
        .program()
        .symbols
        .iter()
        .filter(|symbol| symbol.name == "peek")
        .count();
    assert_eq!(count, 1);
}

#[test]
fn a_call_with_the_wrong_leaves_is_an_error_and_no_panic() {
    let mut case = Case::new(Core::new());
    let add = case.plan(
        "machine.add_u64",
        &[case.runtime("u64"), case.runtime("u64"), case.erased()],
        "u64",
    );
    let (_, mut function, entry) = case.main();
    let one = constant(&mut function, 1);
    let short = add.emit(&mut function, entry, &[vec![one], vec![one]]);
    assert!(matches!(short, Err(LowerError::Internal { .. })));
    let wide = add.emit(&mut function, entry, &[vec![one, one], vec![one], vec![]]);
    assert!(matches!(wide, Err(LowerError::Internal { .. })));
}
