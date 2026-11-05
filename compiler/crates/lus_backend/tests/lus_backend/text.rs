//! The text form of the runtime IR, both ways.
//!
//! Each program below is written in the text form, read, printed again and
//! read once more, so that both conversions are checked. The printed form goes
//! to a snapshot under `tests/snapshots/rir/`. Run the tests with `LUS_BLESS=1`
//! to write those files.

use std::path::PathBuf;

use lus_backend::rir::build::Builder;
use lus_backend::rir::parse::{MOST_ARRAY_DEPTH, parse_program};
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{
    CArg, CType, Compare, CtorDef, Datum, End, FunctionFacts, Inlining, IntOp, Lay, Op, ParamFacts,
    Ty, Wrap,
};

/// Every instruction and every end of a block, in one program.
const EVERY_OP: &str = r#"variant Decision { yes; no; }
variant OptionI64 { some(i64); none; }
variant Small { number(i8); piece(byte); }
variant OptionI16 { some(i16); none; }
variant OptionI8 { some(i8); none; }
layout Node = struct { i64, ptr }
layout Raw = struct { i8, byte, [byte; 6], i64 }
layout Mixed = struct { i8, i16, i32, i64 }
layout Packed = struct { i8, unaligned i32, [unaligned i16; 2], unaligned Node }
symbol puts(ptr) -> int
symbol pair(i64) -> Node
symbol take(Node)
string s0 = "found\n"
data d0: Mixed = { i8 200, i16 60000, i32 4000000000, 7 }

function every(v0: ptr, v1: i64) -> (i64) cycle 0 {
b0(v0: ptr, v1: i64):
    v2 = const 3
    v3 = null
    v4 = string s0
    v5 = code start
    v6 = sizeof Node
    v7 = int add i64 v1, v2
    v8 = int addnuw i64 v1, v2
    v9 = int truncated_difference i64 v1, v2
    v10 = int subnuw i64 v1, v2
    v11 = int mul i64 v1, v2
    v12 = int mulnuw i64 v1, v2
    v13 = int lshr i64 v1, v2
    v14 = checked add i64 v1, v2 : OptionI64
    v15 = checked mul i64 v1, v2 : OptionI64
    v16 = compare ult i64 v1, v2 : Decision
    v17 = equal v0, v3 : Decision
    v18 = make OptionI64.some(v2)
    v19 = fieldaddr v0, Node, 1
    v20 = elemaddr v0, i64, v1
    v21 = elemaddr inbounds v0, i64, v1
    v22 = load v21 : i64
    store v21, v22
    v23 = call every(v0, v1)
    v24 = callcode v5(v0, v1) : (ptr, i64) -> (i64)
    v25 = callsymbol puts(v4)
    v26, v27 = callsymbol pair(v2)
    v30 = atomicload relaxed v0
    atomicstore release v0, v30
    v31, v32 = atomicexchange acqrel acquire v0, v1, v2 : Decision
    v33 = atomicadd seqcst v0, v2
    v34 = atomicsub relaxed v0, v2
    fence acquire
    v35 = threadcreate v0, worker, v0
    threadjoin v35
    v36 = address v0
    v37 = offset v0, v36
    v38 = expose v37
    v39 = fromexposed v38
    v40 = convert i64 to i8 v1
    v41 = convert i8 to i64 v40
    v42 = byteof v40
    v43 = numberof v42
    v44 = freeze v42
    v45 = const i8 200
    v46 = const i16 7
    v47 = convert i64 to i16 v1
    v48 = int addnsw i16 v47, v46
    v49 = int lshr i16 v48, v46
    v50 = checked nat_total_quotient signed i16 v48, v46 : OptionI16
    v51 = checked shl i16 v48, v46 : OptionI16
    v52 = compare slt i16 v48, v46 : Decision
    v53 = convert signed i16 to i32 v48
    v54 = convert checked signed i32 to i8 v53 : OptionI8
    v55 = convert checked i32 to signed i8 v53 : OptionI8
    v56 = data d0
    v57 = load unaligned v19 : i32
    store volatile unaligned v19, v57
    v58 = slot unaligned [i64; 2]
    callsymbol take(Node{v2, v3})
    switch v16 { yes => b1, no => b2 }
b1():
    jump b3(v22)
b2():
    unreachable
b3(v28: i64):
    switch v18 { some => b4, none => b5 }
b4(v29: i64):
    return v29
b5():
    tailcall every(v0, v1)
}

function start() -> () {
b0():
    return
}

function worker(v0: ptr) -> () {
b0(v0: ptr):
    return
}

main = start
"#;

/// A worked example of the text form: a binary search over an array of `i64`.
const BINARY_SEARCH: &str = r#"variant Dec { yes; no; }
variant OptionI64 { some(i64); none; }
layout Node = struct { i64, ptr }
symbol puts(ptr) -> int
string s0 = "found\n"

function search(v0: ptr, v1: i64, v2: i64) -> (OptionI64) total cycle 0 {
b0(v0: ptr, v1: i64, v2: i64):
    v3 = const 0
    jump b1(v3, v1)
b1(v4: i64, v5: i64):
    v6 = compare ult i64 v4, v5 : Dec
    switch v6 { yes => b2, no => b3 }
b2():
    v7 = elemaddr inbounds v0, i64, v4
    v8 = load v7 : i64
    v9 = compare eq i64 v8, v2 : Dec
    switch v9 { yes => b4, no => b5 }
b3():
    v10 = make OptionI64.none()
    return v10
b4():
    v11 = make OptionI64.some(v4)
    return v11
b5():
    v12 = const 1
    v13 = int addnuw i64 v4, v12
    jump b1(v13, v5)
}

function start() -> () {
b0():
    v0 = string s0
    v1 = callsymbol puts(v0)
    return
}

main = start
"#;

/// Two functions of one cycle that call each other, and one that calls a
/// function written below it.
const MUTUAL: &str = r#"variant Dec { yes; no; }

function start() -> () {
b0():
    v0 = const 10
    v1 = call even(v0)
    return
}

function even(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    v1 = const 0
    v2 = compare eq i64 v0, v1 : Dec
    switch v2 { yes => b1, no => b2 }
b1():
    v3 = const 1
    return v3
b2():
    v4 = const 1
    v5 = int subnuw i64 v0, v4
    tailcall odd(v5)
}

function odd(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    v1 = const 0
    v2 = compare eq i64 v0, v1 : Dec
    switch v2 { yes => b1, no => b2 }
b1():
    v3 = const 0
    return v3
b2():
    v4 = const 1
    v5 = int subnuw i64 v0, v4
    tailcall even(v5)
}

main = start
"#;

/// Facts on a function and on its parameters.
const FACTS: &str = r#"function read_one(v0: ptr noalias readonly nonnull deref 64, v1: i64 pow2) -> (i64) total cycle 3 {
b0(v0: ptr, v1: i64):
    v2 = elemaddr inbounds v0, i64, v1
    v3 = load v2 : i64
    return v3
}
"#;

/// The growth path of `push` in `vec.lus`: a bigger array from `malloc`, the
/// old one moved into it and freed, the element written at the end. It is the
/// largest program the text form holds.
const GROW_PUSH: &str = r#"variant Dec { yes; no; }
variant OptionU64 { some(i64); none; }
variant Pushed { ok(ptr, i64, i64); error(ptr, i64, i64, i64); }
symbol malloc(i64) -> ptr
symbol free(ptr)
symbol memmove(ptr, ptr, i64) -> ptr

function grow_push(v0: ptr, v1: i64, v2: i64, v3: i64) -> (Pushed) {
b0(v0: ptr, v1: i64, v2: i64, v3: i64):
    v4 = checked add i64 v2, v2 : OptionU64
    switch v4 { some => b1, none => b6 }
b1(v5: i64):
    v6 = const 1
    v7 = checked add i64 v5, v6 : OptionU64
    switch v7 { some => b2, none => b6 }
b2(v8: i64):
    v9 = sizeof i64
    v10 = checked mul i64 v8, v9 : OptionU64
    switch v10 { some => b3, none => b6 }
b3(v11: i64):
    v12 = callsymbol malloc(v11)
    v13 = null
    v14 = equal v12, v13 : Dec
    switch v14 { yes => b6, no => b4 }
b4():
    v15 = int mulnuw i64 v1, v9
    v16 = callsymbol memmove(v12, v0, v15)
    callsymbol free(v0)
    jump b5(v12, v1, v8)
b5(v17: ptr, v18: i64, v19: i64):
    v20 = elemaddr inbounds v17, i64, v18
    store v20, v3
    v21 = const 1
    v22 = int addnuw i64 v18, v21
    v23 = make Pushed.ok(v17, v22, v19)
    return v23
b6():
    v24 = make Pushed.error(v0, v1, v2, v3)
    return v24
}
"#;

/// Arrays, the stack and the niche: every form the text has for them.
const MEMORY: &str = r#"variant Dec { yes; no; }
variant niche OptionPtr { some(ptr); none; }
variant niche Back { empty; full(ptr); }
variant niche niche { a(ptr); b; }
layout Row = struct { i64, [i64; 3], [[ptr; 2]; 2], OptionPtr }

function stack(v0: i64) -> (i64) {
b0(v0: i64):
    v1 = slot Row
    v2 = slot [i64; 4]
    v3 = alloca i64, v0
    v4 = alloca [Row; 2], v0
    v5 = sizeof [[i64; 3]; 2]
    v6 = elemaddr v3, [i64; 0], v0
    store volatile v2, v5
    v7 = load volatile v2 : i64
    v8 = fieldaddr v1, Row, 3
    v9 = load v8 : OptionPtr
    switch v9 { some => b1, none => b2 }
b1(v10: ptr):
    return v7
b2():
    return v5
}
"#;

/// Every program of this file, with the name of its snapshot.
fn programs() -> Vec<(&'static str, &'static str)> {
    vec![
        ("every_op", EVERY_OP),
        ("binary_search", BINARY_SEARCH),
        ("mutual", MUTUAL),
        ("facts", FACTS),
        ("grow_push", GROW_PUSH),
        ("memory", MEMORY),
    ]
}

/// Where the snapshot of a program goes.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::repo_root()
        .join("compiler/crates/lus_backend/tests/snapshots/rir")
        .join(format!("{name}.rir"))
}

/// Reads a text, prints it again, and reads that. Both conversions have to
/// hold, and the printed form goes to its snapshot.
fn round_trip(name: &str, text: &str) {
    let program = match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(|error| error.to_string()).collect();
            panic!("{name} does not read:\n{}", lines.join("\n"));
        }
    };
    let printed = print_program(&program);
    assert_eq!(printed, text, "{name} prints differently from its text");
    let again = match parse_program(&printed) {
        Ok(again) => again,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(|error| error.to_string()).collect();
            panic!("what {name} printed does not read:\n{}", lines.join("\n"));
        }
    };
    assert_eq!(again, program, "{name} does not read back as itself");
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
        panic!("{name} does not verify:\n{}", lines.join("\n"));
    }
    lus_testkit::snapshot(&snapshot_path(name), &printed);
}

#[test]
fn every_program_reads_prints_and_reads_again() {
    for (name, text) in programs() {
        round_trip(name, text);
    }
}

#[test]
fn every_op_gives_the_instructions_the_text_names() {
    let program = parse_program(EVERY_OP).expect("the program reads");
    let function = program.functions.first().expect("there is a function");
    let entry = function.blocks.first().expect("there is an entry block");
    // Every instruction is here, the last a `callsymbol` of a struct.
    assert_eq!(entry.insts.len(), 59);
    let last = entry.insts.last().expect("the block is not empty");
    assert!(matches!(
        last.op,
        Op::CallSymbol { ref args, .. } if matches!(args.first(), Some(CArg::Struct(_, _)))
    ));
    assert_eq!(function.blocks.len(), 6);
    assert!(matches!(
        function.blocks.get(5).map(|block| &block.end),
        Some(End::TailCall { .. })
    ));
}

#[test]
fn what_the_attributes_of_a_definition_ask_comes_back() {
    let text = "function hot() -> () total inline {\nb0():\n    return\n}\n\n\
                function rare() -> () noinline cold cycle 1 {\nb0():\n    return\n}\n";
    let program = parse_program(text).expect("the program reads");
    let facts: Vec<(Inlining, bool)> = program
        .functions
        .iter()
        .map(|function| (function.facts.inline, function.facts.cold))
        .collect();
    assert_eq!(
        facts,
        vec![(Inlining::Always, false), (Inlining::Never, true)]
    );
    assert_eq!(print_program(&program), text);
}

#[test]
fn the_facts_of_a_function_and_of_a_parameter_come_back() {
    let program = parse_program(FACTS).expect("the program reads");
    let function = program.functions.first().expect("there is a function");
    assert!(function.facts.total);
    assert_eq!(function.cycle, Some(3));
    assert_eq!(
        function.facts.params.first(),
        Some(&ParamFacts {
            noalias: true,
            readonly: true,
            nonnull: true,
            dereferenceable: 64,
            power_of_two: false,
        })
    );
    assert_eq!(
        function.facts.params.get(1),
        Some(&ParamFacts {
            power_of_two: true,
            ..ParamFacts::default()
        })
    );
}

#[test]
fn a_result_that_is_never_null_comes_back() {
    let text =
        "function same(v0: ptr nonnull) -> (ptr nonnull) {\nb0(v0: ptr):\n    return v0\n}\n";
    let program = parse_program(text).expect("the program reads");
    let function = program.functions.first().expect("there is a function");
    assert!(function.facts.nonnull_result);
    assert_eq!(print_program(&program), text);
}

#[test]
fn a_program_the_builder_makes_reads_back_as_itself() {
    let mut builder = Builder::new();
    let dec = builder
        .variant(
            "Dec",
            vec![
                CtorDef {
                    name: "yes".to_string(),
                    fields: Vec::new(),
                    memory: None,
                },
                CtorDef {
                    name: "no".to_string(),
                    fields: Vec::new(),
                    memory: None,
                },
            ],
        )
        .expect("the name is free");
    let node = builder
        .struct_layout("Node", &[Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Ptr)])
        .expect("the name is free");
    let puts = builder
        .symbol("puts", vec![CType::Leaf(Ty::Ptr)], Some(CType::Int))
        .expect("the name is free");
    let hello = builder.string(b"hello\n");
    let sum = builder
        .declare_function("sum", vec![Ty::I64])
        .expect("the name is free");
    let start = builder
        .declare_function("start", Vec::new())
        .expect("the name is free");

    let mut body = builder.function(sum).expect("sum is declared");
    let (entry, params) = body.block(&[Ty::Ptr, Ty::I64]).expect("two parameters");
    let (loop_head, state) = body.block(&[Ty::I64, Ty::I64]).expect("two parameters");
    let (more, _) = body.block(&[]).expect("no parameter");
    let (done, _) = body.block(&[]).expect("no parameter");
    body.at(entry).expect("the entry is there");
    let zero = body.op(Op::ConstI64(0)).expect("const gives one value");
    body.end(End::Jump {
        to: loop_head,
        args: vec![zero[0], zero[0]],
    })
    .expect("the entry ends once");
    body.at(loop_head).expect("the block is there");
    let test = body
        .op(Op::IntCompare {
            op: Compare::LessUnsigned,
            ty: Ty::I64,
            a: state[0],
            b: params[1],
            dec,
        })
        .expect("compare gives one value");
    body.end(End::Switch {
        on: test[0],
        arms: vec![(0, more), (1, done)],
    })
    .expect("the block ends once");
    body.at(more).expect("the block is there");
    let slot = body
        .op(Op::ElemAddr {
            base: params[0],
            of: Lay::Leaf(Ty::I64),
            index: state[0],
            in_bounds: true,
        })
        .expect("elemaddr gives one value");
    let item = body
        .op(Op::Load {
            from: slot[0],
            ty: Ty::I64,
            volatile: false,
            unaligned: false,
        })
        .expect("load gives one value");
    let one = body.op(Op::ConstI64(1)).expect("const gives one value");
    let next = body
        .op(Op::Int {
            op: IntOp::Add(Wrap::NotUnsigned),
            ty: Ty::I64,
            a: state[0],
            b: one[0],
        })
        .expect("add gives one value");
    let total = body
        .op(Op::Int {
            op: IntOp::Add(Wrap::NotUnsigned),
            ty: Ty::I64,
            a: state[1],
            b: item[0],
        })
        .expect("add gives one value");
    body.end(End::Jump {
        to: loop_head,
        args: vec![next[0], total[0]],
    })
    .expect("the block ends once");
    body.at(done).expect("the block is there");
    body.end(End::Return(vec![state[1]]))
        .expect("the block ends once");
    body.set_facts(FunctionFacts {
        total: true,
        params: vec![
            ParamFacts {
                noalias: true,
                readonly: true,
                nonnull: false,
                dereferenceable: 0,
                power_of_two: false,
            },
            ParamFacts::default(),
        ],
        nonnull_result: false,
        ..FunctionFacts::default()
    })
    .expect("one entry for each parameter");
    body.set_cycle(0);
    body.finish().expect("every block ends");

    let mut body = builder.function(start).expect("start is declared");
    body.block(&[]).expect("no parameter");
    let text = body
        .op(Op::ConstString(hello))
        .expect("a string gives one value");
    body.op(Op::CallSymbol {
        symbol: puts,
        args: vec![CArg::Leaf(text[0])],
    })
    .expect("puts gives one value");
    let size = body
        .op(Op::SizeOf(Lay::Struct(node)))
        .expect("sizeof gives one value");
    body.op(Op::Store {
        to: text[0],
        value: size[0],
        volatile: false,
        unaligned: false,
    })
    .expect("store gives no value");
    body.end(End::Return(Vec::new()))
        .expect("the block ends once");
    body.finish().expect("every block ends");

    builder.set_main(start).expect("start is declared");
    let program = builder.finish().expect("every function has a block");
    let printed = print_program(&program);
    let read = match parse_program(&printed) {
        Ok(read) => read,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(|error| error.to_string()).collect();
            panic!(
                "what the builder made does not read:\n{printed}\n{}",
                lines.join("\n")
            );
        }
    };
    assert_eq!(
        read, program,
        "the builder and the reader disagree:\n{printed}"
    );
    lus_testkit::snapshot(&snapshot_path("built"), &printed);
}

/// Texts that are wrong in one way each, to be cut up like the good ones.
const BROKEN: [&str; 21] = [
    "variant OptionPtr { some(ptr); none; }\n",
    "layout A = struct { [i64; 2 }\n",
    "function f() -> () {\nb0():\n    v0 = alloca i64\n    return\n}\n",
    "variant Dec { yes; no }\n",
    "variant One { only; }\n",
    "layout Node = struct { i64, Missing }\n",
    "layout Node = struct { i64, }\n",
    "string s3 = \"\\q\"\n",
    "function f(v0: i64) -> (i64) total cycle {\nb0(v0: i64):\n    return v0\n}\n",
    "function f() -> () {\nb0():\n    v0, v1 = callsymbol nobody()\n    return\n}\n",
    "function f() -> () {\nb9():\n    jump b9()\n}\n",
    "function f() -> () {\n}\n",
    "function f(v0: int) -> () {\nb0(v0: int):\n    return\n}\n",
    "symbol take(i64)\nfunction f(v0: i64) -> () {\nb0(v0: i64):\n    callsymbol take(i64{v0})\n    return\n}\n",
    "function f(v0: i64) -> (i64) {\nb0(v0: i64):\n    return v0,\n}\n",
    "main = nobody\n",
    "\u{e9} = 1\n",
    "data d0: [i64; 2] = {\n    5, 6\n",
    "data d0: [i64; 2] = {\n    5 6\n}\n",
    "data d0: [i64; 2] = {\n    5, 6\n} 7\n",
    "data d0: [i64; 2] = {\n    5, , 6\n}\n",
];

#[test]
fn no_prefix_of_a_text_makes_the_reader_panic() {
    let mut texts: Vec<(&str, &str)> = programs();
    for broken in BROKEN {
        texts.push(("broken", broken));
    }
    for (name, text) in texts {
        for cut in 0..=text.len() {
            if !text.is_char_boundary(cut) {
                continue;
            }
            let prefix = text.get(..cut).unwrap_or_default();
            match parse_program(prefix) {
                Ok(_) => {}
                Err(errors) => {
                    assert!(!errors.is_empty(), "{name} cut at {cut} gives no error");
                }
            }
        }
    }
}

#[test]
fn every_broken_text_is_refused() {
    for text in BROKEN {
        assert!(parse_program(text).is_err(), "this text reads: {text}");
    }
}

#[test]
fn a_prefix_that_is_not_a_whole_program_is_still_read_or_refused() {
    // The cut at the middle of the head of a function leaves the rest to be
    // skipped, and the reader says so rather than reading the body as items.
    let text = "function f(v0: i64";
    let errors = parse_program(text).err().unwrap_or_default();
    assert_eq!(errors.len(), 1, "{errors:?}");
}

#[test]
fn the_memory_forms_read_as_what_they_say() {
    let program = parse_program(MEMORY).expect("the program reads");
    let row = program.layouts.first().expect("there is a layout");
    assert_eq!(
        row.fields,
        vec![
            Lay::Leaf(Ty::I64),
            Lay::array(Lay::Leaf(Ty::I64), 3),
            Lay::array(Lay::array(Lay::Leaf(Ty::Ptr), 2), 2),
            Lay::Leaf(Ty::Variant(lus_backend::rir::VariantId::new(1))),
        ]
    );
    let niches: Vec<Option<u32>> = program.variants.iter().map(|def| def.niche()).collect();
    assert_eq!(niches, vec![None, Some(0), Some(1), Some(0)]);
    // A variant may be called `niche`, and then the word comes twice.
    assert_eq!(
        program.variants.get(3).map(|def| def.name.as_str()),
        Some("niche")
    );
    let entry = program
        .functions
        .first()
        .and_then(|function| function.blocks.first())
        .expect("there is an entry");
    let ops: Vec<&Op> = entry.insts.iter().map(|inst| &inst.op).collect();
    assert!(matches!(ops.first(), Some(Op::Slot(Lay::Struct(_)))));
    assert!(matches!(
        ops.get(2),
        Some(Op::Alloca {
            of: Lay::Leaf(Ty::I64),
            ..
        })
    ));
    assert!(matches!(ops.get(6), Some(Op::Store { volatile: true, .. })));
    assert!(matches!(ops.get(7), Some(Op::Load { volatile: true, .. })));
    assert!(matches!(
        ops.get(9),
        Some(Op::Load {
            volatile: false,
            ..
        })
    ));
}

/// The one message of a text that does not read.
fn only_error(text: &str) -> String {
    match parse_program(text) {
        Ok(_) => panic!("this text reads: {text}"),
        Err(errors) => {
            assert_eq!(errors.len(), 1, "{errors:?}");
            errors
                .first()
                .map(|error| error.to_string())
                .unwrap_or_default()
        }
    }
}

#[test]
fn a_niche_is_written_niche_and_nothing_else_is() {
    let found = only_error("variant OptionPtr { some(ptr); none; }\n");
    assert!(
        found.starts_with("1:9:") && found.contains("write `variant niche`"),
        "{found}"
    );
    let found = only_error("variant niche OptionI64 { some(i64); none; }\n");
    assert!(
        found.starts_with("1:9:") && found.contains("is no niche"),
        "{found}"
    );
    // Two addresses, or an address beside a word, are no niche.
    only_error("variant niche Two { a(ptr, ptr); b; }\n");
    only_error("variant niche Both { a(ptr); b(ptr); }\n");
    only_error("variant niche Three { a(ptr); b; c; }\n");
}

#[test]
fn a_variant_with_no_tag_is_written_untagged_and_reads_back() {
    // No shape tells a variant with no tag, so the word is what makes one,
    // and one is no niche whatever its shape. A variant may be called
    // `untagged`.
    let text = "variant untagged Pick { wide(i64, i64); narrow(i32); }
variant untagged Link { next(ptr); end; }
variant untagged untagged { a(i64); b(i8); }
variant niche OptionPtr { some(ptr); none; }
";
    let program = parse_program(text).expect("the program reads");
    let marks: Vec<(bool, Option<u32>)> = program
        .variants
        .iter()
        .map(|def| (def.untagged, def.niche()))
        .collect();
    assert_eq!(
        marks,
        vec![(true, None), (true, None), (true, None), (false, Some(0))]
    );
    assert_eq!(
        program.variants.get(2).map(|def| def.name.as_str()),
        Some("untagged")
    );
    assert_eq!(print_program(&program), text);
    let found = only_error("variant niche untagged Link { next(ptr); end; }\n");
    // The two words do not go together: `untagged` is then the name.
    assert!(found.starts_with("1:24:"), "{found}");
}

#[test]
fn a_constructor_that_holds_a_struct_is_written_as_it_holds_it() {
    // The leaves of `wide` are those of `Pair` and then the byte, and the
    // text writes the struct, which says where they lie in memory.
    let text = "variant Shape { wide(Pair, i8); rows([Pair; 2]); packed(unaligned i64); none; }
layout Pair = struct { i64, i8 }
";
    let program = parse_program(text).expect("the program reads");
    let wide = &program.variants[0].ctors[0];
    assert_eq!(wide.fields, vec![Ty::I64, Ty::I8, Ty::I8]);
    assert!(wide.memory.is_some());
    let rows = &program.variants[0].ctors[1];
    assert_eq!(rows.fields, vec![Ty::I64, Ty::I8, Ty::I64, Ty::I8]);
    assert_eq!(program.variants[0].ctors[2].fields, vec![Ty::I64]);
    assert_eq!(program.variants[0].ctors[3].memory, None);
    assert_eq!(print_program(&program), text);
    assert!(verify(&program).is_ok());
}

#[test]
fn a_bounded_integer_is_written_with_its_bound_and_reads_back() {
    // `lang.md` 5: a field that proofs bound keeps its bound in memory, so a
    // constructor that holds one keeps its place there.
    let text = "variant Maybe { some(i64 in 0..=9); none; }
variant Rows { rows([i8 in 1..=255; 2]); packed(unaligned i32 in 0..=0); none; }
layout Digit = struct { i64 in 1..=18446744073709551615, i8 }
";
    let program = parse_program(text).expect("the program reads");
    let some = &program.variants[0].ctors[0];
    assert_eq!(some.fields, vec![Ty::I64]);
    let bounded = Lay::Bounded {
        of: Ty::I64,
        lo: 0,
        hi: 9,
    };
    assert_eq!(some.memory, Some(vec![bounded]));
    assert_eq!(program.variants[1].ctors[0].fields, vec![Ty::I8, Ty::I8]);
    assert_eq!(print_program(&program), text);
    assert!(verify(&program).is_ok());
    // A value has no bound in its type: only a place in memory holds one.
    let found =
        parse_program("function f(v0: i64 in 0..=9) -> () {\nb0(v0: i64):\n    return\n}\n")
            .err()
            .unwrap_or_default();
    assert!(
        found
            .iter()
            .any(|error| error.to_string().contains("bound")),
        "{found:?}"
    );
}

#[test]
fn the_builder_keeps_a_constructor_in_memory_only_where_it_holds_its_fields() {
    let mut b = Builder::new();
    let pair = b
        .struct_layout("Pair", &[Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I8)])
        .expect("the struct");
    let ctor = |name: &str, fields: Vec<Ty>, memory: Option<Vec<Lay>>| CtorDef {
        name: name.to_string(),
        fields,
        memory,
    };
    // Leaves alone are the plain form.
    let plain = b
        .variant(
            "Plain",
            vec![
                ctor("a", vec![Ty::I64], Some(vec![Lay::Leaf(Ty::I64)])),
                ctor("b", vec![], None),
            ],
        )
        .expect("the variant");
    assert_eq!(
        b.program()
            .variant(plain)
            .map(|def| def.ctors[0].memory.clone()),
        Some(None)
    );
    // A struct holds exactly its leaves, or the constructor is refused.
    let held = Some(vec![Lay::Struct(pair), Lay::Leaf(Ty::I8)]);
    let fits = ctor("wide", vec![Ty::I64, Ty::I8, Ty::I8], held.clone());
    b.variant("Shape", vec![fits, ctor("none", vec![], None)])
        .expect("the variant");
    let short = ctor("wide", vec![Ty::I64, Ty::I8], held);
    assert!(
        b.variant("Short", vec![short, ctor("none", vec![], None)])
            .is_err()
    );
}

#[test]
fn an_array_is_a_place_and_never_a_type() {
    let found =
        parse_program("function f(v0: [i64; 2]) -> () {\nb0(v0: [i64; 2]):\n    return\n}\n")
            .err()
            .unwrap_or_default();
    assert!(
        found
            .first()
            .is_some_and(|error| error.message.contains("no value has it as its type")),
        "{found:?}"
    );
    let found = only_error("symbol f([i64; 2])\n");
    assert!(found.contains("inside a struct"), "{found}");
    let found = only_error("layout A = struct { [i64; 2 }\n");
    assert!(found.contains("`]`"), "{found}");
    let found = only_error("layout A = struct { [i64 2] }\n");
    assert!(found.contains("`;`"), "{found}");
    // Deeper than the reader goes is refused, with no recursion.
    let deep = format!(
        "layout A = struct {{ {}i64{} }}\n",
        "[".repeat(MOST_ARRAY_DEPTH + 1),
        "; 1]".repeat(MOST_ARRAY_DEPTH + 1)
    );
    let found = only_error(&deep);
    assert!(found.contains("nests at most"), "{found}");
    let mut long = String::from("layout A = struct { ");
    long.push_str(&"[".repeat(30_000));
    long.push_str(" }\n");
    assert!(parse_program(&long).is_err());
}

#[test]
fn the_builder_takes_the_memory_ops_and_they_print() {
    let mut builder = Builder::new();
    let row = builder
        .struct_layout(
            "Row",
            &[Lay::Leaf(Ty::I64), Lay::array(Lay::Leaf(Ty::Ptr), 2)],
        )
        .expect("the layout");
    let func = builder
        .declare_function("start", Vec::new())
        .expect("the function");
    let mut body = builder.function(func).expect("the body");
    let (entry, _) = body.block(&[]).expect("the entry");
    body.at(entry).expect("the entry is open");
    let slot = body.op(Op::Slot(Lay::Struct(row))).expect("a slot");
    let count = body.op(Op::ConstI64(3)).expect("a count");
    let array = body
        .op(Op::Alloca {
            of: Lay::array(Lay::Leaf(Ty::I64), 2),
            count: count[0],
        })
        .expect("an alloca");
    body.op(Op::Store {
        to: slot[0],
        value: count[0],
        volatile: true,
        unaligned: false,
    })
    .expect("a store");
    body.op(Op::Load {
        from: array[0],
        ty: Ty::I64,
        volatile: false,
        unaligned: false,
    })
    .expect("a load");
    body.end(End::Return(Vec::new())).expect("the end");
    body.finish().expect("the body is whole");
    let unknown = Op::Slot(Lay::array(
        Lay::Struct(lus_backend::rir::LayoutId::new(9)),
        2,
    ));
    let mut other = builder.function(func);
    assert!(other.is_err() || other.as_mut().is_ok_and(|body| body.op(unknown).is_err()));
    let program = builder.finish().expect("the program");
    let text = print_program(&program);
    assert!(
        text.contains("layout Row = struct { i64, [ptr; 2] }"),
        "{text}"
    );
    assert!(text.contains("v0 = slot Row"), "{text}");
    assert!(text.contains("v2 = alloca [i64; 2], v1"), "{text}");
    assert!(text.contains("store volatile v0, v1"), "{text}");
    assert!(text.contains("v3 = load v2 : i64"), "{text}");
    assert_eq!(parse_program(&text), Ok(program));
}

// ---- a constant over lines ----------------------------------------------------

/// The longest line the reader takes, in bytes.
const LONGEST_LINE: usize = 65_536;

#[test]
fn a_constant_over_lines_reads_as_the_same_on_one_line() {
    let one = "data d0: [i64; 5] = { 1, 2, 3, 4, 5 }\ndata d1: i64 = { 7 }\n";
    // The comma that ends a row may be left out, a row may be blank or end
    // in a comment, and an item follows the `}`.
    let rows =
        "data d0: [i64; 5] = {\n    1, 2,\n\n    3 // three\n    4, 5\n}\ndata d1: i64 = { 7 }\n";
    let (one, rows) = (parse_program(one), parse_program(rows));
    assert!(one.is_ok(), "{one:?}");
    assert_eq!(one, rows);
}

#[test]
fn a_constant_that_fits_a_line_is_printed_on_one() {
    let text = "data d0: [i64; 5] = { 1, 2, 3, 4, 5 }\n";
    let program = parse_program(text).expect("the text reads");
    assert_eq!(print_program(&program), text);
}

#[test]
fn the_rows_of_a_constant_whose_first_line_is_wrong_are_skipped() {
    // The rows give no error of their own, and the line after the `}` is
    // read as an item again.
    let text = "data d0: Missing Missing = {\n    1, 2,\n    3\n}\nmain = nobody nobody\n";
    let errors = parse_program(text).err().unwrap_or_default();
    let lines: Vec<u32> = errors.iter().map(|error| error.line).collect();
    assert_eq!(lines, vec![1, 5], "{errors:?}");
}

#[test]
fn a_constant_that_is_not_closed_is_refused() {
    let found = only_error("data d0: [i64; 2] = {\n    5, 6\n");
    assert!(found.contains("the constant is not closed"), "{found}");
}

#[test]
fn a_constant_of_two_hundred_thousand_bytes_prints_lines_the_reader_takes() {
    const COUNT: u64 = 200_000;
    let mut builder = Builder::new();
    let leaves: Vec<Datum> = (0..COUNT)
        .map(|at| Datum::Int {
            ty: Ty::I8,
            bits: at % 251,
        })
        .collect();
    builder
        .data(Lay::array(Lay::Leaf(Ty::I8), COUNT), leaves)
        .expect("a constant");
    // A constant after it, which the reader has to find past the `}`.
    builder
        .data(Lay::Leaf(Ty::I64), vec![Datum::I64(7)])
        .expect("a constant");
    let program = builder.finish().expect("a program");
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
        panic!("the program does not verify:\n{}", lines.join("\n"));
    }

    let printed = print_program(&program);
    let longest = printed.lines().map(str::len).max().unwrap_or(0);
    assert!(longest <= LONGEST_LINE, "a line of {longest} bytes");
    assert!(printed.starts_with("data d0: [i8; 200000] = {\n    i8 0, i8 1, "));
    assert!(printed.ends_with("\n}\ndata d1: i64 = { 7 }\n"));
    let again = match parse_program(&printed) {
        Ok(again) => again,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().take(5).map(ToString::to_string).collect();
            panic!("what was printed does not read:\n{}", lines.join("\n"));
        }
    };
    assert_eq!(again, program);
    assert_eq!(print_program(&again), printed);
}

// ---- a string over lines ------------------------------------------------------

#[test]
fn a_string_over_lines_reads_as_its_pieces_end_to_end() {
    let one = "string s0 = \"ab\\ncd\"\nstring s1 = \"e\"\n";
    // A piece may be empty, a line may be blank or end in a comment, and an
    // item follows the `}`.
    let pieces =
        "string s0 = {\n    \"ab\"\n\n    \"\" // nothing\n    \"\\ncd\"\n}\nstring s1 = \"e\"\n";
    let (one, pieces) = (parse_program(one), parse_program(pieces));
    assert!(one.is_ok(), "{one:?}");
    assert_eq!(one, pieces);
}

#[test]
fn a_string_that_fits_a_line_is_printed_on_one() {
    let text = "string s0 = \"hello\\n\"\n";
    let program = parse_program(text).expect("the text reads");
    assert_eq!(print_program(&program), text);
}

#[test]
fn the_pieces_of_a_string_whose_first_line_is_wrong_are_skipped() {
    let text = "string nobody = {\n    \"a\"\n    \"b\"\n}\nmain = nobody nobody\n";
    let errors = parse_program(text).err().unwrap_or_default();
    let lines: Vec<u32> = errors.iter().map(|error| error.line).collect();
    assert_eq!(lines, vec![1, 5], "{errors:?}");
}

#[test]
fn a_piece_of_a_string_is_one_string_alone_on_its_line() {
    let found = only_error("string s0 = {\n    \"a\" \"b\"\n}\n");
    assert!(
        found.contains("there is text after a piece of a string"),
        "{found}"
    );
    let found = only_error("string s0 = {\n    7\n}\n");
    assert!(found.contains("a string was expected here"), "{found}");
}

#[test]
fn a_string_over_lines_that_is_not_closed_is_refused() {
    let found = only_error("string s0 = {\n    \"a\"\n");
    assert!(found.contains("the string is not closed"), "{found}");
}

#[test]
fn a_string_of_two_hundred_thousand_bytes_prints_lines_the_reader_takes() {
    const COUNT: usize = 200_000;
    let mut builder = Builder::new();
    // Every byte there is, so every escape is cut at a line end somewhere.
    let bytes: Vec<u8> = (0..COUNT).map(|at| (at % 256) as u8).collect();
    builder.string(&bytes);
    // A string after it, which the reader has to find past the `}`.
    builder.string(b"after");
    let program = builder.finish().expect("a program");
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
        panic!("the program does not verify:\n{}", lines.join("\n"));
    }

    let printed = print_program(&program);
    let longest = printed.lines().map(str::len).max().unwrap_or(0);
    assert!(longest <= 100, "a line of {longest} bytes");
    assert!(
        printed.starts_with("string s0 = {\n    \"\\0\\x01\\x02"),
        "{}",
        &printed[..60]
    );
    assert!(printed.ends_with("\"\n}\nstring s1 = \"after\"\n"));
    let again = match parse_program(&printed) {
        Ok(again) => again,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().take(5).map(ToString::to_string).collect();
            panic!("what was printed does not read:\n{}", lines.join("\n"));
        }
    };
    assert_eq!(again, program);
    assert_eq!(print_program(&again), printed);
}

#[test]
fn a_string_just_under_the_longest_line_stays_on_one() {
    // `string s0 = "` and the closing quote are fourteen bytes.
    let fits = vec![b'a'; LONGEST_LINE - 14];
    let mut builder = Builder::new();
    builder.string(&fits);
    let mut longer = fits.clone();
    longer.push(b'a');
    builder.string(&longer);
    let program = builder.finish().expect("a program");
    let printed = print_program(&program);
    let mut lines = printed.lines();
    assert_eq!(lines.next().map(str::len), Some(LONGEST_LINE));
    assert_eq!(lines.next(), Some("string s1 = {"));
    assert_eq!(parse_program(&printed), Ok(program));
}
