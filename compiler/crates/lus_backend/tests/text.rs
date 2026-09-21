//! The text form of the runtime IR, both ways (m5.md A4, M5.B1).
//!
//! Each program below is written in the text form, read, printed again and
//! read once more, so that both round trips are checked. The printed form goes
//! to a snapshot under `tests/snapshots/rir/`. Run the tests with `LUS_BLESS=1`
//! to write those files.

use std::path::PathBuf;

use lus_backend::rir::build::Builder;
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{CArg, CType, CtorDef, End, FunctionFacts, Lay, Op, ParamFacts, Ty};

/// Every instruction and every end of a block, in one program.
const EVERY_OP: &str = r#"variant Dec { yes; no; }
variant OptionI64 { some(i64); none; }
layout Node = struct { i64, ptr }
symbol puts(ptr) -> int
symbol pair(i64) -> Node
symbol take(Node)
string s0 = "found\n"

function every(v0: ptr, v1: i64) -> (i64) cycle 0 {
b0(v0: ptr, v1: i64):
    v2 = const 3
    v3 = null
    v4 = string s0
    v5 = code start
    v6 = sizeof Node
    v7 = add v1, v2
    v8 = add nowrap v1, v2
    v9 = sub v1, v2
    v10 = sub nowrap v1, v2
    v11 = mul v1, v2
    v12 = mul nowrap v1, v2
    v13 = shr v1, 3
    v14 = add checked v1, v2 : OptionI64
    v15 = mul checked v1, v2 : OptionI64
    v16 = less v1, v2 : Dec
    v17 = equal v1, v2 : Dec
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

main = start
"#;

/// The example of m5.md A4, filled in: a binary search over an array of `i64`.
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
    v6 = less v4, v5 : Dec
    switch v6 { yes => b2, no => b3 }
b2():
    v7 = elemaddr inbounds v0, i64, v4
    v8 = load v7 : i64
    v9 = equal v8, v2 : Dec
    switch v9 { yes => b4, no => b5 }
b3():
    v10 = make OptionI64.none()
    return v10
b4():
    v11 = make OptionI64.some(v4)
    return v11
b5():
    v12 = const 1
    v13 = add nowrap v4, v12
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
    v2 = equal v0, v1 : Dec
    switch v2 { yes => b1, no => b2 }
b1():
    v3 = const 1
    return v3
b2():
    v4 = const 1
    v5 = sub nowrap v0, v4
    tailcall odd(v5)
}

function odd(v0: i64) -> (i64) cycle 0 {
b0(v0: i64):
    v1 = const 0
    v2 = equal v0, v1 : Dec
    switch v2 { yes => b1, no => b2 }
b1():
    v3 = const 0
    return v3
b2():
    v4 = const 1
    v5 = sub nowrap v0, v4
    tailcall even(v5)
}

main = start
"#;

/// Facts on a function and on its parameters.
const FACTS: &str = r#"function read_one(v0: ptr noalias readonly nonnull deref 64, v1: i64) -> (i64) total cycle 3 {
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
    v4 = add checked v2, v2 : OptionU64
    switch v4 { some => b1, none => b6 }
b1(v5: i64):
    v6 = const 1
    v7 = add checked v5, v6 : OptionU64
    switch v7 { some => b2, none => b6 }
b2(v8: i64):
    v9 = sizeof i64
    v10 = mul checked v8, v9 : OptionU64
    switch v10 { some => b3, none => b6 }
b3(v11: i64):
    v12 = callsymbol malloc(v11)
    v13 = null
    v14 = equal v12, v13 : Dec
    switch v14 { yes => b6, no => b4 }
b4():
    v15 = mul nowrap v1, v9
    v16 = callsymbol memmove(v12, v0, v15)
    callsymbol free(v0)
    jump b5(v12, v1, v8)
b5(v17: ptr, v18: i64, v19: i64):
    v20 = elemaddr inbounds v17, i64, v18
    store v20, v3
    v21 = const 1
    v22 = add nowrap v18, v21
    v23 = make Pushed.ok(v17, v22, v19)
    return v23
b6():
    v24 = make Pushed.error(v0, v1, v2, v3)
    return v24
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
    ]
}

/// Where the snapshot of a program goes.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::repo_root()
        .join("compiler/crates/lus_backend/tests/snapshots/rir")
        .join(format!("{name}.rir"))
}

/// Reads a text, prints it again, and reads that. Both round trips have to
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
    // Every instruction of A2 is here, the last a `callsymbol` of a struct.
    assert_eq!(entry.insts.len(), 27);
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
        })
    );
    assert_eq!(function.facts.params.get(1), Some(&ParamFacts::default()));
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
                },
                CtorDef {
                    name: "no".to_string(),
                    fields: Vec::new(),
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
        .op(Op::Less {
            a: state[0],
            b: params[1],
            dec,
        })
        .expect("less gives one value");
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
        })
        .expect("load gives one value");
    let one = body.op(Op::ConstI64(1)).expect("const gives one value");
    let next = body
        .op(Op::Add {
            a: state[0],
            b: one[0],
            no_wrap: true,
        })
        .expect("add gives one value");
    let total = body
        .op(Op::Add {
            a: state[1],
            b: item[0],
            no_wrap: true,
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
            },
            ParamFacts::default(),
        ],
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
const BROKEN: [&str; 14] = [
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
