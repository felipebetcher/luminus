//! The instructions on fixed integers, at every width and both signs
//! (`lang.md` 2.11, 2.12 and 5).
//!
//! Each program here is built with the builder of the runtime IR. For one
//! width it writes a list of numbers into a slot and reads them back with
//! volatile loads, so that no optimizer knows them; then it runs every
//! instruction on every pair of them and compares what it gives with what
//! the integer types of Rust give for the same operation, which is the
//! oracle. A case that disagrees prints its name and ends with status 1.
//!
//! Every program is printed in the text form and read back, verified, run
//! by the interpreter with every fact checked, and built by `clang` at `-O0`
//! and at `-O2`, with the facts of the proofs and without them. All of them
//! have to end with status 0 and print nothing.
//!
//! An operation that owes a proof is run only on operands the proof admits:
//! a sum marked as one that does not wrap is not run on a pair that wraps,
//! which LLVM gives no value for. The checked forms run on every pair.
//!
//! The rows of `fixed_integers.lus` in the backend's table are run the same way.
//! The core of these tests declares `Sign`, `Width` and `FixedInteger(sign,
//! width)` as `fixed_integers.lus` does; each row is planned with the keys and the
//! types a call gives it, and written into a function of two integers by
//! hand. The program that calls those functions is held to the same oracle.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, Link, OptLevel, run as run_built};
use lus_backend::layout::Target;
use lus_backend::llvm::{EmitOptions, emit};
use lus_backend::lower::LowerError;
use lus_backend::lower::erase::Presence;
use lus_backend::lower::externs::{ExternArg, ExternCall, Externs, IntegerRow, Plan};
use lus_backend::lower::leaves::Leaves;
use lus_backend::rir::build::{Builder, FunctionBuilder};
use lus_backend::rir::interp::{InterpError, Steps, Strict, Value, run_function, run_with};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::{RirErrorKind, verify};
use lus_backend::rir::{
    BlockId, CArg, CType, CheckedOp, Compare, CtorDef, Datum, End, FuncId, IntOp, Lay, Op, Program,
    StringId, SymbolId, Ty, UnaryOp, ValueId, VariantId, WideOp, Wrap,
};
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Class, GlobalId, Lvl, Name, Origin};
use lus_core::level::LevelGraph;
use lus_core::library::{Found, Known};
use lus_core::region::Region;
use lus_core::term::{SortClass, Written};
use lus_core::testing::Builder as Core;
use lus_core::value::{Env, Value as CoreValue};

/// The name of the extern a row stands for, `file.name`.
fn qualified_name(row: IntegerRow) -> String {
    let known = row.known();
    format!("{}.{}", known.module(), known.name())
}

// ---- running a program both ways ------------------------------------------------------

/// The target a program is built for: this machine's, so that `clang` builds
/// what the interpreter ran.
fn target() -> Target {
    Target::host().unwrap_or(Target::Arm64Apple)
}

/// What a run printed and the status it ended with, as one text.
fn transcript(output: &[u8], status: Option<i32>) -> String {
    let mut text = String::from_utf8_lossy(output).into_owned();
    match status {
        Some(status) => text.push_str(&format!("exit {status}\n")),
        None => text.push_str("killed by a signal\n"),
    }
    text
}

/// What the `main` of a program prints and the status it ends with, run by
/// the interpreter, which checks every fact a proof gave.
fn interpreted(program: &Program) -> String {
    let outcome = run_with(program, target(), Steps::DEFAULT, Strict::Yes)
        .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
    transcript(&outcome.output, Some(outcome.exit))
}

/// The directory a test builds in, emptied.
fn build_dir(name: &str, rest: &[&str]) -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("integers")
        .join(name);
    for part in rest {
        dir = dir.join(part);
    }
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    dir
}

/// The same of the program `clang` builds from the LLVM IR, at `-O0` and at
/// `-O2`, with the facts of the proofs and without them.
fn built(program: &Program, name: &str) -> String {
    built_with(program, name, &[])
}

/// The same, with C files compiled and linked on the same command line.
fn built_with(program: &Program, name: &str, link: &[Link]) -> String {
    let clang = match Clang::find() {
        Ok(found) => found,
        Err(error) => panic!("{error}"),
    };
    let mut found: Option<String> = None;
    for facts in [true, false] {
        let ir = match emit(program, target(), EmitOptions { facts }) {
            Ok(ir) => ir,
            Err(error) => panic!("`{name}` has no LLVM IR: {error:?}"),
        };
        for opt in [OptLevel::O0, OptLevel::O2] {
            let marks = if facts { "facts" } else { "no_facts" };
            let out = build_dir(name, &[marks, opt.name()]).join(name);
            let job = BuildJob {
                ir: &ir,
                link,
                out: out.clone(),
                target: target(),
                opt,
                object_only: false,
            };
            if let Err(error) = clang.build(&job) {
                panic!("`{name}` at {}: {error}", opt.name());
            }
            let result = match run_built(&out, Duration::from_secs(60)) {
                Ok(result) => result,
                Err(error) => panic!("`{name}` at {}: {error}", opt.name()),
            };
            let text = transcript(&result.stdout, result.status);
            match &found {
                Some(first) => assert_eq!(&text, first, "`{name}` at {} with {marks}", opt.name()),
                None => found = Some(text),
            }
        }
    }
    found.unwrap_or_default()
}

/// The program is one the verifier takes, and its text form reads back as
/// the same program.
fn checked_text(program: &Program) {
    if let Err(found) = verify(program) {
        let lines: Vec<String> = found.iter().map(|error| error.describe(program)).collect();
        panic!("the program does not verify:\n{}", lines.join("\n"));
    }
    let text = print_program(program);
    match parse_program(&text) {
        Ok(read) => assert!(
            read == *program,
            "the text form reads back as another program"
        ),
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("the text form does not read:\n{}", lines.join("\n"));
        }
    }
}

/// What a program prints and ends with, by the interpreter and by the
/// program `clang` builds, which have to agree.
fn ran_both_ways(program: &Program, name: &str) -> String {
    checked_text(program);
    let text = interpreted(program);
    assert_eq!(built(program, name), text, "`{name}` built by clang");
    text
}

// ---- the oracle -----------------------------------------------------------------------

/// What an operation gives on one pair of operands, by the integers of Rust.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Expect {
    /// These bits.
    Bits(u64),
    /// The two words of an instruction that gives two.
    Words(u64, u64),
    /// The answer of a comparison.
    Holds(bool),
    /// A checked operation has no result here.
    Nothing,
    /// The operation owes a proof these operands do not admit: it is not run.
    NotRun,
}

/// One instruction on two integers. An instruction on one reads the first
/// alone, and one that gives two words takes a carry of 0 or 1 where it
/// takes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Binary {
    Int(IntOp),
    Checked(CheckedOp, bool),
    Compare(Compare),
    Unary(UnaryOp),
    Wide(WideOp, u64),
}

impl Binary {
    /// How a failure names it.
    fn text(self) -> String {
        match self {
            Binary::Int(op) => format!("int {}", op.text()),
            Binary::Checked(op, true) => format!("checked {} signed", op.text()),
            Binary::Checked(op, false) => format!("checked {}", op.text()),
            Binary::Compare(op) => format!("compare {}", op.text()),
            Binary::Unary(op) => format!("unary {}", op.text()),
            Binary::Wide(op, carry) => format!("wide {} carry {carry}", op.text()),
        }
    }

    /// Every instruction on two integers.
    fn all() -> Vec<Binary> {
        let mut found: Vec<Binary> = IntOp::ALL.into_iter().map(Binary::Int).collect();
        for op in CheckedOp::ALL {
            found.push(Binary::Checked(op, false));
            found.push(Binary::Checked(op, true));
        }
        found.extend(Compare::ALL.into_iter().map(Binary::Compare));
        found.extend(UnaryOp::ALL.into_iter().map(Binary::Unary));
        for op in WideOp::ALL {
            found.push(Binary::Wide(op, 0));
            if op.carries() {
                found.push(Binary::Wide(op, 1));
            }
        }
        found
    }

    /// True for an instruction that reads its first operand alone.
    fn unary(self) -> bool {
        matches!(self, Binary::Unary(_))
    }
}

/// How far a shift goes, when the count, read unsigned, is one a `u32` has.
fn count_of(count: u64) -> Option<u32> {
    u32::try_from(count).ok()
}

/// The oracle of one width: the unsigned and the signed type of Rust.
macro_rules! oracle {
    ($name:ident, $unsigned:ty, $signed:ty) => {
        fn $name(op: Binary, a: u64, b: u64) -> Expect {
            let (ua, ub) = (a as $unsigned, b as $unsigned);
            let (ia, ib) = (ua as $signed, ub as $signed);
            let unsigned = |found: Option<$unsigned>| found.map(|bits| bits as u64);
            let signed = |found: Option<$signed>| found.map(|bits| bits as $unsigned as u64);
            let run = |found: Option<u64>| match found {
                Some(bits) => Expect::Bits(bits),
                None => Expect::NotRun,
            };
            let decide = |found: Option<u64>| match found {
                Some(bits) => Expect::Bits(bits),
                None => Expect::Nothing,
            };
            let count = count_of(ub as u64);
            let width = <$unsigned>::BITS;
            // The count of a rotation is read unsigned, modulo the width.
            let turn = (ub % (width as $unsigned)) as u32;
            let words = |whole: u128, high: u128| {
                Expect::Words(whole as $unsigned as u64, high as $unsigned as u64)
            };
            let (wa, wb) = (ua as u128, ub as u128);
            match op {
                Binary::Int(IntOp::MinUnsigned) => Expect::Bits(ua.min(ub) as u64),
                Binary::Int(IntOp::MaxUnsigned) => Expect::Bits(ua.max(ub) as u64),
                Binary::Int(IntOp::MinSigned) => Expect::Bits(ia.min(ib) as $unsigned as u64),
                Binary::Int(IntOp::MaxSigned) => Expect::Bits(ia.max(ib) as $unsigned as u64),
                Binary::Int(IntOp::RotateLeft) => Expect::Bits(ua.rotate_left(turn) as u64),
                Binary::Int(IntOp::RotateRight) => Expect::Bits(ua.rotate_right(turn) as u64),
                Binary::Unary(UnaryOp::Not) => Expect::Bits((!ua) as u64),
                Binary::Unary(UnaryOp::Popcount) => Expect::Bits(u64::from(ua.count_ones())),
                Binary::Unary(UnaryOp::LeadingZeros) => Expect::Bits(u64::from(ua.leading_zeros())),
                Binary::Unary(UnaryOp::TrailingZeros) => {
                    Expect::Bits(u64::from(ua.trailing_zeros()))
                }
                Binary::Unary(UnaryOp::SwapBytes) => Expect::Bits(ua.swap_bytes() as u64),
                Binary::Unary(UnaryOp::ReverseBits) => Expect::Bits(ua.reverse_bits() as u64),
                Binary::Wide(WideOp::MulWide, _) => words(wa * wb, (wa * wb) >> width),
                Binary::Wide(WideOp::AddCarry, carry) => {
                    let sum = wa + wb + u128::from(carry);
                    words(sum, sum >> width)
                }
                Binary::Wide(WideOp::SubBorrow, borrow) => {
                    let (diff, borrows) = ua.overflowing_sub(ub);
                    let (diff, again) = diff.overflowing_sub(borrow as $unsigned);
                    words(u128::from(diff), u128::from(borrows || again))
                }
                Binary::Int(IntOp::Add(Wrap::May)) => Expect::Bits(ua.wrapping_add(ub) as u64),
                Binary::Int(IntOp::Sub(Wrap::May)) => Expect::Bits(ua.wrapping_sub(ub) as u64),
                Binary::Int(IntOp::Mul(Wrap::May)) => Expect::Bits(ua.wrapping_mul(ub) as u64),
                Binary::Int(IntOp::Add(Wrap::NotUnsigned)) => run(unsigned(ua.checked_add(ub))),
                Binary::Int(IntOp::Sub(Wrap::NotUnsigned)) => run(unsigned(ua.checked_sub(ub))),
                Binary::Int(IntOp::Mul(Wrap::NotUnsigned)) => run(unsigned(ua.checked_mul(ub))),
                Binary::Int(IntOp::Add(Wrap::NotSigned)) => run(signed(ia.checked_add(ib))),
                Binary::Int(IntOp::Sub(Wrap::NotSigned)) => run(signed(ia.checked_sub(ib))),
                Binary::Int(IntOp::Mul(Wrap::NotSigned)) => run(signed(ia.checked_mul(ib))),
                Binary::Int(IntOp::DivUnsigned) => run(unsigned(ua.checked_div(ub))),
                Binary::Int(IntOp::DivSigned) => run(signed(ia.checked_div(ib))),
                Binary::Int(IntOp::RemUnsigned) => run(unsigned(ua.checked_rem(ub))),
                Binary::Int(IntOp::RemSigned) => run(signed(ia.checked_rem(ib))),
                Binary::Int(IntOp::And) => Expect::Bits((ua & ub) as u64),
                Binary::Int(IntOp::Or) => Expect::Bits((ua | ub) as u64),
                Binary::Int(IntOp::Xor) => Expect::Bits((ua ^ ub) as u64),
                Binary::Int(IntOp::ShiftLeft) => {
                    run(unsigned(count.and_then(|by| ua.checked_shl(by))))
                }
                Binary::Int(IntOp::ShiftRightLogical) => {
                    run(unsigned(count.and_then(|by| ua.checked_shr(by))))
                }
                Binary::Int(IntOp::ShiftRightArithmetic) => {
                    run(signed(count.and_then(|by| ia.checked_shr(by))))
                }
                Binary::Checked(CheckedOp::Add, false) => decide(unsigned(ua.checked_add(ub))),
                Binary::Checked(CheckedOp::Sub, false) => decide(unsigned(ua.checked_sub(ub))),
                Binary::Checked(CheckedOp::Mul, false) => decide(unsigned(ua.checked_mul(ub))),
                Binary::Checked(CheckedOp::Div, false) => decide(unsigned(ua.checked_div(ub))),
                Binary::Checked(CheckedOp::Rem, false) => decide(unsigned(ua.checked_rem(ub))),
                Binary::Checked(CheckedOp::Add, true) => decide(signed(ia.checked_add(ib))),
                Binary::Checked(CheckedOp::Sub, true) => decide(signed(ia.checked_sub(ib))),
                Binary::Checked(CheckedOp::Mul, true) => decide(signed(ia.checked_mul(ib))),
                Binary::Checked(CheckedOp::Div, true) => decide(signed(ia.checked_div(ib))),
                Binary::Checked(CheckedOp::Rem, true) => decide(signed(ia.checked_rem(ib))),
                Binary::Checked(CheckedOp::ShiftLeft, _) => {
                    decide(unsigned(count.and_then(|by| ua.checked_shl(by))))
                }
                Binary::Checked(CheckedOp::ShiftRight, false) => {
                    decide(unsigned(count.and_then(|by| ua.checked_shr(by))))
                }
                Binary::Checked(CheckedOp::ShiftRight, true) => {
                    decide(signed(count.and_then(|by| ia.checked_shr(by))))
                }
                Binary::Compare(Compare::LessUnsigned) => Expect::Holds(ua < ub),
                Binary::Compare(Compare::LessSigned) => Expect::Holds(ia < ib),
                Binary::Compare(Compare::LessEqualUnsigned) => Expect::Holds(ua <= ub),
                Binary::Compare(Compare::LessEqualSigned) => Expect::Holds(ia <= ib),
                Binary::Compare(Compare::Equal) => Expect::Holds(ua == ub),
                Binary::Compare(Compare::NotEqual) => Expect::Holds(ua != ub),
            }
        }
    };
}

oracle!(oracle_8, u8, i8);
oracle!(oracle_16, u16, i16);
oracle!(oracle_32, u32, i32);
oracle!(oracle_64, u64, i64);

/// What an instruction gives at a width, by the integers of Rust.
fn expect(ty: Ty, op: Binary, a: u64, b: u64) -> Expect {
    match ty {
        Ty::I8 => oracle_8(op, a, b),
        Ty::I16 => oracle_16(op, a, b),
        Ty::I32 => oracle_32(op, a, b),
        _ => oracle_64(op, a, b),
    }
}

/// The number the bits of an integer are, read by its sign.
fn number_of(ty: Ty, signed: bool, bits: u64) -> i128 {
    match (ty, signed) {
        (Ty::I8, false) => i128::from(bits as u8),
        (Ty::I8, true) => i128::from(bits as u8 as i8),
        (Ty::I16, false) => i128::from(bits as u16),
        (Ty::I16, true) => i128::from(bits as u16 as i16),
        (Ty::I32, false) => i128::from(bits as u32),
        (Ty::I32, true) => i128::from(bits as u32 as i32),
        (_, false) => i128::from(bits),
        (_, true) => i128::from(bits as i64),
    }
}

/// The bits of a number at a type, when the type has the number.
fn bits_at(ty: Ty, signed: bool, number: i128) -> Option<u64> {
    match (ty, signed) {
        (Ty::I8, false) => u8::try_from(number).ok().map(u64::from),
        (Ty::I8, true) => i8::try_from(number).ok().map(|bits| u64::from(bits as u8)),
        (Ty::I16, false) => u16::try_from(number).ok().map(u64::from),
        (Ty::I16, true) => i16::try_from(number)
            .ok()
            .map(|bits| u64::from(bits as u16)),
        (Ty::I32, false) => u32::try_from(number).ok().map(u64::from),
        (Ty::I32, true) => i32::try_from(number)
            .ok()
            .map(|bits| u64::from(bits as u32)),
        (_, false) => u64::try_from(number).ok(),
        (_, true) => i64::try_from(number).ok().map(|bits| bits as u64),
    }
}

/// The bits a type has: ones up to its width.
fn ones(ty: Ty) -> u64 {
    match ty {
        Ty::I8 => 0xff,
        Ty::I16 => 0xffff,
        Ty::I32 => 0xffff_ffff,
        _ => u64::MAX,
    }
}

/// The numbers every instruction of a width is run on: the ends of both
/// ranges, their neighbours, the width, and one pattern of no shape.
fn samples(ty: Ty) -> Vec<u64> {
    let mask = ones(ty);
    let bits = u64::from(ty.bits().unwrap_or(64));
    let half = 1u64 << (bits - 1);
    let mut found = Vec::new();
    for value in [
        0,
        1,
        2,
        bits - 1,
        bits,
        half - 1,
        half,
        half + 1,
        mask - 1,
        mask,
        0x6b3a_91c5_d2e4_87f1 & mask,
    ] {
        if !found.contains(&value) {
            found.push(value);
        }
    }
    found
}

// ---- writing a program ------------------------------------------------------------------

/// What every function of checks names: the symbols a failure calls, and
/// the variants its instructions give back.
#[derive(Clone)]
struct Named {
    puts: SymbolId,
    exit: SymbolId,
    /// Two constructors without a field: `yes` first.
    dec: VariantId,
    /// For each integer type, `value(ty)` and `overflow`.
    options: Vec<(Ty, VariantId)>,
}

impl Named {
    fn new(builder: &mut Builder) -> Named {
        let puts = builder
            .symbol("puts", vec![CType::ConstPtr], Some(CType::Int))
            .expect("puts is declared");
        let exit = builder
            .symbol("exit", vec![CType::Int], None)
            .expect("exit is declared");
        let ctor = |name: &str, fields: Vec<Ty>| CtorDef {
            name: name.to_string(),
            fields,
            memory: None,
        };
        let dec = builder
            .variant("Same", vec![ctor("yes", vec![]), ctor("no", vec![])])
            .expect("a variant");
        let mut options = Vec::new();
        for ty in Ty::INTEGERS {
            let name = format!("Checked_{}", ty.integer_text().unwrap_or("int"));
            let ctors = vec![ctor("value", vec![ty]), ctor("overflow", vec![])];
            options.push((ty, builder.variant(&name, ctors).expect("a variant")));
        }
        Named {
            puts,
            exit,
            dec,
            options,
        }
    }

    fn option(&self, ty: Ty) -> VariantId {
        self.options
            .iter()
            .find(|(found, _)| *found == ty)
            .map(|(_, id)| *id)
            .expect("an integer type")
    }
}

/// One instruction that defines one value.
fn one(f: &mut FunctionBuilder<'_>, op: Op) -> ValueId {
    f.op(op).expect("an instruction")[0]
}

/// A block that takes these types, and its parameters.
fn block(f: &mut FunctionBuilder<'_>, params: &[Ty]) -> (BlockId, Vec<ValueId>) {
    f.block(params).expect("a block")
}

/// The block a case that disagrees goes to: it prints the name of the case
/// and ends the program with status 1.
fn failure(f: &mut FunctionBuilder<'_>, named: &Named, message: StringId) -> BlockId {
    let (fail, _) = block(f, &[]);
    f.at(fail).expect("the block");
    let text = one(f, Op::ConstString(message));
    f.op(Op::CallSymbol {
        symbol: named.puts,
        args: vec![CArg::Leaf(text)],
    })
    .expect("a call of puts");
    let status = one(f, Op::ConstI64(1));
    f.op(Op::CallSymbol {
        symbol: named.exit,
        args: vec![CArg::Leaf(status)],
    })
    .expect("a call of exit");
    f.end(End::Unreachable).expect("an end");
    fail
}

/// Ends the open block `at` with a test: `value` has the bits `bits` at
/// `ty`, or the program fails with `message`. It gives the block that is
/// open after it.
fn must_be(
    f: &mut FunctionBuilder<'_>,
    named: &Named,
    at: BlockId,
    (ty, value, bits): (Ty, ValueId, u64),
    message: StringId,
) -> BlockId {
    let fail = failure(f, named, message);
    let (next, _) = block(f, &[]);
    f.at(at).expect("the block");
    let want = one(f, Op::Const { ty, bits });
    let same = one(
        f,
        Op::IntCompare {
            op: Compare::Equal,
            ty,
            a: value,
            b: want,
            dec: named.dec,
        },
    );
    f.end(End::Switch {
        on: same,
        arms: vec![(0, next), (1, fail)],
    })
    .expect("a switch");
    f.at(next).expect("the block");
    next
}

/// Ends the open block `at` with a switch on what a checked instruction
/// gave: its value has the bits of `want`, or it has none when `want` is
/// `None`, or the program fails with `message`.
fn must_decide(
    f: &mut FunctionBuilder<'_>,
    named: &Named,
    at: BlockId,
    found: (Ty, ValueId, Option<u64>),
    message: StringId,
) -> BlockId {
    must_answer(f, named, at, found, (0, 1), message)
}

/// The same, on a variant whose constructor `full` holds the value and
/// whose constructor `empty` holds nothing.
fn must_answer(
    f: &mut FunctionBuilder<'_>,
    named: &Named,
    at: BlockId,
    (ty, found, want): (Ty, ValueId, Option<u64>),
    (full, empty): (u32, u32),
    message: StringId,
) -> BlockId {
    let (some, held) = block(f, &[ty]);
    let (none, _) = block(f, &[]);
    f.at(at).expect("the block");
    f.end(End::Switch {
        on: found,
        arms: vec![(full, some), (empty, none)],
    })
    .expect("a switch");
    match want {
        Some(bits) => {
            let fail = failure(f, named, message);
            f.at(none).expect("the block");
            f.end(End::Jump {
                to: fail,
                args: Vec::new(),
            })
            .expect("a jump");
            must_be(f, named, some, (ty, held[0], bits), message)
        }
        None => {
            let fail = failure(f, named, message);
            f.at(some).expect("the block");
            f.end(End::Jump {
                to: fail,
                args: Vec::new(),
            })
            .expect("a jump");
            f.at(none).expect("the block");
            none
        }
    }
}

/// The numbers of a width as values no optimizer knows: each is written to
/// a slot and read back, both with volatile accesses.
fn opaque(f: &mut FunctionBuilder<'_>, ty: Ty, values: &[u64]) -> Vec<ValueId> {
    let slot = one(f, Op::Slot(Lay::array(Lay::Leaf(ty), values.len() as u64)));
    let mut found = Vec::with_capacity(values.len());
    for (index, bits) in values.iter().enumerate() {
        let index = one(f, Op::ConstI64(index as u64));
        let at = one(
            f,
            Op::ElemAddr {
                base: slot,
                of: Lay::Leaf(ty),
                index,
                in_bounds: true,
            },
        );
        let value = one(f, Op::Const { ty, bits: *bits });
        f.op(Op::Store {
            to: at,
            value,
            volatile: true,
            unaligned: false,
        })
        .expect("a store");
        found.push(one(
            f,
            Op::Load {
                from: at,
                ty,
                volatile: true,
                unaligned: false,
            },
        ));
    }
    found
}

/// One case of the instructions on two integers: the instruction, the two
/// numbers by their place among the samples, what the oracle says, and the
/// name a failure prints.
struct Case {
    op: Binary,
    a: usize,
    b: usize,
    expect: Expect,
    message: StringId,
}

/// The function that runs every instruction on two integers of one width on
/// every pair of its samples.
fn binary_checks(builder: &mut Builder, named: &Named, ty: Ty) -> FuncId {
    let values = samples(ty);
    let kind = ty.integer_text().unwrap_or("int");
    let mut cases = Vec::new();
    for op in Binary::all() {
        for (a, x) in values.iter().enumerate() {
            for (b, y) in values.iter().enumerate() {
                if op.unary() && b > 0 {
                    continue;
                }
                let expect = expect(ty, op, *x, *y);
                if expect == Expect::NotRun {
                    continue;
                }
                let text = format!("{} {kind} {x}, {y}", op.text());
                let message = builder.string(text.as_bytes());
                cases.push(Case {
                    op,
                    a,
                    b,
                    expect,
                    message,
                });
            }
        }
    }
    let func = builder
        .declare_function(&format!("binary_{kind}"), Vec::new())
        .expect("a function");
    let mut function = builder.function(func).expect("the function opens");
    let f = &mut function;
    let (mut at, _) = block(f, &[]);
    let held = opaque(f, ty, &values);
    for case in cases {
        let (a, b) = (held[case.a], held[case.b]);
        at = match (case.op, case.expect) {
            (Binary::Int(op), Expect::Bits(bits)) => {
                let found = one(f, Op::Int { op, ty, a, b });
                must_be(f, named, at, (ty, found, bits), case.message)
            }
            (Binary::Checked(op, signed), expect) => {
                let found = one(
                    f,
                    Op::IntChecked {
                        op,
                        signed,
                        ty,
                        a,
                        b,
                        option: named.option(ty),
                    },
                );
                let want = match expect {
                    Expect::Bits(bits) => Some(bits),
                    _ => None,
                };
                must_decide(f, named, at, (ty, found, want), case.message)
            }
            (Binary::Unary(op), Expect::Bits(bits)) => {
                let found = one(f, Op::IntUnary { op, ty, a });
                must_be(f, named, at, (ty, found, bits), case.message)
            }
            (Binary::Wide(op, carry), Expect::Words(low, high)) => {
                let carry = match op.carries() {
                    true => Some(one(f, Op::Const { ty, bits: carry })),
                    false => None,
                };
                let found = f
                    .op(Op::IntWide {
                        op,
                        ty,
                        a,
                        b,
                        carry,
                    })
                    .expect("an instruction");
                let next = must_be(f, named, at, (ty, found[0], low), case.message);
                must_be(f, named, next, (ty, found[1], high), case.message)
            }
            (Binary::Compare(op), Expect::Holds(holds)) => {
                let found = one(
                    f,
                    Op::IntCompare {
                        op,
                        ty,
                        a,
                        b,
                        dec: named.dec,
                    },
                );
                let fail = failure(f, named, case.message);
                let (next, _) = block(f, &[]);
                f.at(at).expect("the block");
                let arms = match holds {
                    true => vec![(0, next), (1, fail)],
                    false => vec![(0, fail), (1, next)],
                };
                f.end(End::Switch { on: found, arms }).expect("a switch");
                f.at(next).expect("the block");
                next
            }
            (op, expect) => panic!("{op:?} gives {expect:?}"),
        };
    }
    f.end(End::Return(Vec::new())).expect("a return");
    function.finish().expect("the function is whole");
    func
}

/// The function that converts every sample of one width, read unsigned and
/// read signed, to every width and to every type.
fn conversion_checks(builder: &mut Builder, named: &Named, from: Ty) -> FuncId {
    /// One conversion, the sample it is of, and the name a failure prints.
    struct Conversion {
        signed: bool,
        to: Ty,
        /// The sign of the type it goes to, for a checked one.
        checked: Option<bool>,
        sample: usize,
        want: Option<u64>,
        message: StringId,
    }
    let values = samples(from);
    let kind = from.integer_text().unwrap_or("int");
    let sign = |signed: bool| if signed { " signed" } else { "" };
    let mut cases = Vec::new();
    for signed in [false, true] {
        for to in Ty::INTEGERS {
            let target = to.integer_text().unwrap_or("int");
            for (sample, bits) in values.iter().enumerate() {
                let number = number_of(from, signed, *bits);
                let text = format!("convert{} {kind} to {target} {bits}", sign(signed));
                cases.push(Conversion {
                    signed,
                    to,
                    checked: None,
                    sample,
                    // The bits at the other width are the number modulo two
                    // to that width.
                    want: Some((number as u64) & ones(to)),
                    message: builder.string(text.as_bytes()),
                });
                for to_signed in [false, true] {
                    let text = format!(
                        "convert checked{} {kind} to{} {target} {bits}",
                        sign(signed),
                        sign(to_signed)
                    );
                    cases.push(Conversion {
                        signed,
                        to,
                        checked: Some(to_signed),
                        sample,
                        want: bits_at(to, to_signed, number),
                        message: builder.string(text.as_bytes()),
                    });
                }
            }
        }
    }
    let func = builder
        .declare_function(&format!("convert_{kind}"), Vec::new())
        .expect("a function");
    let mut function = builder.function(func).expect("the function opens");
    let f = &mut function;
    let (mut at, _) = block(f, &[]);
    let held = opaque(f, from, &values);
    for case in cases {
        let a = held[case.sample];
        at = match case.checked {
            None => {
                let found = one(
                    f,
                    Op::Convert {
                        from,
                        signed: case.signed,
                        to: case.to,
                        a,
                    },
                );
                let bits = case.want.expect("a conversion gives bits");
                must_be(f, named, at, (case.to, found, bits), case.message)
            }
            Some(to_signed) => {
                let found = one(
                    f,
                    Op::ConvertChecked {
                        from,
                        from_signed: case.signed,
                        to: case.to,
                        to_signed,
                        a,
                        option: named.option(case.to),
                    },
                );
                must_decide(f, named, at, (case.to, found, case.want), case.message)
            }
        };
    }
    f.end(End::Return(Vec::new())).expect("a return");
    function.finish().expect("the function is whole");
    func
}

/// A program whose `main` calls each of the functions of checks in turn.
fn program_of(make: impl Fn(&mut Builder, &Named) -> Vec<FuncId>) -> Program {
    let mut builder = Builder::new();
    let named = Named::new(&mut builder);
    let checks = make(&mut builder, &named);
    with_main(builder, &checks)
}

/// The program of a builder, with a `main` that calls each of these
/// functions in turn.
fn with_main(mut builder: Builder, checks: &[FuncId]) -> Program {
    let main = builder
        .declare_function("main", Vec::new())
        .expect("main is declared");
    let mut function = builder.function(main).expect("main opens");
    block(&mut function, &[]);
    for func in checks {
        function
            .op(Op::Call {
                func: *func,
                args: Vec::new(),
            })
            .expect("a call");
    }
    function.end(End::Return(Vec::new())).expect("a return");
    function.finish().expect("main is whole");
    builder.set_main(main).expect("main is set");
    builder.finish().expect("the program is whole")
}

// ---- the tests --------------------------------------------------------------------------

#[test]
fn the_oracle_is_the_integers_of_rust() {
    // A few answers written out, so that the oracle is read against
    // something that is not itself.
    let add = Binary::Int(IntOp::Add(Wrap::May));
    assert_eq!(expect(Ty::I8, add, 200, 100), Expect::Bits(44));
    let exact = Binary::Int(IntOp::Add(Wrap::NotUnsigned));
    assert_eq!(expect(Ty::I8, exact, 200, 100), Expect::NotRun);
    let signed = Binary::Int(IntOp::Add(Wrap::NotSigned));
    assert_eq!(expect(Ty::I8, signed, 100, 100), Expect::NotRun);
    assert_eq!(expect(Ty::I8, signed, 0xff, 1), Expect::Bits(0));
    let div = Binary::Checked(CheckedOp::Div, true);
    assert_eq!(expect(Ty::I16, div, 0x8000, 0xffff), Expect::Nothing);
    assert_eq!(expect(Ty::I16, div, 0xfff9, 2), Expect::Bits(0xfffd));
    let shift = Binary::Checked(CheckedOp::ShiftRight, true);
    assert_eq!(
        expect(Ty::I32, shift, 0x8000_0000, 31),
        Expect::Bits(0xffff_ffff)
    );
    assert_eq!(expect(Ty::I32, shift, 1, 32), Expect::Nothing);
    let less = Binary::Compare(Compare::LessSigned);
    assert_eq!(expect(Ty::I64, less, u64::MAX, 0), Expect::Holds(true));
    assert_eq!(number_of(Ty::I16, true, 0x8000), -32768);
    assert_eq!(bits_at(Ty::I8, true, -1), Some(0xff));
    assert_eq!(bits_at(Ty::I8, false, -1), None);
    assert_eq!(bits_at(Ty::I8, true, 128), None);
}

#[test]
fn every_instruction_on_two_integers_of_eight_bits_agrees_with_rust() {
    let program = program_of(|builder, named| vec![binary_checks(builder, named, Ty::I8)]);
    assert_eq!(ran_both_ways(&program, "binary_i8"), "exit 0\n");
}

#[test]
fn every_instruction_on_two_integers_of_sixteen_bits_agrees_with_rust() {
    let program = program_of(|builder, named| vec![binary_checks(builder, named, Ty::I16)]);
    assert_eq!(ran_both_ways(&program, "binary_i16"), "exit 0\n");
}

#[test]
fn every_instruction_on_two_integers_of_thirty_two_bits_agrees_with_rust() {
    let program = program_of(|builder, named| vec![binary_checks(builder, named, Ty::I32)]);
    assert_eq!(ran_both_ways(&program, "binary_i32"), "exit 0\n");
}

#[test]
fn every_instruction_on_two_integers_of_sixty_four_bits_agrees_with_rust() {
    let program = program_of(|builder, named| vec![binary_checks(builder, named, Ty::I64)]);
    assert_eq!(ran_both_ways(&program, "binary_i64"), "exit 0\n");
}

#[test]
fn every_conversion_between_two_integer_types_agrees_with_rust() {
    let program = program_of(|builder, named| {
        Ty::INTEGERS
            .into_iter()
            .map(|from| conversion_checks(builder, named, from))
            .collect()
    });
    assert_eq!(ran_both_ways(&program, "conversions"), "exit 0\n");
}

/// A program that reads `text` as its whole.
fn read(text: &str) -> Program {
    let program = match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("{}\ndoes not read:\n{text}", lines.join("\n"));
        }
    };
    checked_text(&program);
    program
}

/// A struct that mixes every width, a variant whose constructors hold narrow
/// integers, an array of `i16`, and a constant of static data of each: every
/// leaf is stored, loaded and compared, and the size of each place is the one
/// C gives it.
const MEMORY: &str = r#"variant Decision { yes; no; }
variant Narrow { small(i8, i32); short(i16); none; }
layout Mixed = struct { i8, i16, i32, i64, i8 }
layout Held = struct { i16, Narrow, i8 }
symbol exit(int)
data d0: Mixed = { i8 200, i16 60000, i32 4000000000, 18000000000000000000, i8 7 }
data d1: [i16; 3] = { i16 1, i16 65535, i16 32768 }
data d2: Held = { i16 9, Narrow.small(i8 255, i32 2147483648), i8 1 }
data d3: Narrow = { Narrow.short(i16 513) }

function fail(v0: i64) -> () {
b0(v0: i64):
    callsymbol exit(v0)
    unreachable
}

function same8(v0: i8, v1: i8, v2: i64) -> () {
b0(v0: i8, v1: i8, v2: i64):
    v3 = compare eq i8 v0, v1 : Decision
    switch v3 { yes => b1, no => b2 }
b1():
    return
b2():
    call fail(v2)
    unreachable
}

function same16(v0: i16, v1: i16, v2: i64) -> () {
b0(v0: i16, v1: i16, v2: i64):
    v3 = compare eq i16 v0, v1 : Decision
    switch v3 { yes => b1, no => b2 }
b1():
    return
b2():
    call fail(v2)
    unreachable
}

function same32(v0: i32, v1: i32, v2: i64) -> () {
b0(v0: i32, v1: i32, v2: i64):
    v3 = compare eq i32 v0, v1 : Decision
    switch v3 { yes => b1, no => b2 }
b1():
    return
b2():
    call fail(v2)
    unreachable
}

function same64(v0: i64, v1: i64, v2: i64) -> () {
b0(v0: i64, v1: i64, v2: i64):
    v3 = compare eq i64 v0, v1 : Decision
    switch v3 { yes => b1, no => b2 }
b1():
    return
b2():
    call fail(v2)
    unreachable
}

function mixed(v0: ptr, v1: i64) -> () {
b0(v0: ptr, v1: i64):
    v2 = fieldaddr v0, Mixed, 0
    v3 = load v2 : i8
    v4 = const i8 200
    call same8(v3, v4, v1)
    v5 = fieldaddr v0, Mixed, 1
    v6 = load v5 : i16
    v7 = const i16 60000
    call same16(v6, v7, v1)
    v8 = fieldaddr v0, Mixed, 2
    v9 = load v8 : i32
    v10 = const i32 4000000000
    call same32(v9, v10, v1)
    v11 = fieldaddr v0, Mixed, 3
    v12 = load v11 : i64
    v13 = const 18000000000000000000
    call same64(v12, v13, v1)
    v14 = fieldaddr v0, Mixed, 4
    v15 = load v14 : i8
    v16 = const i8 7
    call same8(v15, v16, v1)
    return
}

function small(v0: Narrow, v1: i64) -> () {
b0(v0: Narrow, v1: i64):
    switch v0 { small => b1, short => b2, none => b3 }
b1(v2: i8, v3: i32):
    v4 = const i8 255
    call same8(v2, v4, v1)
    v5 = const i32 2147483648
    call same32(v3, v5, v1)
    return
b2(v6: i16):
    call fail(v1)
    unreachable
b3():
    call fail(v1)
    unreachable
}

function short(v0: Narrow, v1: i64) -> () {
b0(v0: Narrow, v1: i64):
    switch v0 { small => b1, short => b2, none => b3 }
b1(v2: i8, v3: i32):
    call fail(v1)
    unreachable
b2(v4: i16):
    v5 = const i16 513
    call same16(v4, v5, v1)
    return
b3():
    call fail(v1)
    unreachable
}

function start() -> () {
b0():
    // The sizes are those of the C structs: 1, pad, 2, 4, 8, 1 and pad.
    v0 = sizeof Mixed
    v1 = const 24
    v2 = const 1
    call same64(v0, v1, v2)
    v3 = sizeof [i16; 3]
    v4 = const 6
    call same64(v3, v4, v2)
    // A tag of one byte, and each constructor at 4, which its `i32`
    // aligns: 12. `Held` puts it at 4 and the byte after it at 16.
    v5 = sizeof Narrow
    v6 = const 12
    call same64(v5, v6, v2)
    v7 = sizeof Held
    v8 = const 20
    call same64(v7, v8, v2)
    // The constant, then a slot that every leaf is stored into.
    v9 = data d0
    v10 = const 2
    call mixed(v9, v10)
    v11 = slot Mixed
    v12 = const i8 200
    v13 = fieldaddr v11, Mixed, 0
    store v13, v12
    v14 = const i16 60000
    v15 = fieldaddr v11, Mixed, 1
    store v15, v14
    v16 = const i32 4000000000
    v17 = fieldaddr v11, Mixed, 2
    store v17, v16
    v18 = const 18000000000000000000
    v19 = fieldaddr v11, Mixed, 3
    store v19, v18
    v20 = const i8 7
    v21 = fieldaddr v11, Mixed, 4
    store v21, v20
    v22 = const 3
    call mixed(v11, v22)
    // The array of static data, by its elements.
    v23 = data d1
    v24 = const 4
    v25 = const 1
    v26 = elemaddr inbounds v23, i16, v25
    v27 = load v26 : i16
    v28 = const i16 65535
    call same16(v27, v28, v24)
    v29 = const 2
    v30 = elemaddr inbounds v23, i16, v29
    v31 = load v30 : i16
    v32 = const i16 32768
    call same16(v31, v32, v24)
    // A variant in a struct of static data, and one on its own.
    v33 = data d2
    v34 = const 5
    v35 = fieldaddr v33, Held, 1
    v36 = load v35 : Narrow
    call small(v36, v34)
    v37 = fieldaddr v33, Held, 0
    v38 = load v37 : i16
    v39 = const i16 9
    call same16(v38, v39, v34)
    v40 = data d3
    v41 = load v40 : Narrow
    v42 = const 6
    call short(v41, v42)
    // A variant stored and loaded again, over the other constructor.
    v43 = slot Held
    v44 = fieldaddr v43, Held, 1
    store v44, v41
    v45 = load v44 : Narrow
    v46 = const 7
    call short(v45, v46)
    v47 = const i8 255
    v48 = const i32 2147483648
    v49 = make Narrow.small(v47, v48)
    store v44, v49
    v50 = load v44 : Narrow
    v51 = const 8
    call small(v50, v51)
    return
}

main = start
"#;

#[test]
fn every_width_is_loaded_and_stored_and_stands_in_static_data() {
    let program = read(MEMORY);
    assert_eq!(ran_both_ways(&program, "memory"), "exit 0\n");
}

#[test]
fn a_constant_of_static_data_has_the_bytes_of_its_width() {
    let program = read(MEMORY);
    let module = match emit(&program, Target::X8664Linux, EmitOptions { facts: true }) {
        Ok(module) => module,
        Err(error) => panic!("the program has no LLVM IR: {error:?}"),
    };
    let line = module
        .lines()
        .find(|line| line.starts_with("@d.0 ="))
        .expect("the constant d0");
    assert_eq!(
        line,
        "@d.0 = private constant <{ i8, [1 x i8], i16, i32, i64, i8, [7 x i8] }> \
         <{ i8 200, [1 x i8] zeroinitializer, i16 60000, i32 4000000000, \
         i64 18000000000000000000, i8 7, [7 x i8] zeroinitializer }>, align 8"
    );
}

// ---- what the interpreter says of a proof that did not hold --------------------------

/// A function of two integers of one width that runs one instruction on
/// them and gives its result.
fn one_instruction(op: IntOp, ty: Ty) -> (Program, FuncId) {
    let mut builder = Builder::new();
    let func = builder
        .declare_function("run", vec![ty])
        .expect("a function");
    let mut function = builder.function(func).expect("the function opens");
    let (_, params) = block(&mut function, &[ty, ty]);
    let found = one(
        &mut function,
        Op::Int {
            op,
            ty,
            a: params[0],
            b: params[1],
        },
    );
    function.end(End::Return(vec![found])).expect("a return");
    function.finish().expect("the function is whole");
    (builder.finish().expect("the program is whole"), func)
}

/// What one instruction gives on two integers, by the interpreter.
fn interpret(op: IntOp, ty: Ty, a: u64, b: u64, strict: Strict) -> Result<Value, InterpError> {
    let (program, func) = one_instruction(op, ty);
    let args = [
        Value::integer(ty, a).expect("an integer"),
        Value::integer(ty, b).expect("an integer"),
    ];
    run_function(&program, target(), func, &args, Steps::DEFAULT, strict)
        .map(|(values, _)| values[0].clone())
}

#[test]
fn the_interpreter_checks_a_sum_marked_as_one_that_does_not_wrap() {
    let unsigned = IntOp::Add(Wrap::NotUnsigned);
    let signed = IntOp::Add(Wrap::NotSigned);
    // 200 + 100 does not fit a byte, and 100 + 100 fits an unsigned one only.
    let found = interpret(unsigned, Ty::I8, 200, 100, Strict::Yes);
    assert!(
        matches!(found, Err(InterpError::FactWasWrong { .. })),
        "{found:?}"
    );
    assert_eq!(
        interpret(unsigned, Ty::I8, 100, 100, Strict::Yes),
        Ok(Value::I8(200))
    );
    let found = interpret(signed, Ty::I8, 100, 100, Strict::Yes);
    assert!(
        matches!(found, Err(InterpError::FactWasWrong { .. })),
        "{found:?}"
    );
    // -1 + 1 fits a signed byte, and wraps an unsigned one.
    assert_eq!(
        interpret(signed, Ty::I8, 255, 1, Strict::Yes),
        Ok(Value::I8(0))
    );
    // Trusted, the fact changes nothing: the value is the one modulo 256.
    assert_eq!(
        interpret(unsigned, Ty::I8, 200, 100, Strict::No),
        Ok(Value::I8(44))
    );
    assert_eq!(
        interpret(
            IntOp::Mul(Wrap::NotSigned),
            Ty::I32,
            0x1_0000,
            0x1_0000,
            Strict::No
        ),
        Ok(Value::I32(0))
    );
}

#[test]
fn the_interpreter_has_no_result_for_what_a_proof_ruled_out() {
    for (op, ty, a, b) in [
        (IntOp::DivUnsigned, Ty::I16, 7, 0),
        (IntOp::RemSigned, Ty::I64, 7, 0),
        (IntOp::DivSigned, Ty::I8, 0x80, 0xff),
        (IntOp::RemSigned, Ty::I32, 0x8000_0000, 0xffff_ffff),
        (IntOp::ShiftLeft, Ty::I8, 1, 8),
        (IntOp::ShiftRightLogical, Ty::I16, 1, 0xffff),
        (IntOp::ShiftRightArithmetic, Ty::I64, 1, 64),
    ] {
        for strict in [Strict::No, Strict::Yes] {
            let found = interpret(op, ty, a, b, strict);
            assert!(
                matches!(found, Err(InterpError::NoResult { .. })),
                "{op:?} at {ty:?} of {a} and {b}: {found:?}"
            );
        }
    }
    // The lowest value divided by -1 is a quotient of unsigned numbers.
    assert_eq!(
        interpret(IntOp::DivUnsigned, Ty::I8, 0x80, 0xff, Strict::Yes),
        Ok(Value::I8(0))
    );
}

// ---- what the verifier refuses ---------------------------------------------------------

/// The kinds of the errors the verifier finds in a program.
fn refused(text: &str) -> Vec<RirErrorKind> {
    let program = match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("{}\ndoes not read:\n{text}", lines.join("\n"));
        }
    };
    match verify(&program) {
        Ok(()) => Vec::new(),
        Err(errors) => errors.iter().map(|error| error.kind).collect(),
    }
}

/// A program of one function, `run`, of these lines.
fn run_of(params: &str, body: &str) -> String {
    format!(
        "variant Dec {{ yes; no; }}\nvariant Option8 {{ value(i8); overflow; }}\n\n\
         function run({params}) -> () {{\nb0({params}):\n{body}    return\n}}\n"
    )
}

#[test]
fn an_instruction_on_integers_takes_operands_of_the_type_it_names() {
    let wrong = |kinds: &[RirErrorKind]| {
        kinds
            .iter()
            .filter(|kind| matches!(kind, RirErrorKind::WrongType { .. }))
            .count()
    };
    let text = run_of("v0: i8, v1: i16", "    v2 = int add i8 v0, v1\n");
    assert_eq!(wrong(&refused(&text)), 1);
    let text = run_of("v0: i8, v1: i8", "    v2 = int add i16 v0, v1\n");
    assert_eq!(wrong(&refused(&text)), 2);
    let text = run_of("v0: i8, v1: i8", "    v2 = compare slt i8 v0, v1 : Dec\n");
    assert_eq!(refused(&text), Vec::new());
    let text = run_of("v0: i16", "    v1 = convert i8 to i32 v0\n");
    assert_eq!(wrong(&refused(&text)), 1);
    let text = run_of("v0: i16", "    v1 = convert signed i16 to i16 v0\n");
    assert_eq!(refused(&text), Vec::new());
}

#[test]
fn a_checked_instruction_gives_an_option_of_its_type() {
    let text = run_of(
        "v0: i8, v1: i8",
        "    v2 = checked add signed i8 v0, v1 : Option8\n",
    );
    assert_eq!(refused(&text), Vec::new());
    let text = run_of(
        "v0: i16, v1: i16",
        "    v2 = checked add i16 v0, v1 : Option8\n",
    );
    assert!(
        matches!(
            refused(&text).as_slice(),
            [RirErrorKind::NotAnOptionOf { ty: Ty::I16, .. }]
        ),
        "{:?}",
        refused(&text)
    );
    let text = run_of(
        "v0: i64",
        "    v1 = convert checked i64 to signed i8 v0 : Option8\n",
    );
    assert_eq!(refused(&text), Vec::new());
    let text = run_of("v0: i64", "    v1 = convert checked i64 to i32 v0 : Dec\n");
    assert!(
        matches!(
            refused(&text).as_slice(),
            [RirErrorKind::NotAnOptionOf { ty: Ty::I32, .. }]
        ),
        "{:?}",
        refused(&text)
    );
}

#[test]
fn a_constant_fits_the_width_of_its_type() {
    let text = run_of(
        "v0: i8",
        "    v1 = const i8 255\n    v2 = const i16 65535\n",
    );
    assert_eq!(refused(&text), Vec::new());
    let text = run_of("v0: i8", "    v1 = const i8 256\n");
    assert_eq!(
        refused(&text),
        vec![RirErrorKind::ConstTooWide {
            ty: Ty::I8,
            bits: 256
        }]
    );
    // A constant of static data is held to the same.
    let mut builder = Builder::new();
    let made = builder.data(
        Lay::Leaf(Ty::I16),
        vec![Datum::Int {
            ty: Ty::I16,
            bits: 65536,
        }],
    );
    made.expect("the builder takes the constant");
    let program = builder.finish().expect("the program is whole");
    let kinds: Vec<RirErrorKind> = match verify(&program) {
        Ok(()) => Vec::new(),
        Err(errors) => errors.iter().map(|error| error.kind).collect(),
    };
    assert_eq!(
        kinds,
        vec![RirErrorKind::ConstTooWide {
            ty: Ty::I16,
            bits: 65536
        }]
    );
}

#[test]
fn the_text_form_refuses_an_instruction_on_a_type_that_is_no_integer() {
    for line in [
        "    v2 = int add ptr v0, v1\n",
        "    v2 = int plus i8 v0, v1\n",
        "    v2 = compare lt i8 v0, v1 : Dec\n",
        "    v2 = checked neg i8 v0, v1 : Option8\n",
        "    v2 = convert i8 to signed i16 v0\n",
        "    v2 = convert i8 i16 v0\n",
        "    v2 = const byte 3\n",
    ] {
        let text = run_of("v0: i8, v1: i8", line);
        assert!(parse_program(&text).is_err(), "{line}");
    }
}

// ---- the rows of `fixed_integers.lus` ----------------------------------------------------------

/// A sign and a width: one of the eight integer types of the language.
type Kind = (bool, Ty);

/// The eight integer types.
fn kinds() -> Vec<Kind> {
    let mut found = Vec::new();
    for signed in [false, true] {
        for ty in Ty::INTEGERS {
            found.push((signed, ty));
        }
    }
    found
}

/// How a name writes a type: `u8`, `i64`.
fn kind_text((signed, ty): Kind) -> String {
    let sign = if signed { "i" } else { "u" };
    format!("{sign}{}", ty.bits().unwrap_or(64))
}

/// The table of externs and the table of leaves over a core that declares
/// the integers as `fixed_integers.lus` does: `Sign` and `Width`, `FixedInteger(sign,
/// width)`, and each extern of the file under its qualified name, which says
/// which name of the table of the library it is. The table reads that name
/// and the types of a call, so each extern is declared at a type of no
/// interest.
struct Rows<'r> {
    b: Core,
    cx: Cx<'r>,
    levels: LevelGraph,
    table: Leaves<'r>,
    externs: Externs,
    ids: BTreeMap<String, GlobalId>,
    values: BTreeMap<String, CoreValue<'r>>,
}

impl<'r> Rows<'r> {
    fn new(region: &'r Region) -> Rows<'r> {
        let mut b = Core::new();
        let mut qualified = BTreeMap::new();
        let mut terms: Vec<(String, lus_core::ids::TermId)> = Vec::new();
        // Sign = ghost type { Unsigned, Signed } and Width = ghost type { Bits8, .. }.
        let sign = b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let width = b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let mut keys = Vec::new();
        for name in ["Unsigned", "Signed"] {
            keys.push((name, b.declare_ctor(sign, name, &[], &[])));
        }
        for name in ["Bits8", "Bits16", "Bits32", "Bits64"] {
            keys.push((name, b.declare_ctor(width, name, &[], &[])));
        }
        for (name, ctor) in &keys {
            terms.push((format!(".{name}"), b.ctor(*ctor)));
        }
        let (sign_ty, width_ty) = (b.type_con(sign), b.type_con(width));
        terms.push(("Sign".to_string(), sign_ty));
        terms.push(("Width".to_string(), width_ty));
        // extern Integer: function (sign: Sign, width: Width) -> free Type;
        let params = [
            b.written(Written::None, "sign", sign_ty),
            b.written(Written::None, "width", width_ty),
        ];
        let many = b.sort_of(SortClass::Many);
        let former_ty = b.pi(&params, many);
        let former = b.declare("FixedInteger", former_ty);
        qualified.insert(former, "fixed_integers.FixedInteger".to_string());
        let zero = b.sort_of(SortClass::Zero);
        let fact = b.declare("Fact", zero);
        let fact = b.global(fact);
        terms.push(("Fact".to_string(), fact));
        let dec = b.declare_type_of("Dec", &[], &[], Some(Class::Many));
        b.declare_ctor(dec, "Yes", &[], &[]);
        b.declare_ctor(dec, "No", &[], &[]);
        terms.push(("Dec".to_string(), b.type_con(dec)));
        // Result = type (T: Type, E: Type) { Ok(value: T), Error(reason: E) }
        let (sort, other) = (b.sort(), b.sort());
        let (value_ty, reason_ty) = (b.erased("T", sort), b.erased("E", other));
        let result = b.declare_type("Result", &[value_ty, reason_ty], &[]);
        let under = b.var(1);
        let value = b.written(Written::None, "value", under);
        b.declare_ctor(result, "Ok", &[value], &[]);
        let under = b.var(0);
        let reason = b.written(Written::None, "reason", under);
        b.declare_ctor(result, "Error", &[reason], &[]);
        // Option = type (T: Type) { None, Some(value: T) }
        let sort = b.sort();
        let of = b.erased("T", sort);
        let option = b.declare_type("Option", &[of], &[]);
        b.declare_ctor(option, "None", &[], &[]);
        let under = b.var(0);
        let value = b.written(Written::None, "value", under);
        b.declare_ctor(option, "Some", &[value], &[]);
        let ctor_of = |name: &str| {
            keys.iter()
                .find(|(found, _)| *found == name)
                .map(|(_, ctor)| *ctor)
                .expect("a key")
        };
        for kind in kinds() {
            let name = kind_text(kind);
            // `Integer` of its keys: `fixed_integers.lus` defines `u8` to `i64` as
            // these, and a definition unfolds.
            let sign = b.ctor(ctor_of(if kind.0 { "Signed" } else { "Unsigned" }));
            let width = b.ctor(ctor_of(&format!("Bits{}", kind.1.bits().unwrap_or(64))));
            let head = b.global(former);
            let integer = b.app(head, &[sign, width]);
            terms.push((format!("Integer({name})"), integer));
            let head = b.type_con(result);
            terms.push((format!("Result({name})"), b.app(head, &[integer, fact])));
            let head = b.type_con(option);
            terms.push((format!("Option({name})"), b.app(head, &[integer])));
            // Two words of the type, as `mul_wide` and `add_carry` give
            // them: a record of two leaves.
            let words = b.declare_type_of(&format!("Words_{name}"), &[], &[], Some(Class::Many));
            let fields = [
                b.written(Written::None, "low", integer),
                b.written(Written::None, "high", integer),
            ];
            b.declare_ctor(words, "Words", &fields, &[]);
            terms.push((format!("Words({name})"), b.type_con(words)));
        }
        // extern Unaligned: function (T: free Type) -> free Type; of bytes.lus,
        // and Packet = type { Packet(tag: u8, value: Unaligned(u32), tail:
        // u16) }, a record with a field at alignment 1.
        let sort = b.sort_of(SortClass::Many);
        let param = b.written(Written::None, "T", sort);
        let many = b.sort_of(SortClass::Many);
        let unaligned_ty = b.pi(&[param], many);
        let unaligned = b.declare("Unaligned", unaligned_ty);
        qualified.insert(unaligned, "bytes.Unaligned".to_string());
        let integer_of = |b: &mut Core, sign: &str, width: &str| {
            let (sign, width) = (b.ctor(ctor_of(sign)), b.ctor(ctor_of(width)));
            let head = b.global(former);
            b.app(head, &[sign, width])
        };
        let half = integer_of(&mut b, "Unsigned", "Bits32");
        let head = b.global(unaligned);
        let loose_half = b.app(head, &[half]);
        let packet = b.declare_type_of("Packet", &[], &[], Some(Class::Many));
        let tag_ty = integer_of(&mut b, "Unsigned", "Bits8");
        let tail_ty = integer_of(&mut b, "Unsigned", "Bits16");
        let fields = [
            b.written(Written::None, "tag", tag_ty),
            b.written(Written::None, "value", loose_half),
            b.written(Written::None, "tail", tail_ty),
        ];
        b.declare_ctor(packet, "Packet", &fields, &[]);
        let packet = b.type_con(packet);
        let head = b.global(unaligned);
        let loose_packet = b.app(head, &[packet]);
        terms.push(("Packet".to_string(), packet));
        terms.push(("Unaligned(Packet)".to_string(), loose_packet));
        terms.push(("Unaligned(u32)".to_string(), loose_half));
        let mut ids = BTreeMap::new();
        let mut names: Vec<String> = IntegerRow::ALL
            .iter()
            .map(|row| qualified_name(*row))
            .collect();
        // The reads and the writes of memory.lus, and an extern of a
        // program, which is a C symbol.
        names.extend(
            [
                "memory.read",
                "memory.write",
                "memory.read_at",
                "memory.write_at",
                "hand.take",
            ]
            .map(String::from),
        );
        for name in names {
            let short = name.rsplit('.').next().unwrap_or(&name);
            let id = b.declare(short, fact);
            qualified.insert(id, name.clone());
            ids.insert(name, id);
        }
        // extern Pointer: function (T: Type) -> free Type; the library that has it
        // is the one whose integers are generic in their keys.
        let sort = b.sort();
        let param = b.written(Written::None, "T", sort);
        let many = b.sort_of(SortClass::Many);
        let reference_ty = b.pi(&[param], many);
        let reference = b.declare("Pointer", reference_ty);
        qualified.insert(reference, "memory.Pointer".to_string());
        // The checker gives a size to the declared types of the backend's
        // table: `Integer` at a closed width, and `Pointer`. `Unaligned(T)` has a
        // size when `T` has one (`lang.md` 3.3).
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersFixedInteger, Found::Global(former));
        builtins.set(Known::FixedIntegersSign, Found::Type(sign));
        builtins.set(
            Known::FixedIntegersSignUnsigned,
            Found::Ctor(ctor_of("Unsigned")),
        );
        builtins.set(
            Known::FixedIntegersSignSigned,
            Found::Ctor(ctor_of("Signed")),
        );
        builtins.set(Known::FixedIntegersWidth, Found::Type(width));
        builtins.set_all(
            Known::WIDTHS,
            ["Bits8", "Bits16", "Bits32", "Bits64"].map(|name| Found::Ctor(ctor_of(name))),
        );
        builtins.set(Known::MemoryPointer, Found::Global(reference));
        builtins.set(Known::BytesUnaligned, Found::Global(unaligned));
        for (id, name) in &qualified {
            b.note_known(*id, name);
        }
        let levels = b.level_graph();
        let cx = b.take_cx(region);
        let values = terms
            .into_iter()
            .map(|(name, term)| {
                let value = eval(&cx, &Env::empty(), term).expect("a term evaluates");
                (name, value)
            })
            .collect();
        let externs = Externs::new(&cx);
        let mut table = Leaves::new();
        table.declare_types(&cx);
        Rows {
            b,
            cx,
            levels,
            table,
            externs,
            ids,
            values,
        }
    }

    /// A value of the core by the name this fixture gave it.
    fn value(&self, name: &str) -> CoreValue<'r> {
        self.values
            .get(name)
            .cloned()
            .unwrap_or_else(|| panic!("no value {name}"))
    }

    /// `FixedInteger(sign, width)` of a type.
    fn integer(&self, kind: Kind) -> CoreValue<'r> {
        self.value(&format!("Integer({})", kind_text(kind)))
    }

    /// An argument that holds nothing at runtime.
    fn erased(&self) -> ExternArg<'r> {
        ExternArg {
            presence: Presence::Erased,
            ty: self.value("Fact"),
            value: None,
        }
    }

    /// A key: nothing is passed, and its value is closed at the call.
    fn key(&self, name: &str) -> ExternArg<'r> {
        let ty = if name.starts_with(".W") {
            "Width"
        } else {
            "Sign"
        };
        ExternArg {
            presence: Presence::Erased,
            ty: self.value(ty),
            value: Some(self.value(name)),
        }
    }

    /// The key that is the sign of a type.
    fn sign(&self, kind: Kind) -> ExternArg<'r> {
        self.key(if kind.0 { ".Signed" } else { ".Unsigned" })
    }

    /// The key that is the width of a type.
    fn width(&self, kind: Kind) -> ExternArg<'r> {
        self.key(&format!(".Bits{}", kind.1.bits().unwrap_or(64)))
    }

    /// An argument of that type, in the program.
    fn runtime(&self, ty: CoreValue<'r>) -> ExternArg<'r> {
        ExternArg {
            presence: Presence::Leaves,
            ty,
            value: None,
        }
    }

    /// Plans a call of an extern with these arguments and this result type.
    fn plan(&mut self, qualified: &str, args: &[ExternArg<'r>], result: &CoreValue<'r>) -> Plan {
        self.try_plan(qualified, args, result)
            .unwrap_or_else(|error| panic!("{qualified} is planned: {error:?}"))
    }

    /// The same, or why the table refuses the call.
    fn try_plan(
        &mut self,
        qualified: &str,
        args: &[ExternArg<'r>],
        result: &CoreValue<'r>,
    ) -> Result<Plan, LowerError> {
        let id = *self.ids.get(qualified).expect("the extern is declared");
        let call = ExternCall {
            extern_id: id,
            origin: Origin(1),
            depth: Lvl(0),
            scope: &[],
            args,
            result,
        };
        let b = &self.b;
        let names = |name: Name| b.text(name);
        self.externs.plan(
            &mut self.cx,
            &mut self.levels,
            &names,
            &mut self.table,
            &call,
        )
    }

    /// A `Type` argument: nothing is passed, and the row reads the type.
    fn of_type(&self, name: &str) -> ExternArg<'r> {
        ExternArg {
            presence: Presence::Erased,
            ty: self.value("Fact"),
            value: Some(self.value(name)),
        }
    }

    /// An argument in the program that is an address: the row reads the
    /// type of its cell off its `Type` argument.
    fn address(&self) -> ExternArg<'r> {
        self.runtime(self.value("Dec"))
    }

    /// What a place in memory of a type holds.
    fn lay(&mut self, name: &str) -> Lay {
        let ty = self.value(name);
        let b = &self.b;
        let names = |name: Name| b.text(name);
        self.table
            .lay_of(&mut self.cx, &mut self.levels, &names, Lvl(0), &ty)
            .expect("the type has a layout")
    }

    /// The leaves of a type.
    fn leaves(&mut self, ty: &CoreValue<'r>) -> Vec<Ty> {
        let b = &self.b;
        let names = |name: Name| b.text(name);
        self.table
            .leaves_of(&mut self.cx, &mut self.levels, &names, Lvl(0), ty)
            .expect("the type has leaves")
    }

    /// A call of a row on two integers of one type: its two keys, the two
    /// operands, and the two erased arguments a row may have after them.
    fn binary(&mut self, row: IntegerRow, kind: Kind, result: &CoreValue<'r>) -> Plan {
        let operand = self.runtime(self.integer(kind));
        let args = [
            self.sign(kind),
            self.width(kind),
            operand.clone(),
            operand,
            self.erased(),
            self.erased(),
        ];
        self.plan(&qualified_name(row), &args, result)
    }
}

/// The rows on two integers, each with the instruction it is at a sign.
fn binary_rows(signed: bool) -> Vec<(IntegerRow, Binary)> {
    let exact = if signed {
        Wrap::NotSigned
    } else {
        Wrap::NotUnsigned
    };
    let by_sign = |unsigned: IntOp, with_sign: IntOp| if signed { with_sign } else { unsigned };
    vec![
        (IntegerRow::AddExact, Binary::Int(IntOp::Add(exact))),
        (IntegerRow::SubExact, Binary::Int(IntOp::Sub(exact))),
        (IntegerRow::MulExact, Binary::Int(IntOp::Mul(exact))),
        (
            IntegerRow::DivExact,
            Binary::Int(by_sign(IntOp::DivUnsigned, IntOp::DivSigned)),
        ),
        (
            IntegerRow::RemExact,
            Binary::Int(by_sign(IntOp::RemUnsigned, IntOp::RemSigned)),
        ),
        (IntegerRow::And, Binary::Int(IntOp::And)),
        (IntegerRow::Or, Binary::Int(IntOp::Or)),
        (IntegerRow::Xor, Binary::Int(IntOp::Xor)),
        (
            IntegerRow::Min,
            Binary::Int(by_sign(IntOp::MinUnsigned, IntOp::MinSigned)),
        ),
        (
            IntegerRow::Max,
            Binary::Int(by_sign(IntOp::MaxUnsigned, IntOp::MaxSigned)),
        ),
        (IntegerRow::RotateLeft, Binary::Int(IntOp::RotateLeft)),
        (IntegerRow::RotateRight, Binary::Int(IntOp::RotateRight)),
        (IntegerRow::Shl, Binary::Int(IntOp::ShiftLeft)),
        (
            IntegerRow::Shr,
            Binary::Int(by_sign(
                IntOp::ShiftRightLogical,
                IntOp::ShiftRightArithmetic,
            )),
        ),
        (
            IntegerRow::Lt,
            Binary::Compare(if signed {
                Compare::LessSigned
            } else {
                Compare::LessUnsigned
            }),
        ),
        (
            IntegerRow::Le,
            Binary::Compare(if signed {
                Compare::LessEqualSigned
            } else {
                Compare::LessEqualUnsigned
            }),
        ),
        (IntegerRow::Eq, Binary::Compare(Compare::Equal)),
        (IntegerRow::Ne, Binary::Compare(Compare::NotEqual)),
        (IntegerRow::AddWrap, Binary::Int(IntOp::Add(Wrap::May))),
        (IntegerRow::SubWrap, Binary::Int(IntOp::Sub(Wrap::May))),
        (IntegerRow::MulWrap, Binary::Int(IntOp::Mul(Wrap::May))),
        (
            IntegerRow::AddChecked,
            Binary::Checked(CheckedOp::Add, signed),
        ),
        (
            IntegerRow::SubChecked,
            Binary::Checked(CheckedOp::Sub, signed),
        ),
        (
            IntegerRow::MulChecked,
            Binary::Checked(CheckedOp::Mul, signed),
        ),
        (
            IntegerRow::DivChecked,
            Binary::Checked(CheckedOp::Div, signed),
        ),
        (
            IntegerRow::RemChecked,
            Binary::Checked(CheckedOp::Rem, signed),
        ),
        (
            IntegerRow::ShlChecked,
            Binary::Checked(CheckedOp::ShiftLeft, signed),
        ),
        (
            IntegerRow::ShrChecked,
            Binary::Checked(CheckedOp::ShiftRight, signed),
        ),
    ]
}

/// The numbers a row is run on: fewer than an instruction is, since each
/// pair is a call.
fn row_samples(ty: Ty) -> Vec<u64> {
    let mask = ones(ty);
    let bits = u64::from(ty.bits().unwrap_or(64));
    let half = 1u64 << (bits - 1);
    vec![0, 1, bits - 1, half - 1, half, mask]
}

/// A function of the integers `takes` that is one planned call of a row on
/// them: what the lowering of a body writes for the call.
fn row_function(
    builder: &mut Builder,
    name: &str,
    plan: &Plan,
    takes: &[Ty],
    before: usize,
    after: usize,
    results: Vec<Ty>,
) -> FuncId {
    let func = builder.declare_function(name, results).expect("a function");
    let mut function = builder.function(func).expect("the function opens");
    let (at, params) = block(&mut function, takes);
    let mut args: Vec<Vec<ValueId>> = vec![Vec::new(); before];
    args.extend(params.iter().map(|param| vec![*param]));
    args.extend(vec![Vec::new(); after]);
    let (program, body) = function.parts();
    let done = plan
        .emit(program, body, at, &args)
        .unwrap_or_else(|error| panic!("{name} is written: {error:?}"));
    assert!(!done.ended);
    function.at(done.block).expect("the block is open");
    function.end(End::Return(done.leaves)).expect("a return");
    function.finish().expect("the function is whole");
    func
}

/// The instructions of a function, in order.
fn ops_of(program: &Program, func: FuncId) -> Vec<Op> {
    let function = program.function(func).expect("the function");
    function
        .blocks
        .iter()
        .flat_map(|block| block.insts.iter())
        .map(|inst| inst.op.clone())
        .collect()
}

/// The constructor of a variant that holds one leaf, and the one that holds
/// nothing.
fn full_and_empty(program: &Program, id: VariantId) -> (u32, u32) {
    let def = program.variant(id).expect("the variant");
    let place = |full: bool| {
        def.ctors
            .iter()
            .position(|ctor| ctor.fields.is_empty() != full)
            .expect("a constructor") as u32
    };
    (place(true), place(false))
}

/// One function of a row at a type, with what its instruction is.
struct RowFunction {
    func: FuncId,
    row: IntegerRow,
    kind: Kind,
    op: Binary,
    /// The leaf it gives back.
    result: Ty,
}

/// Every row on two integers, at every sign and width, as one function
/// each.
fn binary_row_functions(rows: &mut Rows) -> Vec<RowFunction> {
    let mut planned = Vec::new();
    for kind in kinds() {
        for (row, op) in binary_rows(kind.0) {
            let result = match op {
                Binary::Int(_) => rows.integer(kind),
                Binary::Compare(_) => rows.value("Dec"),
                Binary::Checked(..) => rows.value(&format!("Result({})", kind_text(kind))),
                Binary::Unary(_) | Binary::Wide(..) => panic!("{op:?} is no row on two"),
            };
            let leaves = rows.leaves(&result);
            let plan = rows.binary(row, kind, &result);
            planned.push((row, kind, op, plan, leaves));
        }
    }
    let builder = rows.table.builder_mut();
    let mut found = Vec::new();
    for (row, kind, op, plan, leaves) in planned {
        let short = row.known().name();
        let name = format!("{short}_{}", kind_text(kind));
        let [result] = leaves.as_slice() else {
            panic!("{name} gives {leaves:?}");
        };
        let func = row_function(
            builder,
            &name,
            &plan,
            &[kind.1, kind.1],
            2,
            2,
            leaves.clone(),
        );
        found.push(RowFunction {
            func,
            row,
            kind,
            op,
            result: *result,
        });
    }
    found
}

/// The program of a table once its functions are written.
fn finished(rows: Rows, main: Option<FuncId>) -> Program {
    let mut table = rows.table;
    if let Some(main) = main {
        table.builder_mut().set_main(main).expect("main is set");
    }
    let (_, builder) = table.into_parts();
    builder.finish().expect("the program is whole")
}

#[test]
fn the_eight_integer_types_are_one_leaf_each_of_their_width() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    for kind in kinds() {
        let integer = rows.integer(kind);
        assert_eq!(rows.leaves(&integer), vec![kind.1], "{}", kind_text(kind));
    }
    // The two signs of one width are one runtime type, so the variant of a
    // checked result is one variant for both.
    let unsigned = rows.value("Result(u16)");
    let signed = rows.value("Result(i16)");
    assert_eq!(rows.leaves(&unsigned), rows.leaves(&signed));
    let program = finished(rows, None);
    let names: Vec<&str> = program
        .variants
        .iter()
        .map(|def| def.name.as_str())
        .collect();
    assert_eq!(names, vec!["Result_i16"]);
}

#[test]
fn each_row_on_two_integers_is_the_one_instruction_its_keys_choose() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let functions = binary_row_functions(&mut rows);
    assert_eq!(functions.len(), 28 * 8);
    let program = finished(rows, None);
    checked_text(&program);
    for found in &functions {
        let ops = ops_of(&program, found.func);
        let function = program.function(found.func).expect("the function");
        let (a, b) = (function.params()[0].0, function.params()[1].0);
        let ty = found.kind.1;
        let first = ops.first().expect("an instruction");
        let said = format!("{:?} at {}", found.row, kind_text(found.kind));
        match found.op {
            Binary::Int(op) => {
                assert_eq!(ops, vec![Op::Int { op, ty, a, b }], "{said}");
                assert_eq!(found.result, ty);
            }
            Binary::Compare(op) => {
                let Ty::Variant(dec) = found.result else {
                    panic!("{said} gives {:?}", found.result);
                };
                assert_eq!(ops, vec![Op::IntCompare { op, ty, a, b, dec }], "{said}");
            }
            // The checked instruction, then the `Result` made of what it
            // gave: one constructor in each of two blocks. Where the result
            // fits, an add, a subtract or a multiply is computed again with
            // the flag that says it does not wrap.
            Binary::Checked(op, signed) => {
                assert!(
                    matches!(first, Op::IntChecked { op: found, signed: sign, ty: at, a: x, b: y, .. }
                        if (*found, *sign, *at, *x, *y) == (op, signed, ty, a, b)),
                    "{said}: {first:?}"
                );
                let makes = ops
                    .iter()
                    .filter(|op| matches!(op, Op::Make { .. }))
                    .count();
                let wrap = if signed {
                    Wrap::NotSigned
                } else {
                    Wrap::NotUnsigned
                };
                let exact = match op {
                    CheckedOp::Add => vec![Op::Int {
                        op: IntOp::Add(wrap),
                        ty,
                        a,
                        b,
                    }],
                    CheckedOp::Sub => vec![Op::Int {
                        op: IntOp::Sub(wrap),
                        ty,
                        a,
                        b,
                    }],
                    CheckedOp::Mul => vec![Op::Int {
                        op: IntOp::Mul(wrap),
                        ty,
                        a,
                        b,
                    }],
                    _ => Vec::new(),
                };
                let again: Vec<Op> = ops
                    .iter()
                    .filter(|op| matches!(op, Op::Int { .. }))
                    .cloned()
                    .collect();
                assert_eq!(again, exact, "{said}");
                assert_eq!((ops.len(), makes), (3 + exact.len(), 2), "{said}");
            }
            Binary::Unary(_) | Binary::Wide(..) => panic!("{said} is no row on two"),
        }
    }
}

#[test]
fn every_row_on_two_integers_agrees_with_rust_interpreted_and_built() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let functions = binary_row_functions(&mut rows);
    let builder = rows.table.builder_mut();
    let named = Named::new(builder);
    // The checks of one type are one function: every row at that type on
    // every pair of the samples.
    let mut checks = Vec::new();
    for kind in kinds() {
        let ty = kind.1;
        let values = row_samples(ty);
        let mut cases = Vec::new();
        for found in functions.iter().filter(|found| found.kind == kind) {
            let arms = match found.result {
                Ty::Variant(id) if matches!(found.op, Binary::Checked(..)) => {
                    full_and_empty(builder.program(), id)
                }
                _ => (0, 1),
            };
            for (a, x) in values.iter().enumerate() {
                for (b, y) in values.iter().enumerate() {
                    let expect = expect(ty, found.op, *x, *y);
                    if expect == Expect::NotRun {
                        continue;
                    }
                    let text = format!("{:?} {} {x}, {y}", found.row, kind_text(kind));
                    let message = builder.string(text.as_bytes());
                    cases.push((found.func, found.result, arms, a, b, expect, message));
                }
            }
        }
        let name = format!("rows_{}", kind_text(kind));
        let func = builder
            .declare_function(&name, Vec::new())
            .expect("a function");
        let mut function = builder.function(func).expect("the function opens");
        let f = &mut function;
        let (mut at, _) = block(f, &[]);
        let held = opaque(f, ty, &values);
        for (callee, result, arms, a, b, expect, message) in cases {
            let found = one(
                f,
                Op::Call {
                    func: callee,
                    args: vec![held[a], held[b]],
                },
            );
            at = match expect {
                Expect::Bits(bits) if result == ty => {
                    must_be(f, &named, at, (ty, found, bits), message)
                }
                Expect::Bits(bits) => {
                    must_answer(f, &named, at, (ty, found, Some(bits)), arms, message)
                }
                Expect::Nothing => must_answer(f, &named, at, (ty, found, None), arms, message),
                Expect::Holds(holds) => {
                    let fail = failure(f, &named, message);
                    let (next, _) = block(f, &[]);
                    f.at(at).expect("the block");
                    let arms = match holds {
                        true => vec![(0, next), (1, fail)],
                        false => vec![(0, fail), (1, next)],
                    };
                    f.end(End::Switch { on: found, arms }).expect("a switch");
                    f.at(next).expect("the block");
                    next
                }
                Expect::NotRun => at,
                Expect::Words(..) => panic!("{message:?} gives two words"),
            };
        }
        f.end(End::Return(Vec::new())).expect("a return");
        function.finish().expect("the function is whole");
        checks.push(func);
    }
    let (_, builder) = rows.table.into_parts();
    let program = with_main(builder, &checks);
    assert_eq!(ran_both_ways(&program, "rows"), "exit 0\n");
}

/// The rows on one integer, each with its instruction.
fn unary_rows() -> Vec<(IntegerRow, UnaryOp)> {
    vec![
        (IntegerRow::Not, UnaryOp::Not),
        (IntegerRow::Popcount, UnaryOp::Popcount),
        (IntegerRow::Clz, UnaryOp::LeadingZeros),
        (IntegerRow::Ctz, UnaryOp::TrailingZeros),
        (IntegerRow::Bswap, UnaryOp::SwapBytes),
        (IntegerRow::Bitreverse, UnaryOp::ReverseBits),
    ]
}

/// The rows on unsigned integers that give two words.
fn wide_rows() -> Vec<(IntegerRow, WideOp)> {
    vec![
        (IntegerRow::MulWide, WideOp::MulWide),
        (IntegerRow::AddCarry, WideOp::AddCarry),
        (IntegerRow::SubBorrow, WideOp::SubBorrow),
    ]
}

/// One function of each row on one integer at every sign and width, and of
/// each row in two words at every unsigned width. A row in two words with
/// a carry takes it as its third parameter.
fn named_row_functions(rows: &mut Rows) -> Vec<RowFunction> {
    let mut planned = Vec::new();
    for kind in kinds() {
        let operand = rows.runtime(rows.integer(kind));
        let result = rows.integer(kind);
        for (row, op) in unary_rows() {
            let args = [rows.sign(kind), rows.width(kind), operand.clone()];
            let plan = rows.plan(&qualified_name(row), &args, &result);
            planned.push((row, kind, Binary::Unary(op), plan, vec![kind.1], 1));
        }
        if kind.0 {
            continue;
        }
        let words = rows.value(&format!("Words({})", kind_text(kind)));
        for (row, op) in wide_rows() {
            let mut args = vec![rows.width(kind), operand.clone(), operand.clone()];
            let mut takes = 2;
            if op.carries() {
                args.push(operand.clone());
                args.push(rows.erased());
                takes = 3;
            }
            let plan = rows.plan(&qualified_name(row), &args, &words);
            planned.push((row, kind, Binary::Wide(op, 0), plan, vec![kind.1; 2], takes));
        }
    }
    let builder = rows.table.builder_mut();
    let mut found = Vec::new();
    for (row, kind, op, plan, leaves, takes) in planned {
        let name = format!("{}_{}", row.known().name(), kind_text(kind));
        let before = if matches!(op, Binary::Wide(..)) { 1 } else { 2 };
        let after = usize::from(takes == 3);
        let func = row_function(
            builder,
            &name,
            &plan,
            &vec![kind.1; takes],
            before,
            after,
            leaves,
        );
        found.push(RowFunction {
            func,
            row,
            kind,
            op,
            result: kind.1,
        });
    }
    found
}

#[test]
fn each_named_row_is_the_one_instruction_its_keys_choose() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let functions = named_row_functions(&mut rows);
    assert_eq!(functions.len(), 6 * 8 + 3 * 4);
    let program = finished(rows, None);
    checked_text(&program);
    for found in &functions {
        let ops = ops_of(&program, found.func);
        let function = program.function(found.func).expect("the function");
        let params: Vec<ValueId> = function.params().iter().map(|param| param.0).collect();
        let ty = found.kind.1;
        let said = format!("{:?} at {}", found.row, kind_text(found.kind));
        let want = match found.op {
            Binary::Unary(op) => Op::IntUnary {
                op,
                ty,
                a: params[0],
            },
            Binary::Wide(op, _) => Op::IntWide {
                op,
                ty,
                a: params[0],
                b: params[1],
                carry: params.get(2).copied(),
            },
            other => panic!("{other:?} is no named row"),
        };
        assert_eq!(ops, vec![want], "{said}");
    }
}

#[test]
fn every_named_row_agrees_with_rust_interpreted_and_built() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let functions = named_row_functions(&mut rows);
    let builder = rows.table.builder_mut();
    let named = Named::new(builder);
    let mut checks = Vec::new();
    for kind in kinds() {
        let ty = kind.1;
        let values = row_samples(ty);
        // A call, the samples it takes by their place, and what Rust says.
        let mut cases: Vec<(FuncId, Vec<usize>, Expect, StringId)> = Vec::new();
        for found in functions.iter().filter(|found| found.kind == kind) {
            let name = format!("{:?} {}", found.row, kind_text(kind));
            match found.op {
                Binary::Unary(_) => {
                    for (a, x) in values.iter().enumerate() {
                        let message = builder.string(format!("{name} {x}").as_bytes());
                        cases.push((found.func, vec![a], expect(ty, found.op, *x, 0), message));
                    }
                }
                Binary::Wide(op, _) => {
                    // The carry is one of the samples: 0 or 1.
                    let carries: &[usize] = if op.carries() { &[0, 1] } else { &[0] };
                    for (a, x) in values.iter().enumerate() {
                        for (b, y) in values.iter().enumerate() {
                            for &c in carries {
                                let op = Binary::Wide(op, values[c]);
                                let text = format!("{name} {x}, {y}, {}", values[c]);
                                let message = builder.string(text.as_bytes());
                                let mut at = vec![a, b];
                                if matches!(op, Binary::Wide(wide, _) if wide.carries()) {
                                    at.push(c);
                                }
                                cases.push((found.func, at, expect(ty, op, *x, *y), message));
                            }
                        }
                    }
                }
                other => panic!("{other:?} is no named row"),
            }
        }
        let func = builder
            .declare_function(&format!("named_{}", kind_text(kind)), Vec::new())
            .expect("a function");
        let mut function = builder.function(func).expect("the function opens");
        let f = &mut function;
        let (mut at, _) = block(f, &[]);
        let held = opaque(f, ty, &values);
        for (callee, places, expect, message) in cases {
            let args = places.iter().map(|place| held[*place]).collect();
            let found = f.op(Op::Call { func: callee, args }).expect("a call");
            at = match expect {
                Expect::Bits(bits) => must_be(f, &named, at, (ty, found[0], bits), message),
                Expect::Words(low, high) => {
                    let next = must_be(f, &named, at, (ty, found[0], low), message);
                    must_be(f, &named, next, (ty, found[1], high), message)
                }
                other => panic!("{message:?} gives {other:?}"),
            };
        }
        f.end(End::Return(Vec::new())).expect("a return");
        function.finish().expect("the function is whole");
        checks.push(func);
    }
    let (_, builder) = rows.table.into_parts();
    let program = with_main(builder, &checks);
    assert_eq!(ran_both_ways(&program, "named_rows"), "exit 0\n");
}

/// The keys of a conversion as a call gives them: the sign and the width of
/// each end, in one of the orders a declaration may have them.
fn conversion_keys<'r>(rows: &Rows<'r>, from: Kind, to: Kind, by_end: bool) -> Vec<ExternArg<'r>> {
    match by_end {
        true => vec![
            rows.sign(from),
            rows.width(from),
            rows.sign(to),
            rows.width(to),
        ],
        false => vec![
            rows.sign(from),
            rows.sign(to),
            rows.width(from),
            rows.width(to),
        ],
    }
}

/// One conversion of the table as a function of one integer.
struct ConversionFunction {
    func: FuncId,
    row: IntegerRow,
    from: Kind,
    to: Kind,
    /// The leaf it gives back.
    result: Ty,
}

/// `convert`, `convert_wrap` and `convert_checked` between every two of
/// the eight types, as one function each.
fn conversion_functions(rows: &mut Rows) -> Vec<ConversionFunction> {
    let mut planned = Vec::new();
    for (number, from) in kinds().into_iter().enumerate() {
        for to in kinds() {
            for row in [
                IntegerRow::Convert,
                IntegerRow::ConvertWrap,
                IntegerRow::ConvertChecked,
            ] {
                let result = match row {
                    IntegerRow::ConvertChecked => rows.value(&format!("Option({})", kind_text(to))),
                    _ => rows.integer(to),
                };
                let leaves = rows.leaves(&result);
                // Both orders of the keys are planned, each at half of the
                // types.
                let mut args = conversion_keys(rows, from, to, number % 2 == 0);
                args.push(rows.runtime(rows.integer(from)));
                args.push(rows.erased());
                let plan = rows.plan(&qualified_name(row), &args, &result);
                planned.push((row, from, to, plan, leaves));
            }
        }
    }
    let builder = rows.table.builder_mut();
    let mut found = Vec::new();
    for (row, from, to, plan, leaves) in planned {
        let short = row.known().name();
        let name = format!("{short}_{}_{}", kind_text(from), kind_text(to));
        let [result] = leaves.as_slice() else {
            panic!("{name} gives {leaves:?}");
        };
        let func = row_function(builder, &name, &plan, &[from.1], 4, 1, leaves.clone());
        found.push(ConversionFunction {
            func,
            row,
            from,
            to,
            result: *result,
        });
    }
    found
}

#[test]
fn each_conversion_is_the_instruction_its_two_types_choose() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let functions = conversion_functions(&mut rows);
    assert_eq!(functions.len(), 3 * 64);
    let program = finished(rows, None);
    checked_text(&program);
    for found in &functions {
        let ops = ops_of(&program, found.func);
        let function = program.function(found.func).expect("the function");
        let a = function.params()[0].0;
        let said = format!(
            "{:?} from {} to {}",
            found.row,
            kind_text(found.from),
            kind_text(found.to)
        );
        let ((from_signed, from), (to_signed, to)) = (found.from, found.to);
        match found.row {
            IntegerRow::ConvertChecked => {
                let first = ops.first().expect("an instruction");
                assert!(
                    matches!(first, Op::ConvertChecked {
                        from: source,
                        from_signed: source_signed,
                        to: target,
                        to_signed: target_signed,
                        a: x,
                        ..
                    } if (*source, *source_signed, *target, *target_signed, *x)
                        == (from, from_signed, to, to_signed, a)),
                    "{said}: {first:?}"
                );
            }
            // The value that fits and the bits that are cut are the same
            // instruction: what differs is what the call owes.
            _ => {
                let signed = from_signed;
                assert_eq!(
                    ops,
                    vec![Op::Convert {
                        from,
                        signed,
                        to,
                        a
                    }],
                    "{said}"
                );
                assert_eq!(found.result, to);
            }
        }
    }
}

#[test]
fn every_conversion_of_the_table_agrees_with_rust_interpreted_and_built() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let functions = conversion_functions(&mut rows);
    let builder = rows.table.builder_mut();
    let named = Named::new(builder);
    let mut checks = Vec::new();
    for from in kinds() {
        let values = row_samples(from.1);
        let mut cases = Vec::new();
        for found in functions.iter().filter(|found| found.from == from) {
            let (to_signed, to) = found.to;
            let arms = match found.result {
                Ty::Variant(id) => full_and_empty(builder.program(), id),
                _ => (0, 1),
            };
            for (sample, bits) in values.iter().enumerate() {
                let number = number_of(from.1, from.0, *bits);
                let fits = bits_at(to, to_signed, number);
                let want = match found.row {
                    // `convert` owes that the value fits.
                    IntegerRow::Convert if fits.is_none() => continue,
                    IntegerRow::Convert | IntegerRow::ConvertChecked => fits,
                    _ => Some((number as u64) & ones(to)),
                };
                let text = format!(
                    "{:?} {} to {} {bits}",
                    found.row,
                    kind_text(from),
                    kind_text(found.to)
                );
                let message = builder.string(text.as_bytes());
                cases.push((found.func, found.result, to, arms, sample, want, message));
            }
        }
        let name = format!("conversions_{}", kind_text(from));
        let func = builder
            .declare_function(&name, Vec::new())
            .expect("a function");
        let mut function = builder.function(func).expect("the function opens");
        let f = &mut function;
        let (mut at, _) = block(f, &[]);
        let held = opaque(f, from.1, &values);
        for (callee, result, to, arms, sample, want, message) in cases {
            let found = one(
                f,
                Op::Call {
                    func: callee,
                    args: vec![held[sample]],
                },
            );
            at = match want {
                Some(bits) if result == to => must_be(f, &named, at, (to, found, bits), message),
                want => must_answer(f, &named, at, (to, found, want), arms, message),
            };
        }
        f.end(End::Return(Vec::new())).expect("a return");
        function.finish().expect("the function is whole");
        checks.push(func);
    }
    let (_, builder) = rows.table.into_parts();
    let program = with_main(builder, &checks);
    assert_eq!(ran_both_ways(&program, "row_conversions"), "exit 0\n");
}

#[test]
fn a_row_whose_keys_are_not_those_of_its_operands_is_refused() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let (signed, unsigned) = ((true, Ty::I16), (false, Ty::I16));
    let result = rows.integer(signed);
    let operand = rows.runtime(rows.integer(signed));
    let refused = |found: Result<Plan, LowerError>| {
        assert!(
            matches!(&found, Err(LowerError::Internal { what, .. }) if what.contains("keys")),
            "{found:?}"
        );
    };
    // The sign of the call is not the sign of the operands.
    let args = [
        rows.sign(unsigned),
        rows.width(signed),
        operand.clone(),
        operand.clone(),
    ];
    refused(rows.try_plan("fixed_integers.fixed_integer_sum", &args, &result));
    // Nor is its width.
    let args = [
        rows.sign(signed),
        rows.width((true, Ty::I32)),
        operand.clone(),
        operand.clone(),
    ];
    refused(rows.try_plan("fixed_integers.fixed_integer_sum", &args, &result));
    // The keys of the operands are taken.
    let args = [
        rows.sign(signed),
        rows.width(signed),
        operand.clone(),
        operand,
    ];
    assert!(
        rows.try_plan("fixed_integers.fixed_integer_sum", &args, &result)
            .is_ok()
    );
}

// ---- every width across C ---------------------------------------------------------------

/// The C functions `c_abi_program` calls. Each one answers with something
/// that is wrong when an argument or a result crossed another way than the
/// C compiler of the target takes it: a narrow integer that was not extended
/// by its sign, a field at another offset, a struct in another register.
const C_FUNCTIONS: &str = r#"#include <stdint.h>

uint64_t c_wide_u8(uint8_t a) { return a; }
int64_t c_wide_i8(int8_t a) { return a; }
uint64_t c_wide_u16(uint16_t a) { return a; }
int64_t c_wide_i16(int16_t a) { return a; }
uint64_t c_wide_u32(uint32_t a) { return a; }
int64_t c_wide_i32(int32_t a) { return a; }
uint8_t c_low_u8(uint64_t a) { return (uint8_t)a; }
int8_t c_low_i8(uint64_t a) { return (int8_t)a; }
uint16_t c_low_u16(uint64_t a) { return (uint16_t)a; }
int16_t c_low_i16(uint64_t a) { return (int16_t)a; }
uint32_t c_low_u32(uint64_t a) { return (uint32_t)a; }
int32_t c_low_i32(uint64_t a) { return (int32_t)a; }
unsigned char c_uc(unsigned char a) { return (unsigned char)(a + 1); }

struct m4 { uint8_t a; uint16_t b; };
struct b3 { uint8_t a[3]; };
struct h1 { uint32_t a; };
struct m12 { uint8_t a; uint32_t b; uint16_t c; };
struct w9 { uint64_t a; uint8_t b; };
struct b9 { uint8_t a; uint64_t b; };
struct hp { uint16_t a; void *b; };
struct big { uint8_t a; uint16_t b; uint32_t c; uint64_t d; uint8_t e; };
struct t20 { uint32_t a[5]; };
struct yb { unsigned char a; int8_t b; int16_t c; };
typedef uint32_t __attribute__((aligned(1))) u32u;
struct p5 { uint8_t a; u32u b; };
// A tag of one byte holds the number of either constructor (lang.md 5).
struct BH { uint8_t tag; union { uint8_t a; uint32_t b; } payload; };
struct BS { uint8_t tag; union { struct { uint8_t a; uint32_t b; } x; uint16_t y; } payload; };

struct m4 c_m4(struct m4 s) {
    struct m4 r = { (uint8_t)(s.a + 1), (uint16_t)(s.b * 2) };
    return r;
}
struct b3 c_b3(struct b3 s) {
    struct b3 r = { { s.a[2], s.a[0], (uint8_t)(s.a[1] + 1) } };
    return r;
}
struct m12 c_m12(struct m12 s) {
    struct m12 r = { (uint8_t)(s.a ^ 0xff), s.b + s.c, (uint16_t)(s.c + s.a) };
    return r;
}
struct w9 c_w9(struct w9 s) {
    struct w9 r = { s.a + s.b, (uint8_t)(s.a >> 56) };
    return r;
}
struct b9 c_b9(struct b9 s) {
    struct b9 r = { (uint8_t)(s.b >> 8), s.b * s.a };
    return r;
}
struct hp c_hp(struct hp s) {
    struct hp r = { (uint16_t)(s.a + *(uint16_t *)s.b), s.b };
    return r;
}
struct big c_big(struct big s) {
    struct big r = { s.e, (uint16_t)(s.b + s.a), s.c * 2, s.d + s.c, (uint8_t)(s.a + 1) };
    return r;
}
struct t20 c_t20(struct t20 s) {
    struct t20 r = { { s.a[4], s.a[3], s.a[2], s.a[1], s.a[0] + 1 } };
    return r;
}
struct yb c_yb(struct yb s) {
    struct yb r = { (unsigned char)(s.a + 2), (int8_t)(-s.b), (int16_t)(s.c - s.a) };
    return r;
}
struct p5 c_p5(struct p5 s) {
    struct p5 r = { (uint8_t)(s.b >> 24), s.b * 3 + s.a };
    return r;
}
struct BH c_bh(struct BH s) {
    struct BH r;
    if (s.tag == 0) {
        r.tag = 1;
        r.payload.b = (uint32_t)s.payload.a * 1000000u;
    } else {
        r.tag = 0;
        r.payload.a = (uint8_t)(s.payload.b >> 24);
    }
    return r;
}
struct BS c_bs(struct BS s) {
    struct BS r;
    if (s.tag == 0) {
        r.tag = 1;
        r.payload.y = (uint16_t)(s.payload.x.b + s.payload.x.a);
    } else {
        r.tag = 0;
        r.payload.x.a = (uint8_t)(s.payload.y >> 8);
        r.payload.x.b = (uint32_t)s.payload.y * 65537u;
    }
    return r;
}
uint64_t c_many(uint8_t a, uint8_t b, uint8_t c, uint8_t d, uint8_t e, uint8_t f, uint8_t g,
                uint8_t h, uint8_t i, int8_t j, uint16_t k, uint32_t l) {
    uint64_t sum = a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g + 8 * h + 9 * i;
    return sum + (uint64_t)(int64_t)j * 10 + (uint64_t)k * 11 + (uint64_t)l * 12;
}
uint64_t c_k6(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
              struct m4 s, struct b3 t, struct h1 u, uint8_t v, int16_t w) {
    uint64_t sum = a + b + c + d + e + f + s.a + s.b + t.a[0] + t.a[1] + t.a[2] + u.a + v;
    return sum + (uint64_t)(int64_t)w;
}
"#;

/// The types and the symbols of `C_FUNCTIONS` in the text form, with the
/// functions a check that fails ends the program through.
const C_DECLARATIONS: &str = r#"variant Dec { yes; no; }
variant BH { a(i8); b(i32); }
variant BS { x(i8, i32); y(i16); }
layout m4 = struct { i8, i16 }
layout b3 = struct { [i8; 3] }
layout h1 = struct { i32 }
layout m12 = struct { i8, i32, i16 }
layout w9 = struct { i64, i8 }
layout b9 = struct { i8, i64 }
layout hp = struct { i16, ptr }
layout big = struct { i8, i16, i32, i64, i8 }
layout t20 = struct { [i32; 5] }
layout yb = struct { byte, i8, i16 }
layout p5 = struct { i8, unaligned i32 }
symbol exit(int)
symbol c_wide_u8(i8) -> i64
symbol c_wide_i8(signed i8) -> signed i64
symbol c_wide_u16(i16) -> i64
symbol c_wide_i16(signed i16) -> signed i64
symbol c_wide_u32(i32) -> i64
symbol c_wide_i32(signed i32) -> signed i64
symbol c_low_u8(i64) -> i8
symbol c_low_i8(i64) -> signed i8
symbol c_low_u16(i64) -> i16
symbol c_low_i16(i64) -> signed i16
symbol c_low_u32(i64) -> i32
symbol c_low_i32(i64) -> signed i32
symbol c_uc(byte) -> byte
symbol c_m4(m4) -> m4
symbol c_b3(b3) -> b3
symbol c_m12(m12) -> m12
symbol c_w9(w9) -> w9
symbol c_b9(b9) -> b9
symbol c_hp(hp) -> hp
symbol c_big(big) -> big
symbol c_t20(t20) -> t20
symbol c_yb(yb) -> yb
symbol c_p5(p5) -> p5
symbol c_bh(BH) -> BH
symbol c_bs(BS) -> BS
symbol c_many(i8, i8, i8, i8, i8, i8, i8, i8, i8, signed i8, i16, i32) -> i64
symbol c_k6(i64, i64, i64, i64, i64, i64, m4, b3, h1, i8, signed i16) -> i64

function fail(v0: i64) -> () {
b0(v0: i64):
    callsymbol exit(v0)
    unreachable
}

function same8(v0: i8, v1: i8, v2: i64) -> () {
b0(v0: i8, v1: i8, v2: i64):
    v3 = compare eq i8 v0, v1 : Dec
    switch v3 { yes => b1, no => b2 }
b1():
    return
b2():
    call fail(v2)
    unreachable
}

function same16(v0: i16, v1: i16, v2: i64) -> () {
b0(v0: i16, v1: i16, v2: i64):
    v3 = compare eq i16 v0, v1 : Dec
    switch v3 { yes => b1, no => b2 }
b1():
    return
b2():
    call fail(v2)
    unreachable
}

function same32(v0: i32, v1: i32, v2: i64) -> () {
b0(v0: i32, v1: i32, v2: i64):
    v3 = compare eq i32 v0, v1 : Dec
    switch v3 { yes => b1, no => b2 }
b1():
    return
b2():
    call fail(v2)
    unreachable
}

function same64(v0: i64, v1: i64, v2: i64) -> () {
b0(v0: i64, v1: i64, v2: i64):
    v3 = compare eq i64 v0, v1 : Dec
    switch v3 { yes => b1, no => b2 }
b1():
    return
b2():
    call fail(v2)
    unreachable
}

function bh_a(v0: BH, v1: i64) -> (i8) {
b0(v0: BH, v1: i64):
    switch v0 { a => b1, b => b2 }
b1(v2: i8):
    return v2
b2(v3: i32):
    call fail(v1)
    unreachable
}

function bh_b(v0: BH, v1: i64) -> (i32) {
b0(v0: BH, v1: i64):
    switch v0 { a => b1, b => b2 }
b1(v2: i8):
    call fail(v1)
    unreachable
b2(v3: i32):
    return v3
}

function bs_x(v0: BS, v1: i64) -> (i8, i32) {
b0(v0: BS, v1: i64):
    switch v0 { x => b1, y => b2 }
b1(v2: i8, v3: i32):
    return v2, v3
b2(v4: i16):
    call fail(v1)
    unreachable
}

function bs_y(v0: BS, v1: i64) -> (i16) {
b0(v0: BS, v1: i64):
    switch v0 { x => b1, y => b2 }
b1(v2: i8, v3: i32):
    call fail(v1)
    unreachable
b2(v4: i16):
    return v4
}
"#;

/// The lines of one function of the text form, with a number of its own for
/// each value and for each check.
struct Script {
    lines: Vec<String>,
    values: u32,
    checks: u64,
}

impl Script {
    fn new() -> Script {
        Script {
            lines: Vec::new(),
            values: 0,
            checks: 0,
        }
    }

    /// A value no line has yet.
    fn fresh(&mut self) -> String {
        self.values += 1;
        format!("v{}", self.values - 1)
    }

    /// One instruction that defines one value.
    fn value(&mut self, op: &str) -> String {
        let name = self.fresh();
        self.lines.push(format!("    {name} = {op}"));
        name
    }

    /// One instruction that defines `count` values.
    fn values(&mut self, count: usize, op: &str) -> Vec<String> {
        let names: Vec<String> = (0..count).map(|_| self.fresh()).collect();
        self.lines.push(format!("    {} = {op}", names.join(", ")));
        names
    }

    /// A constant of an integer type that no optimizer knows: it goes
    /// through a slot, by a volatile store and a volatile load.
    fn opaque(&mut self, ty: &str, bits: u64) -> String {
        let slot = self.value(&format!("slot {ty}"));
        let known = match ty {
            "i64" => self.value(&format!("const {bits}")),
            _ => self.value(&format!("const {ty} {bits}")),
        };
        self.lines
            .push(format!("    store volatile {slot}, {known}"));
        self.value(&format!("load volatile {slot} : {ty}"))
    }

    /// Ends the program with the number of this check when `value` is not
    /// the integer `bits` of the type `ty`.
    fn expect(&mut self, ty: &str, value: &str, bits: u64) {
        self.checks += 1;
        let want = match ty {
            "i64" => self.value(&format!("const {bits}")),
            _ => self.value(&format!("const {ty} {bits}")),
        };
        let code = self.value(&format!("const {}", self.checks));
        let width = ty.trim_start_matches('i');
        self.lines
            .push(format!("    call same{width}({value}, {want}, {code})"));
    }

    /// The number the next check that fails ends the program with.
    fn code(&mut self) -> String {
        self.checks += 1;
        self.value(&format!("const {}", self.checks))
    }

    /// The function `start` of these lines.
    fn text(&self) -> String {
        format!(
            "function start() -> () {{\nb0():\n{}\n    return\n}}\n\nmain = start\n",
            self.lines.join("\n")
        )
    }
}

/// A program that hands every width to C and takes it back, alone, in
/// structs that mix the widths, in variants, and past the registers.
fn c_abi_program() -> Program {
    let mut s = Script::new();
    // A sum of eight bits that wraps leaves 300 in its register unless the
    // caller extends the low eight bits, which is what C counts on; and a
    // sum of two signed ones leaves 200 there, which is -56.
    let (a, b) = (s.opaque("i8", 200), s.opaque("i8", 100));
    let sum = s.value(&format!("int add i8 {a}, {b}"));
    let wide = s.value(&format!("callsymbol c_wide_u8({sum})"));
    s.expect("i64", &wide, 44);
    let (a, b) = (s.opaque("i8", 100), s.opaque("i8", 100));
    let sum = s.value(&format!("int add i8 {a}, {b}"));
    let wide = s.value(&format!("callsymbol c_wide_i8({sum})"));
    s.expect("i64", &wide, (-56i64) as u64);
    let (a, b) = (s.opaque("i16", 60000), s.opaque("i16", 10000));
    let sum = s.value(&format!("int add i16 {a}, {b}"));
    let wide = s.value(&format!("callsymbol c_wide_u16({sum})"));
    s.expect("i64", &wide, 4464);
    let (a, b) = (s.opaque("i16", 30000), s.opaque("i16", 30000));
    let sum = s.value(&format!("int add i16 {a}, {b}"));
    let wide = s.value(&format!("callsymbol c_wide_i16({sum})"));
    s.expect("i64", &wide, (-5536i64) as u64);
    let (a, b) = (s.opaque("i32", 4_000_000_000), s.opaque("i32", 500_000_000));
    let sum = s.value(&format!("int add i32 {a}, {b}"));
    let wide = s.value(&format!("callsymbol c_wide_u32({sum})"));
    s.expect("i64", &wide, 205_032_704);
    let (a, b) = (
        s.opaque("i32", 2_000_000_000),
        s.opaque("i32", 2_000_000_000),
    );
    let sum = s.value(&format!("int add i32 {a}, {b}"));
    let wide = s.value(&format!("callsymbol c_wide_i32({sum})"));
    s.expect("i64", &wide, (-294_967_296i64) as u64);
    // A result of each width is its low bits, whatever sits above them.
    let word = s.opaque("i64", 0xfedc_ba98_f654_b2a1);
    for (symbol, ty, bits) in [
        ("c_low_u8", "i8", 0xa1u64),
        ("c_low_i8", "i8", 0xa1),
        ("c_low_u16", "i16", 0xb2a1),
        ("c_low_i16", "i16", 0xb2a1),
        ("c_low_u32", "i32", 0xf654_b2a1),
        ("c_low_i32", "i32", 0xf654_b2a1),
    ] {
        let low = s.value(&format!("callsymbol {symbol}({word})"));
        s.expect(ty, &low, bits);
        // A value C gave is extended here by the sign of its type.
        let signed = if symbol.contains("_i") { " signed" } else { "" };
        let wide = s.value(&format!("convert{signed} {ty} to i64 {low}"));
        let bytes = u64::from(ty.trim_start_matches('i').parse::<u32>().expect("a width"));
        let want = match signed {
            "" => bits,
            _ => (((bits << (64 - bytes)) as i64) >> (64 - bytes)) as u64,
        };
        s.expect("i64", &wide, want);
    }
    // A byte is an `unsigned char`.
    let number = s.opaque("i8", 255);
    let byte = s.value(&format!("byteof {number}"));
    let next = s.value(&format!("callsymbol c_uc({byte})"));
    let next = s.value(&format!("numberof {next}"));
    s.expect("i8", &next, 0);
    // Structs of up to eight bytes.
    let (a, b) = (s.opaque("i8", 255), s.opaque("i16", 40000));
    let got = s.values(2, &format!("callsymbol c_m4(m4{{{a}, {b}}})"));
    s.expect("i8", &got[0], 0);
    s.expect("i16", &got[1], 14464);
    let bytes: Vec<String> = [1u64, 2, 255].iter().map(|n| s.opaque("i8", *n)).collect();
    let got = s.values(3, &format!("callsymbol c_b3(b3{{{}}})", bytes.join(", ")));
    s.expect("i8", &got[0], 255);
    s.expect("i8", &got[1], 1);
    s.expect("i8", &got[2], 3);
    // Structs of up to sixteen.
    let (a, b, c) = (
        s.opaque("i8", 0x0f),
        s.opaque("i32", 3_000_000_000),
        s.opaque("i16", 65535),
    );
    let got = s.values(3, &format!("callsymbol c_m12(m12{{{a}, {b}, {c}}})"));
    s.expect("i8", &got[0], 0xf0);
    s.expect("i32", &got[1], 3_000_065_535);
    s.expect("i16", &got[2], 14);
    let (a, b) = (s.opaque("i64", 0xab00_0000_0000_0001), s.opaque("i8", 200));
    let got = s.values(2, &format!("callsymbol c_w9(w9{{{a}, {b}}})"));
    s.expect("i64", &got[0], 0xab00_0000_0000_00c9);
    s.expect("i8", &got[1], 0xab);
    let (a, b) = (s.opaque("i8", 3), s.opaque("i64", 0x1122_3344_5566_7788));
    let got = s.values(2, &format!("callsymbol c_b9(b9{{{a}, {b}}})"));
    s.expect("i8", &got[0], 0x77);
    s.expect("i64", &got[1], 0x1122_3344_5566_7788u64.wrapping_mul(3));
    // A narrow integer beside an address, which C reads through.
    let cell = s.value("slot i16");
    let held = s.value("const i16 1234");
    s.lines.push(format!("    store {cell}, {held}"));
    let a = s.opaque("i16", 1000);
    let got = s.values(2, &format!("callsymbol c_hp(hp{{{a}, {cell}}})"));
    s.expect("i16", &got[0], 2234);
    let back = s.value(&format!("load {} : i16", got[1]));
    s.expect("i16", &back, 1234);
    // Structs through memory, with the alignment of their widest leaf.
    let fields = [
        s.opaque("i8", 250),
        s.opaque("i16", 65530),
        s.opaque("i32", 2_500_000_000),
        s.opaque("i64", 0xffff_ffff_0000_0000),
        s.opaque("i8", 9),
    ];
    let got = s.values(
        5,
        &format!("callsymbol c_big(big{{{}}})", fields.join(", ")),
    );
    s.expect("i8", &got[0], 9);
    s.expect("i16", &got[1], 244);
    s.expect("i32", &got[2], 705_032_704);
    s.expect(
        "i64",
        &got[3],
        0xffff_ffff_0000_0000u64.wrapping_add(2_500_000_000),
    );
    s.expect("i8", &got[4], 251);
    let fields: Vec<String> = (1..=5u64)
        .map(|n| s.opaque("i32", n * 1_000_000_000 % (1 << 32)))
        .collect();
    let got = s.values(
        5,
        &format!("callsymbol c_t20(t20{{{}}})", fields.join(", ")),
    );
    for (place, n) in [5u64, 4, 3, 2].into_iter().enumerate() {
        s.expect("i32", &got[place], n * 1_000_000_000 % (1 << 32));
    }
    s.expect("i32", &got[4], 1_000_000_001);
    // A byte, a signed byte and a signed sixteen bits in one struct.
    let number = s.opaque("i8", 254);
    let byte = s.value(&format!("byteof {number}"));
    let (b, c) = (s.opaque("i8", 0x80), s.opaque("i16", 100));
    let got = s.values(3, &format!("callsymbol c_yb(yb{{{byte}, {b}, {c}}})"));
    let first = s.value(&format!("numberof {}", got[0]));
    s.expect("i8", &first, 0);
    s.expect("i8", &got[1], 0x80);
    s.expect("i16", &got[2], (100i64 - 254) as u16 as u64);
    // A struct with a field at alignment 1: five bytes, the four of the
    // second field right after the first.
    let (a, b) = (s.opaque("i8", 7), s.opaque("i32", 0xc000_0001));
    let got = s.values(2, &format!("callsymbol c_p5(p5{{{a}, {b}}})"));
    s.expect("i8", &got[0], 0xc0);
    s.expect("i32", &got[1], 0x4000_000a);
    // A variant whose constructors hold leaves of two widths at one offset.
    let small = s.opaque("i8", 200);
    let made = s.value(&format!("make BH.a({small})"));
    let got = s.value(&format!("callsymbol c_bh({made})"));
    let code = s.code();
    let wide = s.value(&format!("call bh_b({got}, {code})"));
    s.expect("i32", &wide, 200_000_000);
    let got = s.value(&format!("callsymbol c_bh({got})"));
    let code = s.code();
    let low = s.value(&format!("call bh_a({got}, {code})"));
    s.expect("i8", &low, 11);
    let (a, b) = (s.opaque("i8", 7), s.opaque("i32", 70000));
    let made = s.value(&format!("make BS.x({a}, {b})"));
    let got = s.value(&format!("callsymbol c_bs({made})"));
    let code = s.code();
    let short = s.value(&format!("call bs_y({got}, {code})"));
    s.expect("i16", &short, 4471);
    let got = s.value(&format!("callsymbol c_bs({got})"));
    let code = s.code();
    let pair = s.values(2, &format!("call bs_x({got}, {code})"));
    s.expect("i8", &pair[0], 17);
    s.expect("i32", &pair[1], 4471 * 65537);
    // More narrow integers than there are registers on either target.
    let mut args: Vec<String> = (1..=9u64).map(|n| s.opaque("i8", 250 + n % 6)).collect();
    args.push(s.opaque("i8", 0xfe));
    args.push(s.opaque("i16", 65535));
    args.push(s.opaque("i32", 4_294_967_295));
    let got = s.value(&format!("callsymbol c_many({})", args.join(", ")));
    let weights: u64 = (1..=9u64).map(|n| n * (250 + n % 6)).sum();
    let want = weights
        .wrapping_add((-2i64 * 10) as u64)
        .wrapping_add(65535 * 11)
        .wrapping_add(4_294_967_295 * 12);
    s.expect("i64", &got, want);
    // Small structs after six words, which find no register on x86-64.
    let words: Vec<String> = (1..=6u64).map(|n| s.opaque("i64", n << 40)).collect();
    let (a, b) = (s.opaque("i8", 200), s.opaque("i16", 50000));
    let bytes: Vec<String> = [201u64, 202, 203]
        .iter()
        .map(|n| s.opaque("i8", *n))
        .collect();
    let half = s.opaque("i32", 4_000_000_000);
    let (v, w) = (s.opaque("i8", 255), s.opaque("i16", 0x8000));
    let got = s.value(&format!(
        "callsymbol c_k6({}, m4{{{a}, {b}}}, b3{{{}}}, h1{{{half}}}, {v}, {w})",
        words.join(", "),
        bytes.join(", ")
    ));
    let want = (21u64 << 40) + 200 + 50000 + 201 + 202 + 203 + 4_000_000_000 + 255 - 32768;
    s.expect("i64", &got, want);
    read(&format!("{C_DECLARATIONS}\n{}", s.text()))
}

#[test]
fn every_width_crosses_to_c_alone_and_in_a_struct_as_the_c_compiler_takes_it() {
    let program = c_abi_program();
    let dir = build_dir("c_abi", &["source"]);
    let file = dir.join("functions.c");
    if let Err(error) = std::fs::write(&file, C_FUNCTIONS) {
        panic!("cannot write {}: {error}", file.display());
    }
    // A check that fails ends the program with its number.
    assert_eq!(
        built_with(&program, "c_abi", &[Link::Input(file)]),
        "exit 0\n"
    );
}

#[test]
fn the_ir_of_every_width_across_c_is_read_for_both_targets() {
    let program = c_abi_program();
    let clang = match Clang::find() {
        Ok(found) => found,
        Err(error) => panic!("{error}"),
    };
    for found in [Target::Arm64Apple, Target::X8664Linux] {
        let ir = match emit(&program, found, EmitOptions { facts: true }) {
            Ok(ir) => ir,
            Err(error) => panic!("the program has no LLVM IR: {error:?}"),
        };
        // The other target cannot be linked here, but its IR can be
        // compiled.
        let dir = build_dir("c_abi", &["object", found.triple()]);
        let job = BuildJob {
            ir: &ir,
            link: &[],
            out: dir.join("c_abi.o"),
            target: found,
            opt: OptLevel::O2,
            object_only: true,
        };
        if let Err(error) = clang.build(&job) {
            panic!("for {}: {error}", found.triple());
        }
    }
    // What each target writes for a struct of three bytes after six words.
    let line = |found: Target| {
        let ir = emit(&program, found, EmitOptions { facts: true }).expect("the IR");
        ir.lines()
            .find(|line| line.starts_with("declare") && line.contains("@c_k6("))
            .map(str::to_string)
            .expect("the declaration of c_k6")
    };
    let words = "i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef, i64 noundef";
    assert_eq!(
        line(Target::X8664Linux),
        format!(
            "declare i64 @c_k6({words}, i32 noundef, i24 noundef, i32 noundef, \
             i8 noundef zeroext, i16 noundef signext)"
        )
    );
    assert_eq!(
        line(Target::Arm64Apple),
        format!(
            "declare i64 @c_k6({words}, i64 noundef, i64 noundef, i64 noundef, \
             i8 noundef zeroext, i16 noundef signext)"
        )
    );
}

#[test]
fn an_extern_of_a_program_takes_an_integer_as_the_c_type_of_its_sign_and_width() {
    for kind in kinds() {
        let region = Region::new();
        let mut rows = Rows::new(&region);
        let ty = rows.integer(kind);
        let plan = rows.plan("hand.take", &[rows.runtime(ty)], &ty);
        let builder = rows.table.builder_mut();
        let func = row_function(builder, "call", &plan, &[kind.1], 0, 0, vec![kind.1]);
        let program = finished(rows, None);
        checked_text(&program);
        let symbol = program
            .symbols
            .iter()
            .find(|symbol| symbol.name == "take")
            .expect("the symbol is declared");
        // An unsigned integer is a leaf of its width, and a signed one
        // carries its sign, which the C ABI extends a narrow one by.
        let want = match kind.0 {
            true => CType::Signed(kind.1),
            false => CType::Leaf(kind.1),
        };
        assert_eq!(symbol.params, vec![want], "{}", kind_text(kind));
        assert_eq!(symbol.result, Some(want), "{}", kind_text(kind));
        assert!(matches!(
            ops_of(&program, func).as_slice(),
            [Op::CallSymbol { args, .. }] if matches!(args.as_slice(), [CArg::Leaf(_)])
        ));
    }
}

// ---- a record at alignment 1 ------------------------------------------------------------

/// The layout of a struct of the program, by its name.
fn struct_of<'p>(program: &'p Program, name: &str) -> &'p lus_backend::rir::StructDef {
    program
        .layouts
        .iter()
        .find(|def| def.name == name)
        .unwrap_or_else(|| panic!("no struct {name}"))
}

/// The plans of the reads and the writes `packed_program` makes, each at
/// the type its call names.
struct PackedPlans {
    /// `write(T, at, access, value)` and `read(T, at, ..)`, at
    /// `Unaligned(Packet)` and at `Packet`.
    write_loose: Plan,
    read_loose: Plan,
    write_packet: Plan,
    read_packet: Plan,
    /// `write_at` and `read_at` at `Unaligned(u32)`.
    write_at: Plan,
    read_at: Plan,
}

impl PackedPlans {
    fn new<'r>(rows: &mut Rows<'r>) -> PackedPlans {
        let (erased, at, nothing) = (rows.erased(), rows.address(), rows.value("Fact"));
        let word = rows.runtime(rows.integer((false, Ty::I64)));
        let write = |rows: &mut Rows<'r>, name: &str| {
            // write(T, at, access, value)
            let args = [
                rows.of_type(name),
                at.clone(),
                erased.clone(),
                rows.runtime(rows.value(name)),
            ];
            rows.plan("memory.write", &args, &nothing)
        };
        let write_loose = write(rows, "Unaligned(Packet)");
        let write_packet = write(rows, "Packet");
        let read = |rows: &mut Rows<'r>, name: &str| {
            // read(T, at, cells, part, full, access)
            let mut args = vec![rows.of_type(name), at.clone()];
            args.extend(vec![erased.clone(); 4]);
            let result = rows.value(name);
            rows.plan("memory.read", &args, &result)
        };
        let read_loose = read(rows, "Unaligned(Packet)");
        let read_packet = read(rows, "Packet");
        let loose = "Unaligned(u32)";
        // write_at(T, n, at, cells, i, inside, empty, access, value)
        let args = [
            rows.of_type(loose),
            erased.clone(),
            at.clone(),
            erased.clone(),
            word.clone(),
            erased.clone(),
            erased.clone(),
            erased.clone(),
            rows.runtime(rows.value(loose)),
        ];
        let write_at = rows.plan("memory.write_at", &args, &nothing);
        // read_at(T, n, at, cells, part, i, inside, full, access)
        let args = [
            rows.of_type(loose),
            erased.clone(),
            at.clone(),
            erased.clone(),
            erased.clone(),
            word,
            erased.clone(),
            erased.clone(),
            erased,
        ];
        let result = rows.value(loose);
        let read_at = rows.plan("memory.read_at", &args, &result);
        PackedPlans {
            write_loose,
            read_loose,
            write_packet,
            read_packet,
            write_at,
            read_at,
        }
    }
}

/// Writes one planned call where the function has got to, and gives its
/// leaves.
fn planned(
    plan: &Plan,
    f: &mut FunctionBuilder<'_>,
    at: BlockId,
    args: &[Vec<ValueId>],
) -> Vec<ValueId> {
    let (program, body) = f.parts();
    let done = plan
        .emit(program, body, at, args)
        .unwrap_or_else(|error| panic!("the call is written: {error:?}"));
    assert!(!done.ended);
    assert_eq!(done.block, at);
    done.leaves
}

/// A program that writes a `Packet`, a record with a field at alignment 1,
/// at an odd address as an `Unaligned(Packet)`, reads the bytes it wrote one
/// by one, reads the record back, and does the same with a `Packet` in a
/// slot of its own and with a cell of an array of `Unaligned(u32)`:
///
/// ```text
/// bytes: Array(Byte, 32);
/// loose: Pointer(Unaligned(Packet)) = one byte into `bytes`;
/// mut loose = Packet(tag = 171, value = 0x11223344, tail = 0xBEEF);
/// held: Packet = the same;
/// cells: Pointer(Array(Unaligned(u32), 4)) = one byte into `bytes`;
/// mut cells[2] = 0xA1B2C3D4;
/// ```
///
/// It ends with status 0, or prints what it read and ends with 1.
fn packed_program() -> (Program, FuncId) {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let plans = PackedPlans::new(&mut rows);
    let packet = rows.lay("Packet");
    let builder = rows.table.builder_mut();
    let named = Named::new(builder);
    let messages: Vec<StringId> = [
        "the tag, in memory",
        "the first byte of the value",
        "the last byte of the value",
        "the first byte of the tail",
        "the last byte of the tail",
        "the tag, read back",
        "the value, read back",
        "the tail, read back",
        "the tag of the record in its slot",
        "the value of the record in its slot",
        "the tail of the record in its slot",
        "the first byte of the cell of the array",
        "the cell of the array, read back",
    ]
    .iter()
    .map(|text| builder.string(text.as_bytes()))
    .collect();
    let main = builder
        .declare_function("main", Vec::new())
        .expect("main is declared");
    let mut function = builder.function(main).expect("main opens");
    let f = &mut function;
    let (mut at, _) = block(f, &[]);
    let none = Vec::new;
    let bytes = one(f, Op::Slot(Lay::array(Lay::Leaf(Ty::Byte), 32)));
    let byte_at = |f: &mut FunctionBuilder<'_>, index: u64| {
        let index = one(f, Op::ConstI64(index));
        one(
            f,
            Op::ElemAddr {
                base: bytes,
                of: Lay::Leaf(Ty::Byte),
                index,
                in_bounds: true,
            },
        )
    };
    let number_at = |f: &mut FunctionBuilder<'_>, index: u64| {
        let from = byte_at(f, index);
        one(
            f,
            Op::Load {
                from,
                ty: Ty::I8,
                volatile: false,
                unaligned: false,
            },
        )
    };
    let value = vec![
        one(
            f,
            Op::Const {
                ty: Ty::I8,
                bits: 171,
            },
        ),
        one(
            f,
            Op::Const {
                ty: Ty::I32,
                bits: 0x1122_3344,
            },
        ),
        one(
            f,
            Op::Const {
                ty: Ty::I16,
                bits: 0xbeef,
            },
        ),
    ];
    let mut message = messages.into_iter();
    let mut next = || message.next().expect("a message for each check");
    // The record at an odd address: every leaf of it is at alignment 1.
    let loose = byte_at(f, 1);
    let args = [none(), vec![loose], none(), value.clone()];
    planned(&plans.write_loose, f, at, &args);
    for (index, bits) in [(1, 171), (2, 0x44), (5, 0x11), (7, 0xef), (8, 0xbe)] {
        let found = number_at(f, index);
        at = must_be(f, &named, at, (Ty::I8, found, bits), next());
    }
    let args = [none(), vec![loose], none(), none(), none(), none()];
    let back = planned(&plans.read_loose, f, at, &args);
    for (leaf, (ty, bits)) in [(Ty::I8, 171), (Ty::I32, 0x1122_3344), (Ty::I16, 0xbeef)]
        .into_iter()
        .enumerate()
    {
        at = must_be(f, &named, at, (ty, back[leaf], bits), next());
    }
    // The record in a slot of its own: its one field at alignment 1 is.
    let held = one(f, Op::Slot(packet));
    let args = [none(), vec![held], none(), value];
    planned(&plans.write_packet, f, at, &args);
    let args = [none(), vec![held], none(), none(), none(), none()];
    let back = planned(&plans.read_packet, f, at, &args);
    for (leaf, (ty, bits)) in [(Ty::I8, 171), (Ty::I32, 0x1122_3344), (Ty::I16, 0xbeef)]
        .into_iter()
        .enumerate()
    {
        at = must_be(f, &named, at, (ty, back[leaf], bits), next());
    }
    // Cell 2 of an array of `Unaligned(u32)` that starts at an odd address.
    let index = one(f, Op::ConstI64(2));
    let cell = one(
        f,
        Op::Const {
            ty: Ty::I32,
            bits: 0xa1b2_c3d4,
        },
    );
    let args = [
        none(),
        none(),
        vec![loose],
        none(),
        vec![index],
        none(),
        none(),
        none(),
        vec![cell],
    ];
    planned(&plans.write_at, f, at, &args);
    let found = number_at(f, 9);
    at = must_be(f, &named, at, (Ty::I8, found, 0xd4), next());
    let args = [
        none(),
        none(),
        vec![loose],
        none(),
        none(),
        vec![index],
        none(),
        none(),
        none(),
    ];
    let back = planned(&plans.read_at, f, at, &args);
    must_be(f, &named, at, (Ty::I32, back[0], 0xa1b2_c3d4), next());
    f.end(End::Return(Vec::new())).expect("a return");
    function.finish().expect("main is whole");
    (finished(rows, Some(main)), main)
}

#[test]
fn a_record_with_a_field_at_alignment_one_has_no_padding_before_it() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let packet = rows.value("Packet");
    assert_eq!(rows.leaves(&packet), vec![Ty::I8, Ty::I32, Ty::I16]);
    let loose = rows.value("Unaligned(Packet)");
    assert_eq!(rows.leaves(&loose), vec![Ty::I8, Ty::I32, Ty::I16]);
    let lay = rows.lay("Packet");
    let whole = rows.lay("Unaligned(Packet)");
    assert_eq!(whole, Lay::unaligned(lay.clone()));
    assert_eq!(
        rows.lay("Unaligned(u32)"),
        Lay::unaligned(Lay::Leaf(Ty::I32))
    );
    let program = finished(rows, None);
    assert_eq!(
        struct_of(&program, "Packet").fields,
        vec![
            Lay::Leaf(Ty::I8),
            Lay::unaligned(Lay::Leaf(Ty::I32)),
            Lay::Leaf(Ty::I16)
        ]
    );
    // The value sits right after the tag, and the tail where its own
    // alignment puts it: 1, 4, a byte of padding, 2.
    for found in [Target::Arm64Apple, Target::X8664Linux] {
        let layouts = lus_backend::layout::Layouts::new(&program, found).expect("a layout");
        let Lay::Struct(id) = lay else {
            panic!("{lay:?}");
        };
        let packet = layouts.of_struct(id).expect("the struct");
        assert_eq!(packet.offsets, vec![0, 1, 6]);
        assert_eq!((packet.size, packet.align), (8, 2));
        let whole = layouts.of_lay(&whole).expect("a size");
        assert_eq!((whole.size, whole.align), (8, 1));
    }
}

#[test]
fn a_load_and_a_store_of_a_leaf_at_alignment_one_say_so() {
    let (program, main) = packed_program();
    checked_text(&program);
    let ops = ops_of(&program, main);
    // The stores, in order: the three leaves of the record at an odd
    // address, the three of the record in its slot, and the cell.
    let stores: Vec<bool> = ops
        .iter()
        .filter_map(|op| match op {
            Op::Store { unaligned, .. } => Some(*unaligned),
            _ => None,
        })
        .collect();
    assert_eq!(stores, vec![true, true, true, false, true, false, true]);
    // The loads of a leaf wider than a byte, in the same order.
    let loads: Vec<(Ty, bool)> = ops
        .iter()
        .filter_map(|op| match op {
            Op::Load { ty, unaligned, .. } if *ty != Ty::I8 => Some((*ty, *unaligned)),
            _ => None,
        })
        .collect();
    assert_eq!(
        loads,
        vec![
            (Ty::I32, true),
            (Ty::I16, true),
            (Ty::I32, true),
            (Ty::I16, false),
            (Ty::I32, true)
        ]
    );
    // A cell of the array is four bytes, wherever the array starts.
    assert!(ops.iter().any(|op| matches!(op, Op::ElemAddr { of, .. }
        if *of == Lay::unaligned(Lay::Leaf(Ty::I32)))));
    let module = match emit(&program, target(), EmitOptions { facts: true }) {
        Ok(module) => module,
        Err(error) => panic!("the program has no LLVM IR: {error:?}"),
    };
    let count = |text: &str| module.lines().filter(|line| line.contains(text)).count();
    assert_eq!(count("store i32") + count("load i32"), 6, "{module}");
    // Past its byte, two stores and two loads of the record at an odd
    // address, one of each for the record in its slot, and one of each for
    // the cell.
    let loose = module
        .lines()
        .filter(|line| line.contains("store ") || line.contains("= load "))
        // A byte is at alignment 1 wherever it is.
        .filter(|line| !line.contains(" i8"))
        .filter(|line| line.ends_with(", align 1"))
        .count();
    assert_eq!(loose, 2 + 2 + 1 + 1 + 1 + 1, "{module}");
    // The tail of the record in its slot is where its alignment divides.
    assert!(
        module
            .lines()
            .any(|line| line.contains("store i16") && line.ends_with(", align 2")),
        "{module}"
    );
}

#[test]
fn a_record_at_alignment_one_is_written_and_read_at_any_address() {
    let (program, _) = packed_program();
    assert_eq!(ran_both_ways(&program, "packed"), "exit 0\n");
}

/// A word stored one byte into a slot and loaded again, with the marks
/// `STORE` and `LOAD` stand for.
const ODD_ADDRESS: &str = "function start() -> () {
b0():
    v0 = slot [i64; 2]
    v1 = const 1
    v2 = elemaddr v0, byte, v1
    v3 = const i32 7
    storeSTORE v2, v3
    v4 = loadLOAD v2 : i32
    return
}

main = start
";

#[test]
fn the_interpreter_checks_the_address_of_a_load_that_is_not_marked_unaligned() {
    let run = |store: &str, load: &str, strict: Strict| {
        let text = ODD_ADDRESS.replace("STORE", store).replace("LOAD", load);
        run_with(&read(&text), target(), Steps::DEFAULT, strict).map(|outcome| outcome.exit)
    };
    assert_eq!(run(" unaligned", " unaligned", Strict::Yes), Ok(0));
    // Trusted, an address is wherever it is.
    assert_eq!(run("", "", Strict::No), Ok(0));
    for (store, load) in [("", " unaligned"), (" unaligned", "")] {
        let found = run(store, load, Strict::Yes);
        assert!(
            matches!(&found, Err(InterpError::FactWasWrong { fact, .. })
                if fact.contains("does not divide")),
            "{found:?}"
        );
    }
}
