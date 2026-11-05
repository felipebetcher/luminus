//! The instructions on floats, at both widths (`lang.md` 2.11 and 5).
//!
//! Each program here is written in the text form of the runtime IR. It makes
//! a list of floats no optimizer knows, by their bits through a volatile
//! store and a volatile load, and runs one kind of instruction on every one
//! of them, or on every pair, and compares the bits it gives with what the
//! floats and the integers of Rust give, which is the oracle. A check that
//! disagrees ends the program with its number.
//!
//! Every program is read, verified, printed and read back as the same
//! program, run by the interpreter, and built by `clang` at `-O0` and at
//! `-O2`, with the facts of the proofs and without them. All of them have
//! to end with status 0. What `clang` builds is LLVM's own reading of each
//! instruction, so it is held to the oracle apart from the interpreter.
//!
//! The samples are the corners of IEEE-754: both zeros, numbers that are
//! subnormal, the largest finite ones, both infinities, NaN of both signs,
//! quiet and signaling, with payloads, and numbers next to the ends of the
//! range of each integer type and on a tie of a rounding.

use std::path::PathBuf;
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, OptLevel, run as run_built};
use lus_backend::layout::Target;
use lus_backend::llvm::{EmitOptions, emit};
use lus_backend::rir::interp::{Steps, Strict, run_with};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::{RirErrorKind, verify};
use lus_backend::rir::{FloatArith, FloatCompare, FloatTest, Op, Program, SignOp, Ty};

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

/// The program of a text, read, verified, and read back from its own
/// printing as the same program.
fn read(text: &str) -> Program {
    let program = match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("{}\ndoes not read:\n{text}", lines.join("\n"));
        }
    };
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(|error| error.describe(&program)).collect();
        panic!("the program does not verify:\n{}", lines.join("\n"));
    }
    let printed = print_program(&program);
    match parse_program(&printed) {
        Ok(again) => assert!(
            again == program,
            "the text form reads back as another program"
        ),
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("the printed program does not read:\n{}", lines.join("\n"));
        }
    }
    program
}

/// The directory a test builds in, emptied.
fn build_dir(name: &str, rest: &[&str]) -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("floats")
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

/// What the program `clang` builds prints and ends with, at `-O0` and at
/// `-O2`, with the facts of the proofs and without them: one answer.
fn built(program: &Program, name: &str) -> String {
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
                link: &[],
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

/// Runs the program both ways and asks that each ends with status 0. A
/// check that failed is named by the descriptions whose number the status
/// is, modulo 256.
fn passes(checks: Checks, name: &str) {
    let text = checks.text();
    let program = read(&text);
    let outcome = run_with(&program, target(), Steps::DEFAULT, Strict::Yes)
        .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
    let interpreted = transcript(&outcome.output, Some(outcome.exit));
    let named = |found: &str| {
        let status: usize = found
            .trim()
            .trim_start_matches("exit ")
            .parse()
            .unwrap_or(0);
        let which: Vec<&String> = checks
            .names
            .iter()
            .enumerate()
            .filter(|(at, _)| (at + 1) % 256 == status)
            .map(|(_, name)| name)
            .collect();
        format!("{found} — one of {which:?}")
    };
    assert_eq!(
        interpreted,
        "exit 0\n",
        "interpreted: {}",
        named(&interpreted)
    );
    let native = built(&program, name);
    assert_eq!(native, "exit 0\n", "built: {}", named(&native));
}

// ---- writing a program ----------------------------------------------------------------

/// The lines of the `main` of a program, and the name of each check, in
/// order: check `n` ends the program with status `n` when it fails.
struct Checks {
    lines: Vec<String>,
    next: usize,
    names: Vec<String>,
    /// Functions written beside `main`.
    functions: Vec<String>,
}

impl Checks {
    fn new() -> Checks {
        Checks {
            lines: Vec::new(),
            next: 0,
            names: Vec::new(),
            functions: Vec::new(),
        }
    }

    fn fresh(&mut self) -> String {
        let name = format!("v{}", self.next);
        self.next += 1;
        name
    }

    /// One instruction that defines one value.
    fn value(&mut self, op: &str) -> String {
        let name = self.fresh();
        self.lines.push(format!("    {name} = {op}"));
        name
    }

    /// A float of these bits that no optimizer knows: its bits go through
    /// a slot by a volatile store and a volatile load.
    fn opaque_float(&mut self, ty: &str, bits: u64) -> String {
        let int = int_of(ty);
        let word = self.opaque(int, bits);
        self.value(&format!("bitcast {int} to {ty} {word}"))
    }

    /// The same of an integer.
    fn opaque(&mut self, ty: &str, bits: u64) -> String {
        let slot = self.value(&format!("slot {ty}"));
        let known = self.constant(ty, bits);
        self.lines
            .push(format!("    store volatile {slot}, {known}"));
        self.value(&format!("load volatile {slot} : {ty}"))
    }

    fn constant(&mut self, ty: &str, bits: u64) -> String {
        match ty {
            "i64" => self.value(&format!("const {bits}")),
            _ => self.value(&format!("const {ty} {bits}")),
        }
    }

    /// Ends the program with the number of this check when `value`, an
    /// integer of the type `ty`, is not `bits`.
    fn expect(&mut self, name: String, ty: &str, value: &str, bits: u64) {
        self.names.push(name);
        let number = self.names.len() as u64;
        let want = self.constant(ty, bits);
        let code = self.value(&format!("const {}", number % 256));
        let width = ty.trim_start_matches('i');
        self.lines
            .push(format!("    call same{width}({value}, {want}, {code})"));
    }

    /// The same of a float, by its bits.
    fn expect_float(&mut self, name: String, ty: &str, value: &str, bits: u64) {
        let int = int_of(ty);
        let word = self.value(&format!("bitcast {ty} to {int} {value}"));
        self.expect(name, int, &word, bits);
    }

    /// The whole program.
    fn text(&self) -> String {
        let mut out = String::from("variant Decision { yes; no; }\nsymbol exit(int)\n\n");
        out.push_str(
            "function fail(v0: i64) -> () {\nb0(v0: i64):\n    callsymbol exit(v0)\n    unreachable\n}\n\n",
        );
        for width in [8, 16, 32, 64] {
            out.push_str(&format!(
                "function same{width}(v0: i{width}, v1: i{width}, v2: i64) -> () {{\n\
                 b0(v0: i{width}, v1: i{width}, v2: i64):\n\
                 \x20   v3 = compare eq i{width} v0, v1 : Decision\n\
                 \x20   switch v3 {{ yes => b1, no => b2 }}\n\
                 b1():\n    return\n\
                 b2():\n    call fail(v2)\n    unreachable\n}}\n\n"
            ));
        }
        for function in &self.functions {
            out.push_str(function);
            out.push('\n');
        }
        out.push_str("function main() -> () {\nb0():\n");
        for line in &self.lines {
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("    return\n}\n\nmain = main\n");
        out
    }
}

/// The integer type of the bits of a float type.
fn int_of(ty: &str) -> &'static str {
    match ty {
        "f32" => "i32",
        _ => "i64",
    }
}

/// A function that gives 1 where a test or a comparison of floats of the
/// type holds and 0 where it does not: the `Decision` it gives as a number.
fn decision_function(name: &str, ty: &str, op: &str, binary: bool) -> String {
    let (params, operands) = match binary {
        true => (format!("v0: {ty}, v1: {ty}"), "v0, v1"),
        false => (format!("v0: {ty}"), "v0"),
    };
    format!(
        "function {name}({params}) -> (i64) {{\nb0({params}):\n\
         \x20   v2 = {op} {ty} {operands} : Decision\n\
         \x20   switch v2 {{ yes => b1, no => b2 }}\n\
         b1():\n    v3 = const 1\n    return v3\n\
         b2():\n    v4 = const 0\n    return v4\n}}\n"
    )
}

// ---- the samples and the oracle -------------------------------------------------------

/// The bits of the `f64` samples.
fn doubles() -> Vec<u64> {
    let mut found: Vec<u64> = [
        0.0f64,
        -0.0,
        1.0,
        -1.5,
        2.5,
        -2.5,
        3.5,
        0.49999999999999994,
        255.9,
        -130.75,
        65535.5,
        4_294_967_295.75,
        -2_147_483_648.9,
        9_007_199_254_740_993.0,
        9.3e18,
        -9.3e18,
        1.8e19,
        1e300,
        -1e300,
        f64::MAX,
        f64::MIN_POSITIVE,
        f64::INFINITY,
        f64::NEG_INFINITY,
    ]
    .into_iter()
    .map(f64::to_bits)
    .collect();
    // The smallest and the largest subnormal number, a negative one, and
    // four NaN: quiet with a payload, negative, signaling, and the one with
    // every bit set.
    found.extend([
        1,
        (1u64 << 52) - 1,
        (1u64 << 63) | 12345,
        0x7ff8_0000_0000_0001,
        0xfff8_0000_0000_0000,
        0x7ff0_0000_0000_0001,
        u64::MAX,
    ]);
    found
}

/// The bits of the `f32` samples.
fn singles() -> Vec<u64> {
    let mut found: Vec<u64> = [
        0.0f32,
        -0.0,
        1.0,
        -1.5,
        2.5,
        -2.5,
        255.9,
        -130.75,
        16_777_217.0,
        2_147_483_520.0,
        -2_147_483_648.0,
        4_294_967_040.0,
        1e19,
        -9.2e18,
        f32::MAX,
        f32::MIN_POSITIVE,
        f32::INFINITY,
        f32::NEG_INFINITY,
    ]
    .into_iter()
    .map(|value| u64::from(value.to_bits()))
    .collect();
    found.extend([
        1,
        (1u64 << 23) - 1,
        0x8000_0001,
        0x7fc0_0001,
        0xffc0_0000,
        0x7f80_0001,
    ]);
    found
}

/// The samples of a float type.
fn samples(ty: &str) -> Vec<u64> {
    match ty {
        "f32" => singles(),
        _ => doubles(),
    }
}

/// The value of a float of these bits, exactly.
fn value(ty: &str, bits: u64) -> f64 {
    match ty {
        "f32" => f64::from(f32::from_bits(bits as u32)),
        _ => f64::from_bits(bits),
    }
}

/// The weight of the sign bit of a float type.
fn sign(ty: &str) -> u64 {
    match ty {
        "f32" => 1 << 31,
        _ => 1 << 63,
    }
}

/// What a change of the sign gives: that bit alone changes, of a NaN too.
fn sign_oracle(op: SignOp, ty: &str, a: u64, b: u64) -> u64 {
    match op {
        SignOp::Negate => a ^ sign(ty),
        SignOp::Abs => a & !sign(ty),
        SignOp::CopySign => (a & !sign(ty)) | (b & sign(ty)),
    }
}

/// Whether a test holds, read off the fields of the bits.
fn test_oracle(test: FloatTest, ty: &str, bits: u64) -> bool {
    let (fraction, exponent_bits) = match ty {
        "f32" => (23, 8),
        _ => (52, 11),
    };
    let exponent = (bits & !sign(ty)) >> fraction;
    let field = bits & ((1u64 << fraction) - 1);
    let top = (1u64 << exponent_bits) - 1;
    match test {
        FloatTest::Negative => bits & sign(ty) != 0,
        FloatTest::Nan => exponent == top && field != 0,
        FloatTest::Infinite => exponent == top && field == 0,
        FloatTest::Zero => exponent == 0 && field == 0,
        FloatTest::Subnormal => exponent == 0 && field != 0,
    }
}

/// Whether a comparison holds: false where either is a NaN.
fn compare_oracle(op: FloatCompare, ty: &str, a: u64, b: u64) -> bool {
    let (x, y) = (value(ty, a), value(ty, b));
    match op {
        FloatCompare::Less => x < y,
        FloatCompare::LessEqual => x <= y,
        FloatCompare::Equal => x == y,
        FloatCompare::NotEqual => x != y,
    }
}

/// An integer type: its text, its width and its sign.
const INTEGERS: [(&str, u32, bool); 8] = [
    ("i8", 8, false),
    ("i8", 8, true),
    ("i16", 16, false),
    ("i16", 16, true),
    ("i32", 32, false),
    ("i32", 32, true),
    ("i64", 64, false),
    ("i64", 64, true),
];

/// A float as an integer: rounded towards zero, saturated at the ends of
/// the range, zero for a NaN. The bits of the result.
fn to_int_oracle(ty: &str, bits: u64, width: u32, signed: bool) -> u64 {
    let x = value(ty, bits);
    let (low, high) = match signed {
        true => (-(1i128 << (width - 1)), (1i128 << (width - 1)) - 1),
        false => (0, (1i128 << width) - 1),
    };
    let number = if x.is_nan() {
        0
    } else if x.is_infinite() {
        if x > 0.0 { high } else { low }
    } else {
        // A finite float is below pow2(1024), past every end, or whole
        // once truncated and within `i128`.
        let t = x.trunc();
        if t >= 2f64.powi(127) {
            high
        } else if t < -(2f64.powi(127)) {
            low
        } else {
            (t as i128).clamp(low, high)
        }
    };
    (number.rem_euclid(1i128 << width)) as u64
}

/// The integer samples of a width: its ends, the numbers around them, and
/// numbers on a tie of the rounding to an `f32` and to an `f64`.
fn integer_samples(width: u32) -> Vec<u64> {
    let mask = if width == 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    };
    let mut found = vec![0, 1, 2, 3, mask, mask - 1, mask >> 1, (mask >> 1) + 1];
    if width >= 32 {
        found.extend([(1 << 24) + 1, (1 << 24) + 3, 16_777_219, 0x7fff_ffc0]);
    }
    if width == 64 {
        found.extend([
            (1 << 53) + 1,
            (1 << 53) + 3,
            0xffff_ff7f_ffff_ffff,
            0x8000_0000_0000_0401,
        ]);
    }
    found.into_iter().map(|bits| bits & mask).collect()
}

/// A float at the other precision, by the floats of Rust: an `f32` widened
/// with no rounding, an `f64` rounded to the nearest, a tie to the even
/// one. The bits, or `None` for a NaN, whose sign and payload are the
/// target's.
fn precision_oracle(ty: &str, bits: u64) -> Option<u64> {
    let x = value(ty, bits);
    if x.is_nan() {
        return None;
    }
    Some(match ty {
        "f32" => x.to_bits(),
        _ => u64::from((x as f32).to_bits()),
    })
}

/// An integer as the nearest float, a tie to the even one. The bits.
fn to_float_oracle(width: u32, signed: bool, bits: u64, ty: &str) -> u64 {
    let number = match signed {
        true => i128::from(((bits << (64 - width)) as i64) >> (64 - width)),
        false => i128::from(bits),
    };
    match ty {
        "f32" => u64::from((number as f32).to_bits()),
        _ => (number as f64).to_bits(),
    }
}

// ---- the programs ---------------------------------------------------------------------

#[test]
fn the_oracle_reads_the_classes_off_the_fields() {
    for ty in ["f32", "f64"] {
        for bits in samples(ty) {
            let x = value(ty, bits);
            assert_eq!(
                test_oracle(FloatTest::Nan, ty, bits),
                x.is_nan(),
                "{bits:#x}"
            );
            assert_eq!(test_oracle(FloatTest::Infinite, ty, bits), x.is_infinite());
            assert_eq!(test_oracle(FloatTest::Zero, ty, bits), x == 0.0);
        }
    }
    assert!(test_oracle(FloatTest::Subnormal, "f32", 1));
    assert!(!test_oracle(FloatTest::Subnormal, "f64", 1 << 52));
}

/// `bitcast` both ways, and each change of the sign on every sample, and
/// `copy_sign` on every pair.
fn sign_program(ty: &str) -> Checks {
    let mut checks = Checks::new();
    let all = samples(ty);
    let values: Vec<String> = all
        .iter()
        .map(|bits| checks.opaque_float(ty, *bits))
        .collect();
    for (a, x) in all.iter().zip(&values) {
        checks.expect_float(format!("bitcast {a:#x}"), ty, x, *a);
        for op in [SignOp::Negate, SignOp::Abs] {
            let found = checks.value(&format!("sign {} {ty} {x}", op.text()));
            let want = sign_oracle(op, ty, *a, 0);
            checks.expect_float(format!("{} {a:#x}", op.text()), ty, &found, want);
        }
        for (b, y) in all.iter().zip(&values) {
            let found = checks.value(&format!("sign copysign {ty} {x}, {y}"));
            let want = sign_oracle(SignOp::CopySign, ty, *a, *b);
            checks.expect_float(format!("copysign {a:#x} {b:#x}"), ty, &found, want);
        }
    }
    checks
}

#[test]
fn a_change_of_the_sign_changes_that_bit_alone_of_an_f64() {
    passes(sign_program("f64"), "sign_f64");
}

#[test]
fn a_change_of_the_sign_changes_that_bit_alone_of_an_f32() {
    passes(sign_program("f32"), "sign_f32");
}

/// Every test on every sample, and every comparison on every pair.
fn decision_program(ty: &str) -> Checks {
    let mut checks = Checks::new();
    for test in FloatTest::ALL {
        let name = format!("test_{}", test.text());
        let op = format!("ftest {}", test.text());
        checks
            .functions
            .push(decision_function(&name, ty, &op, false));
    }
    for op in FloatCompare::ALL {
        let name = format!("compare_{}", op.text());
        let written = format!("fcompare {}", op.text());
        checks
            .functions
            .push(decision_function(&name, ty, &written, true));
    }
    let all = samples(ty);
    let values: Vec<String> = all
        .iter()
        .map(|bits| checks.opaque_float(ty, *bits))
        .collect();
    for (a, x) in all.iter().zip(&values) {
        for test in FloatTest::ALL {
            let found = checks.value(&format!("call test_{}({x})", test.text()));
            let want = u64::from(test_oracle(test, ty, *a));
            checks.expect(format!("{} {a:#x}", test.text()), "i64", &found, want);
        }
        for (b, y) in all.iter().zip(&values) {
            for op in FloatCompare::ALL {
                let found = checks.value(&format!("call compare_{}({x}, {y})", op.text()));
                let want = u64::from(compare_oracle(op, ty, *a, *b));
                checks.expect(format!("{} {a:#x} {b:#x}", op.text()), "i64", &found, want);
            }
        }
    }
    checks
}

#[test]
fn a_test_and_a_comparison_of_an_f64_agree_with_rust() {
    passes(decision_program("f64"), "decide_f64");
}

#[test]
fn a_test_and_a_comparison_of_an_f32_agree_with_rust() {
    passes(decision_program("f32"), "decide_f32");
}

/// Every sample to every integer type, saturated, every integer sample of
/// every type to the float type, rounded, and every sample to the other
/// float type: widened exactly, or rounded to the nearest.
fn conversion_program(ty: &str) -> Checks {
    let mut checks = Checks::new();
    let other = match ty {
        "f32" => "f64",
        _ => "f32",
    };
    checks
        .functions
        .push(decision_function("is_nan", other, "ftest nan", false));
    let all = samples(ty);
    let values: Vec<String> = all
        .iter()
        .map(|bits| checks.opaque_float(ty, *bits))
        .collect();
    for (a, x) in all.iter().zip(&values) {
        let found = checks.value(&format!("fpconvert {ty} to {other} {x}"));
        let what = format!("fpconvert {ty} {a:#x} to {other}");
        match precision_oracle(ty, *a) {
            Some(bits) => checks.expect_float(what, other, &found, bits),
            None => {
                let nan = checks.value(&format!("call is_nan({found})"));
                checks.expect(what, "i64", &nan, 1);
            }
        }
    }
    for (a, x) in all.iter().zip(&values) {
        for (int, width, signed) in INTEGERS {
            let marked = if signed { " signed" } else { "" };
            let found = checks.value(&format!("fptoint{marked} {ty} to {int} {x}"));
            let want = to_int_oracle(ty, *a, width, signed);
            let name = format!("fptoint{marked} {a:#x} to {int}");
            checks.expect(name, int, &found, want);
        }
    }
    for (int, width, signed) in INTEGERS {
        let marked = if signed { " signed" } else { "" };
        for bits in integer_samples(width) {
            let n = checks.opaque(int, bits);
            let found = checks.value(&format!("inttofp{marked} {int} to {ty} {n}"));
            let want = to_float_oracle(width, signed, bits, ty);
            let name = format!("inttofp{marked} {int} {bits:#x}");
            checks.expect_float(name, ty, &found, want);
        }
    }
    checks
}

#[test]
fn a_conversion_of_an_f64_saturates_and_rounds_to_even() {
    passes(conversion_program("f64"), "convert_f64");
}

#[test]
fn a_conversion_of_an_f32_saturates_and_rounds_to_even() {
    passes(conversion_program("f32"), "convert_f32");
}

/// What an operation of arithmetic gives, by the floats of Rust: the bits,
/// or `None` for a NaN, whose sign and payload are the target's.
fn arith_oracle(op: FloatArith, ty: &str, operands: &[u64]) -> Option<u64> {
    let at = |i: usize| operands.get(i).copied().unwrap_or(0);
    match ty {
        "f32" => {
            let x = |i: usize| f32::from_bits(at(i) as u32);
            let found = match op {
                FloatArith::Add => x(0) + x(1),
                FloatArith::Sub => x(0) - x(1),
                FloatArith::Mul => x(0) * x(1),
                FloatArith::Div => x(0) / x(1),
                FloatArith::Sqrt => x(0).sqrt(),
                FloatArith::Fma => x(0).mul_add(x(1), x(2)),
            };
            (!found.is_nan()).then(|| u64::from(found.to_bits()))
        }
        _ => {
            let x = |i: usize| f64::from_bits(at(i));
            let found = match op {
                FloatArith::Add => x(0) + x(1),
                FloatArith::Sub => x(0) - x(1),
                FloatArith::Mul => x(0) * x(1),
                FloatArith::Div => x(0) / x(1),
                FloatArith::Sqrt => x(0).sqrt(),
                FloatArith::Fma => x(0).mul_add(x(1), x(2)),
            };
            (!found.is_nan()).then(|| found.to_bits())
        }
    }
}

/// Every operation of arithmetic on every sample, every pair, and every
/// triple of the first samples for `fma`, each held to Rust: by its bits,
/// and by its class where Rust gives a NaN.
fn arith_program(ty: &str) -> Checks {
    let mut checks = Checks::new();
    checks
        .functions
        .push(decision_function("is_nan", ty, "ftest nan", false));
    let all = samples(ty);
    let values: Vec<String> = all
        .iter()
        .map(|bits| checks.opaque_float(ty, *bits))
        .collect();
    let expect = |checks: &mut Checks, op: FloatArith, operands: &[u64], names: &[&String]| {
        let written: Vec<&str> = names.iter().map(|name| name.as_str()).collect();
        let found = checks.value(&format!("farith {} {ty} {}", op.text(), written.join(", ")));
        let what = format!("{} {operands:#x?}", op.text());
        match arith_oracle(op, ty, operands) {
            Some(bits) => checks.expect_float(what, ty, &found, bits),
            None => {
                let nan = checks.value(&format!("call is_nan({found})"));
                checks.expect(what, "i64", &nan, 1);
            }
        }
    };
    for (a, x) in all.iter().zip(&values) {
        expect(&mut checks, FloatArith::Sqrt, &[*a], &[x]);
        for (b, y) in all.iter().zip(&values) {
            for op in [
                FloatArith::Add,
                FloatArith::Sub,
                FloatArith::Mul,
                FloatArith::Div,
            ] {
                expect(&mut checks, op, &[*a, *b], &[x, y]);
            }
        }
    }
    let few = 12.min(all.len());
    for i in 0..few {
        for j in 0..few {
            for k in 0..few {
                let operands = [all[i], all[j], all[k]];
                expect(
                    &mut checks,
                    FloatArith::Fma,
                    &operands,
                    &[&values[i], &values[j], &values[k]],
                );
            }
        }
    }
    checks
}

#[test]
fn the_arithmetic_of_an_f64_is_that_of_ieee_754() {
    passes(arith_program("f64"), "arith_f64");
}

#[test]
fn the_arithmetic_of_an_f32_is_that_of_ieee_754() {
    passes(arith_program("f32"), "arith_f32");
}

/// The IR of `a * b + c` at both precisions: a separate `fmul` and `fadd`
/// with no flag, so neither LLVM nor the code generator fuses them, and
/// `llvm.fma` only where the program names it.
#[test]
fn a_product_and_a_sum_are_two_instructions_and_never_one_fma() {
    for ty in ["f64", "f32"] {
        let text = format!(
            "function run(v0: {ty}, v1: {ty}, v2: {ty}) -> ({ty}) {{\n\
             b0(v0: {ty}, v1: {ty}, v2: {ty}):\n\
             \x20   v3 = farith fmul {ty} v0, v1\n\
             \x20   v4 = farith fadd {ty} v3, v2\n\
             \x20   return v4\n}}\n\n\
             function fused(v0: {ty}, v1: {ty}, v2: {ty}) -> ({ty}) {{\n\
             b0(v0: {ty}, v1: {ty}, v2: {ty}):\n\
             \x20   v3 = farith fma {ty} v0, v1, v2\n\
             \x20   return v3\n}}\n"
        );
        let program = read(&text);
        let ir = match emit(&program, target(), EmitOptions { facts: true }) {
            Ok(ir) => ir,
            Err(error) => panic!("no LLVM IR: {error:?}"),
        };
        let body = |name: &str| -> Vec<String> {
            let start = ir
                .find(&format!("@f.{name}("))
                .or_else(|| ir.find(&format!("@{name}(")))
                .unwrap_or_else(|| panic!("no function `{name}` in:\n{ir}"));
            let rest = &ir[start..];
            let end = rest.find("\n}").unwrap_or(rest.len());
            rest[..end]
                .lines()
                .map(str::trim)
                .map(String::from)
                .collect()
        };
        let kind = if ty == "f32" { "float" } else { "double" };
        let run = body("run");
        let product = run
            .iter()
            .position(|line| line.contains(&format!("= fmul {kind} %v0, %v1")));
        let sum = run
            .iter()
            .position(|line| line.contains(&format!("= fadd {kind} %v3, %v2")));
        assert!(
            matches!((product, sum), (Some(p), Some(s)) if p < s),
            "a separate fmul then fadd of {ty}:\n{}",
            run.join("\n")
        );
        for flag in [
            "contract", "fast", "reassoc", "afn", "nnan", "ninf", "nsz", "arcp",
        ] {
            assert!(
                !run.iter()
                    .any(|line| line.split_whitespace().any(|word| word == flag)),
                "the flag `{flag}` on an instruction of {ty}:\n{}",
                run.join("\n")
            );
        }
        assert!(
            !run.iter()
                .any(|line| line.contains("llvm.fma") || line.contains("llvm.fmuladd")),
            "a product and a sum fused:\n{}",
            run.join("\n")
        );
        let suffix = if ty == "f32" { "f32" } else { "f64" };
        assert!(
            body("fused")
                .iter()
                .any(|line| line.contains(&format!("call {kind} @llvm.fma.{suffix}(")))
        );
    }
}

// ---- what the verifier refuses --------------------------------------------------------

/// The errors of a program of one function, `run`, of these lines.
fn refused(params: &str, body: &str) -> Vec<RirErrorKind> {
    let text = format!(
        "variant Decision {{ yes; no; }}\n\nfunction run({params}) -> () {{\nb0({params}):\n{body}    return\n}}\n"
    );
    let program = match parse_program(&text) {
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

/// The errors of a program of one function, `run`, whose one instruction
/// is changed to name the type `ty`: the text form names no other.
fn refused_at(params: &str, line: &str, ty: Ty) -> Vec<RirErrorKind> {
    let text = format!(
        "variant Decision {{ yes; no; }}\n\nfunction run({params}) -> () {{\nb0({params}):\n{line}    return\n}}\n"
    );
    let mut program = match parse_program(&text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("{}\ndoes not read:\n{text}", lines.join("\n"));
        }
    };
    let op = &mut program.functions[0].blocks[0].insts[0].op;
    match op {
        Op::FloatSign { ty: named, .. }
        | Op::FloatArith { ty: named, .. }
        | Op::FloatTest { ty: named, .. }
        | Op::FloatCompare { ty: named, .. }
        | Op::FloatToInt { from: named, .. }
        | Op::IntToFloat { to: named, .. } => *named = ty,
        _ => panic!("{line} is no instruction on floats"),
    }
    match verify(&program) {
        Ok(()) => Vec::new(),
        Err(errors) => errors.iter().map(|error| error.kind).collect(),
    }
}

#[test]
fn an_instruction_on_floats_takes_a_float_type() {
    let not_a_float = |kinds: &[RirErrorKind]| {
        kinds
            .iter()
            .filter(|kind| matches!(kind, RirErrorKind::NotAFloat(Ty::I64)))
            .count()
    };
    assert_eq!(
        refused("v0: f64", "    v1 = sign fneg f64 v0\n"),
        Vec::new()
    );
    let lines = [
        ("v0: f64", "    v1 = sign fneg f64 v0\n"),
        ("v0: f64", "    v1 = ftest nan f64 v0 : Decision\n"),
        (
            "v0: f64, v1: f64",
            "    v2 = fcompare olt f64 v0, v1 : Decision\n",
        ),
        ("v0: f64", "    v1 = fptoint signed f64 to i32 v0\n"),
        ("v0: f64, v1: f64", "    v2 = farith fadd f64 v0, v1\n"),
        ("v0: f64", "    v1 = farith sqrt f64 v0\n"),
        ("v0: i64", "    v1 = inttofp i64 to f64 v0\n"),
    ];
    for (params, line) in lines {
        assert_eq!(not_a_float(&refused_at(params, line, Ty::I64)), 1, "{line}");
    }
}

#[test]
fn the_text_form_reads_a_float_type_where_an_instruction_on_floats_names_one() {
    for line in [
        "    v1 = sign fneg i64 v0\n",
        "    v1 = ftest nan i64 v0 : Decision\n",
        "    v1 = inttofp i64 to i32 v0\n",
    ] {
        let text = format!("function run(v0: i64) -> () {{\nb0(v0: i64):\n{line}    return\n}}\n");
        assert!(parse_program(&text).is_err(), "{line}");
    }
}

#[test]
fn a_conversion_goes_between_two_float_types_that_differ() {
    assert_eq!(
        refused("v0: f32", "    v1 = fpconvert f32 to f64 v0\n"),
        Vec::new()
    );
    assert_eq!(
        refused("v0: f64", "    v1 = fpconvert f64 to f64 v0\n"),
        vec![RirErrorKind::ConvertToItself(Ty::F64)]
    );
}

#[test]
fn a_bitcast_is_between_a_float_and_the_integer_of_its_width() {
    assert_eq!(
        refused("v0: f32", "    v1 = bitcast f32 to i32 v0\n"),
        Vec::new()
    );
    assert_eq!(
        refused("v0: i64", "    v1 = bitcast i64 to f64 v0\n"),
        Vec::new()
    );
    let found = refused("v0: f32", "    v1 = bitcast f32 to i64 v0\n");
    assert!(
        found
            .iter()
            .any(|kind| matches!(kind, RirErrorKind::BitcastWidth { .. })),
        "{found:?}"
    );
}

#[test]
fn a_float_in_a_variant_in_memory_keeps_its_bits() {
    let mut checks = Checks::new();
    for ty in ["f32", "f64"] {
        checks.functions.push(format!(
            "variant Held_{ty} {{ some({ty}); none; }}\n\n\
             function unwrap_{ty}(v0: Held_{ty}, v1: {ty}) -> ({ty}) {{\n\
             b0(v0: Held_{ty}, v1: {ty}):\n    switch v0 {{ some => b1, none => b2 }}\n\
             b1(v2: {ty}):\n    return v2\n\
             b2():\n    return v1\n}}\n"
        ));
        let zero = checks.opaque_float(ty, 0);
        for bits in samples(ty) {
            let x = checks.opaque_float(ty, bits);
            let held = checks.value(&format!("make Held_{ty}.some({x})"));
            let cell = checks.value(&format!("slot Held_{ty}"));
            checks.lines.push(format!("    store {cell}, {held}"));
            let back = checks.value(&format!("load {cell} : Held_{ty}"));
            let found = checks.value(&format!("call unwrap_{ty}({back}, {zero})"));
            checks.expect_float(format!("{ty} {bits:#x} in memory"), ty, &found, bits);
        }
    }
    passes(checks, "variant_in_memory");
}
