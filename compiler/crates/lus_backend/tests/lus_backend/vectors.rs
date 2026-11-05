//! The instructions on vectors, at every width of a lane and every count
//! (`lang.md` 5).
//!
//! Each program here is written in the text form of the runtime IR. It makes
//! vectors no optimizer knows, by a volatile store and a volatile load of a
//! slot, runs one kind of instruction on them, and compares each lane it
//! gives with what the integers of Rust give, which is the oracle. A check
//! that disagrees ends the program with its number.
//!
//! Every program is read, verified, printed and read back as the same
//! program, run by the interpreter, and built by `clang` at `-O0` and at
//! `-O2`, with the facts of the proofs and without them. All of them have to
//! end with status 0. What `clang` builds is LLVM's own reading of each
//! instruction, so it is held to the oracle apart from the interpreter.
//!
//! The lanes are the corners of each width: zero, one, all ones, the top bit
//! alone, the top bit clear and every other set, the width and one less, and
//! patterns of mixed bits. Shift counts run from zero to one less than the
//! width; rotation counts go past it.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, OptLevel, run as run_built};
use lus_backend::layout::Target;
use lus_backend::llvm::{EmitOptions, emit};
use lus_backend::rir::interp::{Steps, Strict, run_with};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::{RirErrorKind, verify};
use lus_backend::rir::{Program, ReduceOp, Ty, VectorTy};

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
            panic!("{}\ndoes not read", lines.join("\n"));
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
        .join("vectors")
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
fn passes(mut checks: Checks, name: &str) {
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
            .take(8)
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

/// The lines of the functions `main` calls, and the name of each check, in
/// order: check `n` ends the program with status `n` when it fails. Each
/// type is checked in a function of its own, which keeps every function
/// small for the optimizer.
struct Checks {
    /// The lines of each function `main` calls, the last one open.
    done: Vec<Vec<String>>,
    lines: Vec<String>,
    next: usize,
    names: Vec<String>,
    /// The `i64` constant of each lane index already made.
    indices: BTreeMap<u32, String>,
    /// Lines written before `main`: variants and functions.
    head: Vec<String>,
}

impl Checks {
    fn new() -> Checks {
        Checks {
            done: Vec::new(),
            lines: Vec::new(),
            next: 0,
            names: Vec::new(),
            indices: BTreeMap::new(),
            head: Vec::new(),
        }
    }

    /// Closes the function being written and opens the next.
    fn section(&mut self) {
        if !self.lines.is_empty() {
            self.done.push(std::mem::take(&mut self.lines));
        }
        self.next = 0;
        self.indices.clear();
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

    fn constant(&mut self, ty: &str, bits: u64) -> String {
        match ty {
            "i64" => self.value(&format!("const {bits}")),
            _ => self.value(&format!("const {ty} {bits}")),
        }
    }

    /// The `i64` of a lane index, made once.
    fn index(&mut self, at: u32) -> String {
        if let Some(found) = self.indices.get(&at) {
            return found.clone();
        }
        let made = self.constant("i64", u64::from(at));
        self.indices.insert(at, made.clone());
        made
    }

    /// An integer of these bits that no optimizer knows: its bits go through
    /// a slot by a volatile store and a volatile load.
    fn opaque(&mut self, ty: &str, bits: u64) -> String {
        let slot = self.value(&format!("slot {ty}"));
        let known = self.constant(ty, bits);
        self.lines
            .push(format!("    store volatile {slot}, {known}"));
        self.value(&format!("load volatile {slot} : {ty}"))
    }

    /// A vector of these lanes that no optimizer knows: made by a `splat`
    /// and an `insert` of each other lane, then through a slot by a volatile
    /// store and a volatile load.
    fn vector(&mut self, ty: VectorTy, lanes: &[u64]) -> String {
        let text = ty.text();
        let lane = lane_text(ty);
        let first = self.constant(&lane, lanes[0]);
        let mut made = self.value(&format!("splat {text} {first}"));
        for (at, bits) in lanes.iter().enumerate().skip(1) {
            let known = self.constant(&lane, *bits);
            let index = self.index(at as u32);
            made = self.value(&format!("insert {text} {made}, {index}, {known}"));
        }
        let slot = self.value(&format!("slot {text}"));
        self.lines
            .push(format!("    store volatile {slot}, {made}"));
        self.value(&format!("load volatile {slot} : {text}"))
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

    /// The same of every lane of a vector, each read by `extract`.
    fn expect_lanes(&mut self, name: &str, ty: VectorTy, value: &str, lanes: &[u64]) {
        let text = ty.text();
        let lane = lane_text(ty);
        for (at, bits) in lanes.iter().enumerate() {
            let index = self.index(at as u32);
            let found = self.value(&format!("extract {text} {value}, {index}"));
            self.expect(format!("{name} lane {at}"), &lane, &found, *bits);
        }
    }

    /// The whole program.
    fn text(&mut self) -> String {
        self.section();
        let mut out = String::from("variant Decision { yes; no; }\nsymbol exit(int)\n");
        for line in &self.head {
            out.push_str(line);
            out.push('\n');
        }
        out.push_str(
            "\nfunction fail(v0: i64) -> () {\nb0(v0: i64):\n    callsymbol exit(v0)\n    unreachable\n}\n\n",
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
        for (number, lines) in self.done.iter().enumerate() {
            out.push_str(&format!("function check{number}() -> () {{\nb0():\n"));
            for line in lines {
                out.push_str(line);
                out.push('\n');
            }
            out.push_str("    return\n}\n\n");
        }
        out.push_str("function main() -> () {\nb0():\n");
        for number in 0..self.done.len() {
            out.push_str(&format!("    call check{number}()\n"));
        }
        out.push_str("    return\n}\n\nmain = main\n");
        out
    }
}

/// How the text form writes the lane type of a vector type.
fn lane_text(ty: VectorTy) -> String {
    format!("i{}", ty.lane_bits())
}

// ---- the samples and the oracle -------------------------------------------------------

/// Ones up to the width.
fn ones(width: u32) -> u64 {
    match width {
        64 => u64::MAX,
        _ => (1u64 << width) - 1,
    }
}

/// The bits read as a signed number of the width.
fn signed(width: u32, x: u64) -> i64 {
    let unused = 64 - width;
    ((x << unused) as i64) >> unused
}

/// The corners of a lane of the width.
fn corners(width: u32) -> Vec<u64> {
    let all = ones(width);
    let top = 1u64 << (width - 1);
    vec![
        0,
        1,
        all,
        top,
        top - 1,
        top + 1,
        u64::from(width) - 1,
        u64::from(width),
        0x5a5a_5a5a_5a5a_5a5a & all,
        0x0123_4567_89ab_cdef & all,
        2,
        all - 1,
    ]
}

/// The counts of a shift, each below the width.
fn shift_counts(width: u32) -> Vec<u64> {
    let w = u64::from(width);
    vec![0, 1, w / 2, w - 1, 3]
}

/// Lane `at` of the sample vectors of a kind: the first, the second
/// operand of pair `pair`, or a count of a shift. Each walks its list at a
/// pace of its own, so the lanes of two operands meet in many pairs.
fn sample(list: &[u64], at: usize, pace: usize, pair: usize) -> u64 {
    list[(at * pace + pair * 5 + pace) % list.len()]
}

/// The lanes of the first operand, of the second, and of a vector of
/// counts of a shift, for each pair.
fn operands(ty: VectorTy, pair: usize) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    let width = ty.lane_bits();
    let all = corners(width);
    let counts = shift_counts(width);
    let lanes = 0..ty.count() as usize;
    let a = lanes.clone().map(|at| sample(&all, at, 1, pair)).collect();
    let b = lanes.clone().map(|at| sample(&all, at, 7, pair)).collect();
    let c = lanes.map(|at| sample(&counts, at, 3, pair)).collect();
    (a, b, c)
}

/// The pairs of operands each type is tried on.
const PAIRS: usize = 3;

/// What an `int` op gives of two lanes of the width, as the integers of
/// Rust give it.
fn int_oracle(op: &str, width: u32, x: u64, y: u64) -> u64 {
    let all = ones(width);
    let (sx, sy) = (signed(width, x), signed(width, y));
    let turn = |left: u32| {
        let left = left % width;
        if left == 0 {
            x
        } else {
            ((x << left) | (x >> (width - left))) & all
        }
    };
    let found = match op {
        "add" => x.wrapping_add(y),
        "sub" => x.wrapping_sub(y),
        "mul" => x.wrapping_mul(y),
        "and" => x & y,
        "or" => x | y,
        "xor" => x ^ y,
        "shl" => x << y,
        "lshr" => x >> y,
        "ashr" => (sx >> y) as u64,
        "umin" => x.min(y),
        "umax" => x.max(y),
        "smin" => sx.min(sy) as u64,
        "smax" => sx.max(sy) as u64,
        "rotl" => turn((y % u64::from(width)) as u32),
        "rotr" => turn(width - (y % u64::from(width)) as u32),
        _ => panic!("no oracle for `{op}`"),
    };
    found & all
}

/// What a `unary` op gives of a lane of the width.
fn unary_oracle(op: &str, width: u32, x: u64) -> u64 {
    let unused = 64 - width;
    match op {
        "not" => !x & ones(width),
        "ctpop" => u64::from(x.count_ones()),
        "ctlz" => u64::from((x << unused).leading_zeros().min(width)),
        "cttz" => u64::from(x.trailing_zeros().min(width)),
        "bswap" => x.swap_bytes() >> unused,
        "bitreverse" => x.reverse_bits() >> unused,
        _ => panic!("no oracle for `{op}`"),
    }
}

/// The lane of the mask of a comparison of two lanes of the width.
fn compare_oracle(op: &str, width: u32, x: u64, y: u64) -> u64 {
    let holds = match op {
        "ult" => x < y,
        "slt" => signed(width, x) < signed(width, y),
        "eq" => x == y,
        _ => panic!("no oracle for `{op}`"),
    };
    if holds { ones(width) } else { 0 }
}

/// The fold of every lane of the width.
fn reduce_oracle(op: ReduceOp, width: u32, lanes: &[u64]) -> u64 {
    let all = ones(width);
    let found = match op {
        ReduceOp::Add => lanes.iter().fold(0u64, |held, x| held.wrapping_add(*x)),
        ReduceOp::And => lanes.iter().fold(all, |held, x| held & x),
        ReduceOp::Or => lanes.iter().fold(0, |held, x| held | x),
        ReduceOp::Xor => lanes.iter().fold(0, |held, x| held ^ x),
        ReduceOp::MinUnsigned => lanes.iter().copied().min().unwrap_or(0),
        ReduceOp::MaxUnsigned => lanes.iter().copied().max().unwrap_or(0),
        ReduceOp::MinSigned => lanes
            .iter()
            .copied()
            .min_by_key(|x| signed(width, *x))
            .unwrap_or(0),
        ReduceOp::MaxSigned => lanes
            .iter()
            .copied()
            .max_by_key(|x| signed(width, *x))
            .unwrap_or(0),
    };
    found & all
}

// ---- the programs ---------------------------------------------------------------------

/// Some `int` ops on every pair of sample vectors of every type. The
/// shifts take counts below the width as their second operand.
fn int_program(ops: &[&str], shifts: bool) -> Checks {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let width = ty.lane_bits();
        for pair in 0..PAIRS {
            let (a, b, counts) = operands(ty, pair);
            let b = if shifts { counts } else { b };
            let x = checks.vector(ty, &a);
            let y = checks.vector(ty, &b);
            for op in ops {
                let found = checks.value(&format!("int {op} {} {x}, {y}", ty.text()));
                let want: Vec<u64> = a
                    .iter()
                    .zip(&b)
                    .map(|(x, y)| int_oracle(op, width, *x, *y))
                    .collect();
                let name = format!("{op} {} pair {pair}", ty.text());
                checks.expect_lanes(&name, ty, &found, &want);
            }
        }
    }
    checks
}

#[test]
fn add_sub_and_mul_wrap_each_lane() {
    passes(int_program(&["add", "sub", "mul"], false), "arithmetic");
}

#[test]
fn and_or_and_xor_act_on_each_lane() {
    passes(int_program(&["and", "or", "xor"], false), "bits");
}

#[test]
fn a_shift_moves_each_lane_by_its_count() {
    passes(int_program(&["shl", "lshr", "ashr"], true), "shifts");
}

#[test]
fn min_and_max_read_each_lane_at_its_sign() {
    passes(
        int_program(&["umin", "umax", "smin", "smax"], false),
        "order",
    );
}

#[test]
fn a_rotation_turns_each_lane_by_its_count_modulo_the_width() {
    passes(int_program(&["rotl", "rotr"], false), "rotate");
}

/// Every `unary` op on every sample vector of every type.
fn unary_program(ops: &[&str]) -> Checks {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let width = ty.lane_bits();
        for pair in 0..PAIRS {
            let (a, _, _) = operands(ty, pair);
            let x = checks.vector(ty, &a);
            for op in ops {
                let found = checks.value(&format!("unary {op} {} {x}", ty.text()));
                let want: Vec<u64> = a.iter().map(|x| unary_oracle(op, width, *x)).collect();
                let name = format!("{op} {} pair {pair}", ty.text());
                checks.expect_lanes(&name, ty, &found, &want);
            }
        }
    }
    checks
}

#[test]
fn not_flips_every_bit_of_each_lane() {
    passes(unary_program(&["not"]), "not");
}

#[test]
fn the_counts_of_bits_of_each_lane_are_the_width_at_zero() {
    passes(unary_program(&["ctpop", "ctlz", "cttz"]), "counts");
}

#[test]
fn bswap_and_bitreverse_turn_each_lane_around() {
    passes(unary_program(&["bswap", "bitreverse"]), "reverse");
}

#[test]
fn a_comparison_gives_a_mask_of_all_ones_or_zero_in_each_lane() {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let width = ty.lane_bits();
        for pair in 0..PAIRS {
            let (a, b, _) = operands(ty, pair);
            let x = checks.vector(ty, &a);
            let y = checks.vector(ty, &b);
            for op in ["ult", "slt", "eq"] {
                // Each lane against itself too, which is where `eq` holds.
                for (right, lanes) in [(&y, &b), (&x, &a)] {
                    let found = checks.value(&format!("compare {op} {} {x}, {right}", ty.text()));
                    let want: Vec<u64> = a
                        .iter()
                        .zip(lanes)
                        .map(|(x, y)| compare_oracle(op, width, *x, *y))
                        .collect();
                    let name = format!("{op} {} pair {pair}", ty.text());
                    checks.expect_lanes(&name, ty, &found, &want);
                }
            }
        }
    }
    passes(checks, "compare");
}

#[test]
fn select_picks_by_the_top_bit_of_each_lane_of_the_mask() {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let width = ty.lane_bits();
        for pair in 0..PAIRS {
            let (a, b, _) = operands(ty, pair);
            // A mask of the corners: the top bit alone, every bit but the
            // top one, all ones, zero, one.
            let (mask, _, _) = operands(ty, pair + 1);
            let m = checks.vector(ty, &mask);
            let x = checks.vector(ty, &a);
            let y = checks.vector(ty, &b);
            let found = checks.value(&format!("select {} {m}, {x}, {y}", ty.text()));
            let top = 1u64 << (width - 1);
            let want: Vec<u64> = mask
                .iter()
                .zip(a.iter().zip(&b))
                .map(|(m, (x, y))| if m & top != 0 { *x } else { *y })
                .collect();
            let name = format!("select {} pair {pair}", ty.text());
            checks.expect_lanes(&name, ty, &found, &want);
            // A mask a comparison gave picks as the comparison says.
            let less = checks.value(&format!("compare ult {} {x}, {y}", ty.text()));
            let lesser = checks.value(&format!("select {} {less}, {x}, {y}", ty.text()));
            let want: Vec<u64> = a.iter().zip(&b).map(|(x, y)| *x.min(y)).collect();
            let name = format!("select of ult {} pair {pair}", ty.text());
            checks.expect_lanes(&name, ty, &lesser, &want);
        }
    }
    passes(checks, "select");
}

#[test]
fn a_shuffle_picks_each_lane_from_either_operand() {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let count = ty.count();
        let (a, b, _) = operands(ty, 0);
        let x = checks.vector(ty, &a);
        let y = checks.vector(ty, &b);
        // An interleave of the low lanes, the lanes of both reversed, a
        // broadcast of the last lane of `b`, and, where the counts allow,
        // the two joined and the low half of `b`.
        let mut masks: Vec<Vec<u32>> = vec![
            (0..count).map(|at| at / 2 + (at % 2) * count).collect(),
            (0..count).map(|at| 2 * count - 1 - at).collect(),
            vec![2 * count - 1; count as usize],
        ];
        if count < 64 {
            masks.push((0..2 * count).collect());
        }
        if count > 2 {
            masks.push((count..count + count / 2).collect());
        }
        let joined: Vec<u64> = a.iter().chain(&b).copied().collect();
        for (number, mask) in masks.iter().enumerate() {
            let out = VectorTy::new(ty.lane(), mask.len() as u32)
                .unwrap_or_else(|| panic!("a shuffle of {} to {} lanes", ty.text(), mask.len()));
            let indices: Vec<String> = mask.iter().map(u32::to_string).collect();
            let found = checks.value(&format!(
                "shuffle {} {x}, {y} to {} [{}]",
                ty.text(),
                out.text(),
                indices.join(", ")
            ));
            let want: Vec<u64> = mask.iter().map(|at| joined[*at as usize]).collect();
            let name = format!("shuffle {} mask {number}", ty.text());
            checks.expect_lanes(&name, out, &found, &want);
        }
    }
    passes(checks, "shuffle");
}

#[test]
fn a_shuffle_index_past_both_operands_is_refused() {
    let text = "function main() -> () {\nb0():\n    v0 = const i32 1\n    v1 = splat i32x4 v0\n    v2 = shuffle i32x4 v1, v1 to i32x2 [0, 8]\n    return\n}\n\nmain = main\n";
    let program = parse_program(text).unwrap_or_else(|_| panic!("the program reads"));
    let errors = verify(&program).err().unwrap_or_default();
    assert!(
        errors
            .iter()
            .any(|error| matches!(error.kind, RirErrorKind::ShuffleMask { .. })),
        "{errors:?}"
    );
}

#[test]
fn lanes_are_loaded_and_stored_at_any_cell_of_an_array() {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let text = ty.text();
        let lane = lane_text(ty);
        let count = ty.count() as usize;
        let (a, b, _) = operands(ty, 0);
        let x = checks.vector(ty, &a);
        let y = checks.vector(ty, &b);
        // Two vectors of cells, so cell 0 and cell `count` are aligned for
        // the vector and cell 1 is not.
        let block = checks.value(&format!("slot [{text}; 2]"));
        let first = checks.index(0);
        let middle = checks.index(count as u32);
        let second = checks.index(1);
        let at_first = checks.value(&format!("elemaddr inbounds {block}, {lane}, {first}"));
        let at_middle = checks.value(&format!("elemaddr inbounds {block}, {lane}, {middle}"));
        let at_second = checks.value(&format!("elemaddr inbounds {block}, {lane}, {second}"));
        checks.lines.push(format!("    store {at_first}, {x}"));
        checks.lines.push(format!("    store {at_middle}, {y}"));
        // Cells 1 to `count`: the lanes of `a` after the first, then lane 0
        // of `b`.
        let across = checks.value(&format!("load unaligned {at_second} : {text}"));
        let mut want: Vec<u64> = a[1..].to_vec();
        want.push(b[0]);
        checks.expect_lanes(&format!("load unaligned {text}"), ty, &across, &want);
        // `b` written over cells 1 to `count`, and the two halves read at
        // their alignment.
        checks
            .lines
            .push(format!("    store unaligned {at_second}, {y}"));
        let low = checks.value(&format!("load {at_first} : {text}"));
        let mut want = vec![a[0]];
        want.extend_from_slice(&b[..count - 1]);
        checks.expect_lanes(&format!("load of the low half {text}"), ty, &low, &want);
        let high = checks.value(&format!("load {at_middle} : {text}"));
        let mut want = vec![b[count - 1]];
        want.extend_from_slice(&b[1..]);
        checks.expect_lanes(&format!("load of the high half {text}"), ty, &high, &want);
    }
    passes(checks, "lanes in memory");
}

#[test]
fn a_reduction_folds_every_lane() {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let width = ty.lane_bits();
        let lane = lane_text(ty);
        for pair in 0..PAIRS {
            let (a, b, _) = operands(ty, pair);
            for lanes in [a, b] {
                let x = checks.vector(ty, &lanes);
                for op in ReduceOp::ALL {
                    let found = checks.value(&format!("reduce {} {} {x}", op.text(), ty.text()));
                    let want = reduce_oracle(op, width, &lanes);
                    let name = format!("reduce {} {} pair {pair}", op.text(), ty.text());
                    checks.expect(name, &lane, &found, want);
                }
            }
        }
    }
    passes(checks, "reduce");
}

#[test]
fn splat_extract_and_insert_reach_every_lane() {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let text = ty.text();
        let lane = lane_text(ty);
        let count = ty.count() as usize;
        for bits in corners(ty.lane_bits()) {
            // A splat of an integer no optimizer knows.
            let x = checks.opaque(&lane, bits);
            let every = checks.value(&format!("splat {text} {x}"));
            checks.expect_lanes(
                &format!("splat {text} {bits:#x}"),
                ty,
                &every,
                &vec![bits; count],
            );
        }
        let (a, b, _) = operands(ty, 0);
        let v = checks.vector(ty, &a);
        for at in 0..count {
            // An index no optimizer knows, at the first lane, the last, and
            // each between.
            let index = checks.opaque("i64", at as u64);
            let found = checks.value(&format!("extract {text} {v}, {index}"));
            checks.expect(format!("extract {text} lane {at}"), &lane, &found, a[at]);
            let put = checks.opaque(&lane, b[at]);
            let changed = checks.value(&format!("insert {text} {v}, {index}, {put}"));
            let mut want = a.clone();
            want[at] = b[at];
            if at == 0 || at + 1 == count {
                checks.expect_lanes(&format!("insert {text} lane {at}"), ty, &changed, &want);
            } else {
                // The lane put, and the one after, which stays.
                for near in [at, at + 1] {
                    let index = checks.index(near as u32);
                    let found = checks.value(&format!("extract {text} {changed}, {index}"));
                    let name = format!("insert {text} lane {at}, lane {near}");
                    checks.expect(name, &lane, &found, want[near]);
                }
            }
        }
    }
    passes(checks, "lanes");
}

#[test]
fn a_vector_moves_through_calls_jumps_variants_and_memory_whole() {
    let mut checks = Checks::new();
    for ty in VectorTy::all() {
        checks.section();
        let text = ty.text();
        let lane = lane_text(ty);
        let tag = text.replace('x', "_");
        // A parameter, a block parameter and a result.
        checks.head.push(format!(
            "\nfunction pass_{tag}(v0: {text}) -> ({text}) {{\nb0(v0: {text}):\n    jump b1(v0)\n\
             b1(v1: {text}):\n    return v1\n}}"
        ));
        // A field of a variant in registers, taken apart by a switch.
        checks
            .head
            .push(format!("variant Held_{tag} {{ some({text}); none; }}"));
        checks.head.push(format!(
            "\nfunction unwrap_{tag}(v0: Held_{tag}, v1: {text}) -> ({text}) {{\n\
             b0(v0: Held_{tag}, v1: {text}):\n    switch v0 {{ some => b1, none => b2 }}\n\
             b1(v2: {text}):\n    return v2\n\
             b2():\n    return v1\n}}"
        ));
        let (a, b, _) = operands(ty, 1);
        let x = checks.vector(ty, &a);
        let y = checks.vector(ty, &b);
        let passed = checks.value(&format!("call pass_{tag}({x})"));
        checks.expect_lanes(&format!("call {text}"), ty, &passed, &a);
        let held = checks.value(&format!("make Held_{tag}.some({x})"));
        let out = checks.value(&format!("call unwrap_{tag}({held}, {y})"));
        checks.expect_lanes(&format!("variant {text}"), ty, &out, &a);
        // The variant in memory: its tag, then the vector at its alignment.
        let cell = checks.value(&format!("slot Held_{tag}"));
        checks.lines.push(format!("    store {cell}, {held}"));
        let back = checks.value(&format!("load {cell} : Held_{tag}"));
        let out = checks.value(&format!("call unwrap_{tag}({back}, {y})"));
        checks.expect_lanes(&format!("variant in memory {text}"), ty, &out, &a);
        // Lane 0 at the lowest address, with no space between lanes: each
        // lane read back as an integer, and written as one.
        let slot = checks.value(&format!("slot {text}"));
        checks.lines.push(format!("    store {slot}, {x}"));
        for (at, bits) in a.iter().enumerate() {
            let index = checks.index(at as u32);
            let address = checks.value(&format!("elemaddr inbounds {slot}, {lane}, {index}"));
            let found = checks.value(&format!("load {address} : {lane}"));
            checks.expect(format!("memory {text} lane {at}"), &lane, &found, *bits);
            let put = checks.constant(&lane, b[at]);
            checks.lines.push(format!("    store {address}, {put}"));
        }
        let read = checks.value(&format!("load {slot} : {text}"));
        checks.expect_lanes(&format!("memory {text} written by lane"), ty, &read, &b);
    }
    passes(checks, "moves");
}

/// The text of the lanes of a vector constant: `[1, 2, 3, 4]`.
fn lanes_text(lanes: &[u64]) -> String {
    let lanes: Vec<String> = lanes.iter().map(u64::to_string).collect();
    format!("[{}]", lanes.join(", "))
}

#[test]
fn a_vector_constant_is_its_lanes_in_registers_and_in_static_data() {
    let mut checks = Checks::new();
    let mut data = 0usize;
    for ty in VectorTy::all() {
        checks.section();
        let text = ty.text();
        let lane = lane_text(ty);
        let tag = text.replace('x', "_");
        let (a, b, _) = operands(ty, 2);
        // An operand of the function.
        let made = checks.value(&format!("const {text} {}", lanes_text(&a)));
        checks.expect_lanes(&format!("const {text}"), ty, &made, &a);
        // The whole of a constant in static data, read by one load.
        checks.head.push(format!(
            "data d{data}: {text} = {{ {text} {} }}",
            lanes_text(&b)
        ));
        let whole = checks.value(&format!("data d{data}"));
        data += 1;
        let read = checks.value(&format!("load {whole} : {text}"));
        checks.expect_lanes(&format!("data {text}"), ty, &read, &b);
        // A field of a constant, after a byte, at the alignment of the
        // vector: each lane at its own address, lane 0 the lowest.
        checks
            .head
            .push(format!("layout Padded_{tag} = struct {{ i8, {text} }}"));
        checks.head.push(format!(
            "data d{data}: Padded_{tag} = {{ i8 7, {text} {} }}",
            lanes_text(&a)
        ));
        let padded = checks.value(&format!("data d{data}"));
        data += 1;
        let first = checks.value(&format!("fieldaddr {padded}, Padded_{tag}, 0"));
        let byte = checks.value(&format!("load {first} : i8"));
        checks.expect(format!("data before {text}"), "i8", &byte, 7);
        let field = checks.value(&format!("fieldaddr {padded}, Padded_{tag}, 1"));
        for (at, bits) in a.iter().enumerate() {
            let index = checks.index(at as u32);
            let address = checks.value(&format!("elemaddr inbounds {field}, {lane}, {index}"));
            let found = checks.value(&format!("load {address} : {lane}"));
            checks.expect(format!("data field {text} lane {at}"), &lane, &found, *bits);
        }
    }
    passes(checks, "constants");
}

/// The LLVM IR of a program of one function, `run`, that returns a vector
/// constant, beside a constant in static data that holds one.
fn constant_ir(target: Target) -> String {
    let text = "data d0: i8x16 = { i8x16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 255] }\n\
                layout Pair = struct { i8, i32x4 }\n\
                data d1: Pair = { i8 1, i32x4 [10, 20, 30, 4294967295] }\n\n\
                function run() -> (i32x4, ptr, ptr) {\nb0():\n\
                \x20   v0 = const i32x4 [10, 20, 30, 40]\n\
                \x20   v1 = data d0\n\
                \x20   v2 = data d1\n\
                \x20   return v0, v1, v2\n}\n\n\
                function main() -> () {\nb0():\n    v0, v1, v2 = call run()\n    return\n}\n\n\
                main = main\n";
    let program = read(text);
    match emit(&program, target, EmitOptions { facts: true }) {
        Ok(ir) => ir,
        Err(error) => panic!("no LLVM IR: {error:?}"),
    }
}

#[test]
fn a_vector_constant_is_one_constant_of_llvm() {
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let ir = constant_ir(target);
        // The operand is one constant vector, and nothing builds it.
        assert!(
            ir.contains("<4 x i32> <i32 10, i32 20, i32 30, i32 40>"),
            "{ir}"
        );
        assert!(!ir.contains("insertelement"), "{ir}");
        assert!(!ir.contains("shufflevector"), "{ir}");
        // Static data holds each vector as one constant vector, at the
        // alignment of the place: the vector's own, its size up to 16.
        let lanes: Vec<String> = (0..15)
            .map(|lane| format!("i8 {lane}"))
            .chain(["i8 255".to_string()])
            .collect();
        let whole = format!(
            "@d.0 = private constant <{{ <16 x i8> }}> <{{ <16 x i8> <{}> }}>, align 16",
            lanes.join(", ")
        );
        assert!(ir.contains(&whole), "{ir}");
        let padded = "@d.1 = private constant <{ i8, [15 x i8], <4 x i32> }> \
                      <{ i8 1, [15 x i8] zeroinitializer, \
                      <4 x i32> <i32 10, i32 20, i32 30, i32 4294967295> }>, align 16";
        assert!(ir.contains(padded), "{ir}");
    }
}

// ---- what the verifier and the reader refuse ------------------------------------------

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

#[test]
fn an_instruction_on_vectors_takes_operands_of_its_type() {
    assert_eq!(
        refused("v0: i32x4, v1: i32x4", "    v2 = int add i32x4 v0, v1\n"),
        Vec::new()
    );
    let wrong = [
        // Another count of lanes.
        ("v0: i32x4, v1: i32x8", "    v2 = int add i32x4 v0, v1\n"),
        // Another width of a lane.
        ("v0: i32x4, v1: i16x4", "    v2 = int xor i32x4 v0, v1\n"),
        // A mask of another width.
        (
            "v0: i8x4, v1: i32x4, v2: i32x4",
            "    v3 = select i32x4 v0, v1, v2\n",
        ),
        // A lane of another width.
        ("v0: i32", "    v1 = splat i64x2 v0\n"),
        ("v0: i32x4, v1: i32", "    v2 = extract i32x4 v0, v1\n"),
        (
            "v0: i32x4, v1: i64, v2: i64",
            "    v3 = insert i32x4 v0, v1, v2\n",
        ),
        ("v0: i8x16", "    v1 = reduce add i16x8 v0\n"),
        ("v0: i64", "    v1 = unary ctpop i64x2 v0\n"),
    ];
    for (params, line) in wrong {
        let found = refused(params, line);
        assert!(
            found
                .iter()
                .any(|kind| matches!(kind, RirErrorKind::WrongType { .. })),
            "{line}: {found:?}"
        );
    }
}

#[test]
fn no_lane_divides_and_no_lane_is_said_not_to_wrap() {
    for op in ["udiv", "sdiv", "urem", "srem", "addnuw", "subnsw", "mulnuw"] {
        let line = format!("    v2 = int {op} i32x4 v0, v1\n");
        let found = refused("v0: i32x4, v1: i32x4", &line);
        assert!(
            found
                .iter()
                .any(|kind| matches!(kind, RirErrorKind::NotOnVectors(_))),
            "{op}: {found:?}"
        );
    }
}

#[test]
fn a_vector_constant_has_one_value_of_its_width_for_each_lane() {
    assert_eq!(refused("", "    v0 = const i8x2 [0, 255]\n"), Vec::new());
    let ty = |lane, count| VectorTy::new(lane, count).unwrap_or_else(|| panic!("a vector"));
    assert_eq!(
        refused("", "    v0 = const i32x4 [1, 2, 3]\n"),
        vec![RirErrorKind::VectorLanes {
            ty: ty(Ty::I32, 4),
            got: 3
        }]
    );
    assert_eq!(
        refused("", "    v0 = const i8x2 [1, 256]\n"),
        vec![RirErrorKind::ConstTooWide {
            ty: Ty::I8,
            bits: 256
        }]
    );
    // In static data, a vector stands at a leaf of its own type alone.
    let data = |line: &str| {
        let text = format!("{line}\n\nfunction run() -> () {{\nb0():\n    return\n}}\n");
        let program = match parse_program(&text) {
            Ok(program) => program,
            Err(errors) => panic!("{errors:?}"),
        };
        match verify(&program) {
            Ok(()) => Vec::new(),
            Err(errors) => errors.iter().map(|error| error.kind).collect(),
        }
    };
    assert_eq!(data("data d0: i16x2 = { i16x2 [1, 65535] }"), Vec::new());
    assert!(matches!(
        data("data d0: i16x2 = { i32x2 [1, 2] }").as_slice(),
        [RirErrorKind::DataLeaf { .. }]
    ));
    assert!(matches!(
        data("data d0: i32 = { i32x2 [1, 2] }").as_slice(),
        [RirErrorKind::DataLeaf { .. }]
    ));
    assert_eq!(
        data("data d0: i16x2 = { i16x2 [1, 2, 3, 4] }"),
        vec![RirErrorKind::VectorLanes {
            ty: ty(Ty::I16, 2),
            got: 4
        }]
    );
    // The reader takes the lanes in brackets, and a count of its own.
    assert!(
        parse_program(
            "function run() -> () {\nb0():\n    v0 = const i32x3 [1, 2, 3]\n    return\n}\n"
        )
        .is_err()
    );
    assert!(
        parse_program("function run() -> () {\nb0():\n    v0 = const i32x2 1\n    return\n}\n")
            .is_err()
    );
}

#[test]
fn a_vector_has_a_count_of_lanes_of_its_own() {
    for ty in ["i32x3", "i8x1", "i8x128", "i64x0"] {
        let text = format!("function run(v0: {ty}) -> () {{\nb0(v0: {ty}):\n    return\n}}\n");
        assert!(parse_program(&text).is_err(), "{ty}");
    }
    for ty in VectorTy::all() {
        let text = ty.text();
        let program =
            format!("function run(v0: {text}) -> () {{\nb0(v0: {text}):\n    return\n}}\n");
        assert!(parse_program(&program).is_ok(), "{text}");
    }
    // A name the text form reads as a vector type names nothing else.
    assert!(parse_program("variant i8x16 { a; b; }\n").is_err());
    assert!(parse_program("variant i32x3 { a; b; }\n").is_err());
}

#[test]
fn a_vector_crosses_to_c_in_no_way() {
    let text = "symbol take(i32x4)\nsymbol give() -> i64x2\n\nfunction run() -> () {\nb0():\n    return\n}\n";
    let program = match parse_program(text) {
        Ok(program) => program,
        Err(errors) => panic!("{errors:?}"),
    };
    let found: Vec<RirErrorKind> = match verify(&program) {
        Ok(()) => Vec::new(),
        Err(errors) => errors.iter().map(|error| error.kind).collect(),
    };
    let crossing = found
        .iter()
        .filter(|kind| matches!(kind, RirErrorKind::VectorCrossesToC { .. }))
        .count();
    assert_eq!(crossing, 2, "{found:?}");
}

#[test]
fn a_vector_is_aligned_to_its_size_up_to_what_malloc_gives() {
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        for ty in VectorTy::all() {
            let size = ty.count() as u64 * u64::from(ty.lane_bits() / 8);
            let found = target.scalar(lus_backend::rir::Ty::Vector(ty));
            assert_eq!(
                found.map(|laid| (laid.size, laid.align)),
                Some((size, size.min(16))),
                "{}",
                ty.text()
            );
        }
    }
}
