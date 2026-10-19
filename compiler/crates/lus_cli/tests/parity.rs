//! The hot loop of `examples/binary_search.lus` against the one of
//! `examples/binary_search.c`, in the assembly `clang -O2` makes of each, on
//! both targets.
//!
//! A `loop` is a label and registers, a `match` a jump, the operators
//! instructions, and no proof is left (`lang.md` 5). So the loop of the
//! Luminus function should be no longer than the loop of the C function, with
//! no call, no trap and no bounds check in it. This test holds it to that.
//!
//! The program `compiler/tests/parity/binary_search/main.lus` searches a
//! local array of two numbers. Its data is known, so at `-O2` it folds to one `puts`, and the
//! function is read on its own: `lus build --emit-ir` writes the IR, the word
//! `internal` is dropped from the `define` of the function, and `clang -O2 -S`
//! makes the assembly. The C file goes through the same `clang`. Each
//! function is cut out of its `.s` with its directives and comments dropped,
//! and the cut text is a golden file under `compiler/tests/parity/`, so a
//! reader can compare the two loops by eye.
//!
//! The verdict is computed from the cut text, not from the golden: a new
//! `clang` changes the goldens and should not change the verdict. Write
//! `LUS_BLESS=1` in the environment to record the goldens again.
//!
//! Nothing is linked, so both targets run on any machine with `clang`. A
//! missing `clang` is a failure, never a skip, as in the other tests of the
//! command.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use lus_backend::driver::{Clang, ir_path};
use lus_backend::layout::Target;
use lus_backend::lower::names::rewrite;
use lus_testkit::{repo_root, snapshot};

/// The qualified name of the Luminus function, as the source writes it.
/// The search is generic in its order, so what is built is its one instance,
/// at `ord.of_u64`, numbered `1` (`lang.md` section 5).
const FUNCTION: &str = "examples.binary_search.binary_search.1";

/// The name of the C function.
const C_FUNCTION: &str = "bsearch";

/// The folder of the program under `compiler/tests/parity/`.
const PROGRAM: &str = "binary_search";

/// The programs of `compiler/tests/parity/` skipped until the compiler builds
/// what they need, by the name of their folder, under what they wait for.
const LATER: &[&str] = &[];

/// The targets whose verdict waits, each with what its loop does that the C
/// loop does not. Its goldens are still recorded and compared.
const LATER_TARGETS: &[(&str, &str)] = &[];

#[test]
fn every_later_entry_names_a_case() {
    for entry in LATER {
        assert!(
            parity_dir().join(entry).join("main.lus").is_file(),
            "{entry} is in LATER and is no program"
        );
    }
}

#[test]
fn every_later_target_is_a_target() {
    let targets = [Target::Arm64Apple, Target::X8664Linux].map(target_name);
    for (entry, _) in LATER_TARGETS {
        assert!(
            targets.contains(entry),
            "{entry} is in LATER_TARGETS and is no target"
        );
    }
}

/// The one line of the header the C file includes. `printf` is all it uses,
/// and a header of our own keeps the C side the same on every machine, also
/// on one that has no C library for the other target.
const STDIO: &str = "int printf(const char *, ...);\n";

// ---- The command -------------------------------------------------------------

/// Runs the command on these arguments and gives the status, the standard
/// output and the standard error.
fn call(args: &[&str]) -> (u8, String, String) {
    let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run(&args, &mut out, &mut err);
    (
        status,
        String::from_utf8(out).unwrap_or_default(),
        String::from_utf8(err).unwrap_or_default(),
    )
}

/// A fresh directory of this test, under the one Cargo gives the test binary.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("parity")
        .join(name);
    // A stale file of an earlier run would be read as this one's.
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    dir
}

/// The C compiler, or the test fails with the message the driver wrote.
fn require_clang() -> Clang {
    match Clang::find() {
        Ok(clang) => clang,
        Err(error) => panic!("{error}"),
    }
}

/// Where the program and the goldens are.
fn parity_dir() -> PathBuf {
    repo_root().join("compiler").join("tests").join("parity")
}

/// The name a target has on the command line and in the goldens.
fn target_name(target: Target) -> &'static str {
    match target {
        Target::Arm64Apple => "arm64-apple",
        Target::X8664Linux => "x86_64-linux",
    }
}

/// The short name of a target in the name of a golden file.
fn golden_name(target: Target) -> &'static str {
    match target {
        Target::Arm64Apple => "arm64",
        Target::X8664Linux => "x86_64",
    }
}

/// The label of a function in the assembly: Mach-O puts `_` in front of every
/// symbol, ELF does not.
fn label_of(target: Target, symbol: &str) -> String {
    match target {
        Target::Arm64Apple => format!("_{symbol}:"),
        Target::X8664Linux => format!("{symbol}:"),
    }
}

/// The symbol of the Luminus function: the name the lowering gives it, under
/// the prefix the emitter writes before every function.
fn luminus_symbol() -> String {
    format!("f.{}", rewrite(FUNCTION))
}

/// Builds the program for `target` with `--emit-ir` and gives the IR text.
fn luminus_ir(dir: &Path, target: Target) -> String {
    let repo = repo_root();
    let std_root = format!("std={}", repo.join("std").to_string_lossy());
    let examples = format!("examples={}", repo.join("examples").to_string_lossy());
    let file = parity_dir()
        .join(PROGRAM)
        .join("main.lus")
        .to_string_lossy()
        .into_owned();
    let out = dir.join("program");
    let out_arg = out.to_string_lossy().into_owned();
    let (status, _, err) = call(&[
        "build",
        "--root",
        &std_root,
        "--root",
        &examples,
        "--target",
        target_name(target),
        "--emit-ir",
        "-o",
        &out_arg,
        &file,
    ]);
    assert_eq!(status, 0, "the program did not build:\n{err}");
    let ir = ir_path(&out);
    fs::read_to_string(&ir).unwrap_or_else(|error| panic!("cannot read {}: {error}", ir.display()))
}

/// The IR with the word `internal` dropped from the one `define` of the
/// function, and nothing else changed. An internal function whose every call
/// is inlined is removed, and then there is nothing to read.
fn exported(ir: &str) -> String {
    let wanted = format!("@{}(", luminus_symbol());
    let defines: Vec<usize> = ir
        .lines()
        .enumerate()
        .filter(|(_, line)| line.starts_with("define ") && line.contains(&wanted))
        .map(|(at, _)| at)
        .collect();
    assert_eq!(
        defines.len(),
        1,
        "the IR should define {wanted} exactly once:\n{ir}"
    );
    let mut out = String::with_capacity(ir.len());
    for (at, line) in ir.lines().enumerate() {
        if defines.contains(&at) {
            let rest = line
                .strip_prefix("define internal fastcc ")
                .unwrap_or_else(|| panic!("the define is not internal fastcc: {line}"));
            out.push_str("define fastcc ");
            out.push_str(rest);
        } else {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

/// Runs `clang -O2 -S` for `target` on `input` and gives the assembly.
fn assemble(clang: &Clang, target: Target, input: &Path, extra: &[&str], out: &Path) -> String {
    let mut command = Command::new(clang.program());
    command
        .arg("-O2")
        .arg("-S")
        .arg("-target")
        .arg(target.triple())
        .args(extra)
        .arg("-o")
        .arg(out)
        .arg(input);
    let ran = command
        .output()
        .unwrap_or_else(|error| panic!("cannot run {}: {error}", clang.program().display()));
    assert!(
        ran.status.success(),
        "{command:?} failed:\n{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    fs::read_to_string(out).unwrap_or_else(|error| panic!("cannot read {}: {error}", out.display()))
}

/// The assembly of the Luminus function and of the C function, cut.
fn both_cut(target: Target) -> (String, String) {
    let clang = require_clang();
    let dir = scratch(golden_name(target));

    let ir = exported(&luminus_ir(&dir, target));
    let ll = dir.join("function.ll");
    fs::write(&ll, ir).unwrap_or_else(|error| panic!("cannot write {}: {error}", ll.display()));
    // The IR names its own triple, and `-target` overrides it on purpose.
    let luminus = assemble(
        &clang,
        target,
        &ll,
        &["-Wno-override-module"],
        &dir.join("function.s"),
    );

    let include = dir.join("include");
    fs::create_dir_all(&include)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", include.display()));
    fs::write(include.join("stdio.h"), STDIO)
        .unwrap_or_else(|error| panic!("cannot write stdio.h: {error}"));
    let include_arg = include.to_string_lossy().into_owned();
    let c_file = repo_root().join("examples").join("binary_search.c");
    let c = assemble(
        &clang,
        target,
        &c_file,
        &["-nostdinc", "-I", &include_arg],
        &dir.join("bsearch.s"),
    );

    let luminus = cut(target, &luminus, &luminus_symbol())
        .unwrap_or_else(|message| panic!("{message}\n{luminus}"));
    let c = cut(target, &c, C_FUNCTION).unwrap_or_else(|message| panic!("{message}\n{c}"));
    (luminus, c)
}

// ---- Cutting a function out of the assembly ----------------------------------

/// The character that starts a comment in the assembly of a target.
fn comment_mark(target: Target) -> char {
    match target {
        Target::Arm64Apple => ';',
        Target::X8664Linux => '#',
    }
}

/// The text of a function in the assembly `clang -S` wrote: from the line
/// that is its label to the comment `-- End function` that `clang` writes
/// after every function. The comment part of each line is dropped and so are
/// the lines that are directives, and what is left is trimmed at the end.
/// Labels are kept: a branch names them.
///
/// The end is the comment and not `.cfi_endproc`, since a function with no
/// unwind table has no `.cfi` directive at all.
fn cut(target: Target, assembly: &str, symbol: &str) -> Result<String, String> {
    let label = label_of(target, symbol);
    let mark = comment_mark(target);
    let mut lines = assembly.lines();
    let first = lines
        .by_ref()
        .find(|line| code_part(line, mark).trim() == label)
        .ok_or_else(|| format!("no label {label} in the assembly"))?;
    let mut out = format!("{}\n", code_part(first, mark).trim_end());
    for line in lines {
        let code = code_part(line, mark).trim_end();
        if line.contains("-- End function") {
            return Ok(out);
        }
        let trimmed = code.trim_start();
        if trimmed.is_empty() || (trimmed.starts_with('.') && !trimmed.ends_with(':')) {
            continue;
        }
        out.push_str(code);
        out.push('\n');
    }
    Err(format!("{label} has no end in the assembly"))
}

/// A line without its comment.
fn code_part(line: &str, mark: char) -> &str {
    line.split_once(mark).map_or(line, |(code, _)| code)
}

// ---- Reading the cut text ------------------------------------------------------

/// What a line of the cut text is.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Line {
    /// A label, without its `:`.
    Label(String),
    /// An instruction.
    Instruction(Instruction),
}

/// One instruction: its mnemonic, its operands and the text it was read from.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Instruction {
    mnemonic: String,
    operands: Vec<String>,
    text: String,
}

/// The lines of the cut text, the function's own label first.
fn read_lines(text: &str) -> Vec<Line> {
    text.lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
        .map(|line| match line.strip_suffix(':') {
            Some(label) if !label.contains(char::is_whitespace) => Line::Label(label.to_string()),
            _ => Line::Instruction(read_instruction(line)),
        })
        .collect()
}

/// An instruction line split into its mnemonic and its operands. A comma
/// inside `(..)` or `[..]` is part of a memory operand and does not split.
fn read_instruction(line: &str) -> Instruction {
    let (mnemonic, rest) = line
        .split_once(char::is_whitespace)
        .map_or((line, ""), |(mnemonic, rest)| (mnemonic, rest.trim()));
    let mut operands = Vec::new();
    let mut depth = 0usize;
    let mut current = String::new();
    for ch in rest.chars() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                operands.push(current.trim().to_string());
                current.clear();
                continue;
            }
            _ => {}
        }
        current.push(ch);
    }
    if !current.trim().is_empty() {
        operands.push(current.trim().to_string());
    }
    Instruction {
        mnemonic: mnemonic.to_string(),
        operands,
        text: line.to_string(),
    }
}

/// Whether an operand is in memory: `[..]` on arm64, `(..)` on x86-64.
fn is_memory(operand: &str) -> bool {
    operand.contains('[') || operand.contains('(')
}

/// Whether a mnemonic is a branch that is taken only on a condition.
fn is_conditional(mnemonic: &str) -> bool {
    mnemonic.starts_with("b.")
        || matches!(mnemonic, "cbz" | "cbnz" | "tbz" | "tbnz")
        || (mnemonic.starts_with('j') && mnemonic != "jmp" && mnemonic != "jmpq")
}

/// A loop: its label and the instructions from that label down to the
/// conditional branch that goes back to it.
#[derive(Clone, PartialEq, Eq, Debug)]
struct HotLoop {
    label: String,
    instructions: Vec<Instruction>,
}

impl HotLoop {
    /// The loop as a reader sees it, one instruction on a line.
    fn show(&self) -> String {
        let mut out = format!("{}:\n", self.label);
        for instruction in &self.instructions {
            out.push_str("    ");
            out.push_str(&instruction.text);
            out.push('\n');
        }
        out
    }
}

/// Every loop of the cut text: for each conditional branch whose label is
/// defined above it, the block from that label to the branch. They come in
/// the order of their branches.
fn loops(lines: &[Line]) -> Vec<HotLoop> {
    let mut found = Vec::new();
    for (at, line) in lines.iter().enumerate() {
        let Line::Instruction(branch) = line else {
            continue;
        };
        if !is_conditional(&branch.mnemonic) {
            continue;
        }
        let Some(target) = branch.operands.last() else {
            continue;
        };
        let above = lines.get(..at).unwrap_or_default();
        let Some(start) = above
            .iter()
            .position(|line| matches!(line, Line::Label(label) if label == target))
        else {
            continue;
        };
        let instructions = lines
            .get(start..=at)
            .unwrap_or_default()
            .iter()
            .filter_map(|line| match line {
                Line::Instruction(instruction) => Some(instruction.clone()),
                Line::Label(_) => None,
            })
            .collect();
        found.push(HotLoop {
            label: target.clone(),
            instructions,
        });
    }
    found
}

/// The innermost loop of a function: the one whose label comes last, and of
/// those the one whose branch comes first. An inner loop starts after the
/// outer one and ends before it. When `clang` rotates a loop so that two
/// branches go back, the one to the loop's header is taken. The same rule
/// reads both functions, so a rotation `clang` makes of both counts alike.
fn innermost_loop(text: &str) -> Result<HotLoop, String> {
    let lines = read_lines(text);
    let label_at = |label: &str| {
        lines
            .iter()
            .position(|line| matches!(line, Line::Label(name) if name == label))
    };
    loops(&lines)
        .into_iter()
        .enumerate()
        .max_by_key(|(order, found)| (label_at(&found.label), std::cmp::Reverse(*order)))
        .map(|(_, found)| found)
        .ok_or_else(|| "no backward conditional branch".to_string())
}

// ---- The classes of instructions -----------------------------------------------

/// What an instruction does, as far as the verdict asks.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Class {
    /// A load or a store.
    Memory,
    /// Plain arithmetic: add, subtract, a shift, a logical operation.
    Arithmetic,
    /// A compare that sets the flags.
    Compare,
    /// A conditional select, move or set.
    Select,
    /// A move from a register or of a constant into a register.
    Move,
    /// A jump, a conditional branch or a return.
    Branch,
    /// A call.
    Call,
    /// A trap or a call to the system.
    Trap,
}

/// The class of every mnemonic the verdict knows, on both targets. A move
/// listed as `Move` is `Memory` when one of its operands is in memory.
/// A mnemonic that is not here fails the verdict with its name, so that a new
/// instruction in a loop is looked at before it is counted.
const CLASSES: &[(&str, Class)] = &[
    // arm64: memory.
    ("ldr", Class::Memory),
    ("ldrb", Class::Memory),
    ("ldrh", Class::Memory),
    ("ldrsw", Class::Memory),
    ("ldur", Class::Memory),
    ("ldp", Class::Memory),
    ("str", Class::Memory),
    ("strb", Class::Memory),
    ("strh", Class::Memory),
    ("stur", Class::Memory),
    ("stp", Class::Memory),
    // arm64: arithmetic.
    ("add", Class::Arithmetic),
    ("adds", Class::Arithmetic),
    ("sub", Class::Arithmetic),
    ("subs", Class::Arithmetic),
    ("lsr", Class::Arithmetic),
    ("lsl", Class::Arithmetic),
    ("asr", Class::Arithmetic),
    ("and", Class::Arithmetic),
    ("orr", Class::Arithmetic),
    ("eor", Class::Arithmetic),
    ("neg", Class::Arithmetic),
    ("ubfx", Class::Arithmetic),
    // arm64: compare.
    ("cmp", Class::Compare),
    ("cmn", Class::Compare),
    ("tst", Class::Compare),
    ("ccmp", Class::Compare),
    // arm64: select.
    ("csel", Class::Select),
    ("csinc", Class::Select),
    ("csinv", Class::Select),
    ("csneg", Class::Select),
    ("cset", Class::Select),
    ("csetm", Class::Select),
    ("cinc", Class::Select),
    // arm64: move. No arm64 move reads memory.
    ("mov", Class::Move),
    ("movz", Class::Move),
    ("movk", Class::Move),
    ("movn", Class::Move),
    // arm64: branch.
    ("b", Class::Branch),
    ("b.eq", Class::Branch),
    ("b.ne", Class::Branch),
    ("b.lo", Class::Branch),
    ("b.hs", Class::Branch),
    ("b.hi", Class::Branch),
    ("b.ls", Class::Branch),
    ("b.lt", Class::Branch),
    ("b.le", Class::Branch),
    ("b.gt", Class::Branch),
    ("b.ge", Class::Branch),
    ("b.mi", Class::Branch),
    ("b.pl", Class::Branch),
    ("cbz", Class::Branch),
    ("cbnz", Class::Branch),
    ("tbz", Class::Branch),
    ("tbnz", Class::Branch),
    ("ret", Class::Branch),
    // arm64: call and trap.
    ("bl", Class::Call),
    ("blr", Class::Call),
    ("brk", Class::Trap),
    ("udf", Class::Trap),
    ("svc", Class::Trap),
    // x86-64: arithmetic.
    ("addq", Class::Arithmetic),
    ("addl", Class::Arithmetic),
    ("subq", Class::Arithmetic),
    ("subl", Class::Arithmetic),
    ("incq", Class::Arithmetic),
    ("incl", Class::Arithmetic),
    ("decq", Class::Arithmetic),
    ("decl", Class::Arithmetic),
    ("leaq", Class::Arithmetic),
    ("leal", Class::Arithmetic),
    ("shrq", Class::Arithmetic),
    ("shrl", Class::Arithmetic),
    ("shlq", Class::Arithmetic),
    ("shll", Class::Arithmetic),
    ("sarq", Class::Arithmetic),
    ("sarl", Class::Arithmetic),
    ("andq", Class::Arithmetic),
    ("andl", Class::Arithmetic),
    ("andb", Class::Arithmetic),
    ("orq", Class::Arithmetic),
    ("orl", Class::Arithmetic),
    ("xorq", Class::Arithmetic),
    ("xorl", Class::Arithmetic),
    ("negq", Class::Arithmetic),
    // x86-64: compare.
    ("cmpq", Class::Compare),
    ("cmpl", Class::Compare),
    ("cmpb", Class::Compare),
    ("testq", Class::Compare),
    ("testl", Class::Compare),
    ("testb", Class::Compare),
    // x86-64: select.
    ("cmoveq", Class::Select),
    ("cmovneq", Class::Select),
    ("cmovbq", Class::Select),
    ("cmovaeq", Class::Select),
    ("cmovaq", Class::Select),
    ("cmovbeq", Class::Select),
    ("cmovlq", Class::Select),
    ("cmovgeq", Class::Select),
    ("cmovgq", Class::Select),
    ("cmovleq", Class::Select),
    ("cmovel", Class::Select),
    ("cmovnel", Class::Select),
    ("cmovll", Class::Select),
    ("cmovgel", Class::Select),
    ("cmovgl", Class::Select),
    ("cmovlel", Class::Select),
    ("sete", Class::Select),
    ("setne", Class::Select),
    ("setb", Class::Select),
    ("setae", Class::Select),
    ("seta", Class::Select),
    ("setbe", Class::Select),
    ("setl", Class::Select),
    ("setge", Class::Select),
    ("setg", Class::Select),
    ("setle", Class::Select),
    // x86-64: move, or memory when an operand is in memory.
    ("movq", Class::Move),
    ("movl", Class::Move),
    ("movb", Class::Move),
    ("movzbl", Class::Move),
    ("movslq", Class::Move),
    ("movabsq", Class::Move),
    // x86-64: branch.
    ("jmp", Class::Branch),
    ("je", Class::Branch),
    ("jne", Class::Branch),
    ("jb", Class::Branch),
    ("jae", Class::Branch),
    ("ja", Class::Branch),
    ("jbe", Class::Branch),
    ("jl", Class::Branch),
    ("jge", Class::Branch),
    ("jg", Class::Branch),
    ("jle", Class::Branch),
    ("js", Class::Branch),
    ("jns", Class::Branch),
    ("retq", Class::Branch),
    // x86-64: call and trap.
    ("callq", Class::Call),
    ("call", Class::Call),
    ("ud2", Class::Trap),
    ("int3", Class::Trap),
    ("syscall", Class::Trap),
];

/// The class of an instruction, or its mnemonic when the table does not know
/// it.
fn class_of(instruction: &Instruction) -> Result<Class, String> {
    let class = CLASSES
        .iter()
        .find(|(mnemonic, _)| *mnemonic == instruction.mnemonic)
        .map(|(_, class)| *class)
        .ok_or_else(|| instruction.mnemonic.clone())?;
    if class == Class::Move && instruction.operands.iter().any(|op| is_memory(op)) {
        return Ok(Class::Memory);
    }
    Ok(class)
}

/// Whether an instruction reads memory. On arm64, whose memory operands are
/// `[..]`, only a load does. On x86-64 an instruction reads through any
/// memory operand, except `lea`, which only computes the address, and a move
/// whose one memory operand is where it writes.
fn loads(instruction: &Instruction) -> bool {
    let mnemonic = instruction.mnemonic.as_str();
    if instruction.operands.iter().any(|op| op.contains('[')) {
        return mnemonic.starts_with("ld");
    }
    if mnemonic.starts_with("lea") {
        return false;
    }
    let last = instruction.operands.len().saturating_sub(1);
    let is_move = mnemonic.starts_with("mov");
    instruction
        .operands
        .iter()
        .enumerate()
        .any(|(at, operand)| operand.contains('(') && (at != last || !is_move))
}

// ---- The verdict --------------------------------------------------------------

/// What the verdict counts of one loop.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Counted {
    instructions: usize,
    loads: usize,
    classes: BTreeSet<Class>,
}

/// Counts a loop, or gives the mnemonic the table does not know.
fn count(found: &HotLoop) -> Result<Counted, String> {
    let mut classes = BTreeSet::new();
    for instruction in &found.instructions {
        classes.insert(class_of(instruction)?);
    }
    Ok(Counted {
        instructions: found.instructions.len(),
        loads: found.instructions.iter().filter(|i| loads(i)).count(),
        classes,
    })
}

/// The verdict on the two cut functions: `Ok` with both counts when the
/// Luminus loop holds every rule, `Err` with what failed otherwise.
fn verdict(luminus: &str, c: &str) -> Result<(Counted, Counted), String> {
    // A loop compiled to more jumps than the C loop has more branches that go
    // back.
    let (our_branches, their_branches) = (
        loops(&read_lines(luminus)).len(),
        loops(&read_lines(c)).len(),
    );
    if our_branches > their_branches {
        return Err(format!(
            "the Luminus function has {our_branches} backward conditional branches, \
             and the C function {their_branches}\n{luminus}\n{c}"
        ));
    }
    let ours = innermost_loop(luminus).map_err(|why| format!("the Luminus function: {why}"))?;
    let theirs = innermost_loop(c).map_err(|why| format!("the C function: {why}"))?;
    let both = format!(
        "the Luminus loop:\n{}\nthe C loop:\n{}",
        ours.show(),
        theirs.show()
    );
    let unknown = |mnemonic: String| {
        format!("`{mnemonic}` is in no class of the table; say what it is\n{both}")
    };
    let our_count = count(&ours).map_err(unknown)?;
    let their_count = count(&theirs).map_err(unknown)?;
    let counts = format!(
        "{both}\nLuminus: {} instructions, {} loads; C: {} instructions, {} loads",
        our_count.instructions, our_count.loads, their_count.instructions, their_count.loads
    );
    let mut failures = Vec::new();
    for instruction in &ours.instructions {
        match class_of(instruction) {
            Ok(Class::Call) => failures.push(format!("a call: {}", instruction.text)),
            Ok(Class::Trap) => failures.push(format!("a trap: {}", instruction.text)),
            Ok(class) if !their_count.classes.contains(&class) => failures.push(format!(
                "{} is {class:?}, and the C loop has nothing of that class",
                instruction.text
            )),
            _ => {}
        }
    }
    if our_count.instructions > their_count.instructions {
        failures.push("the Luminus loop is longer than the C loop".to_string());
    }
    if our_count.loads != their_count.loads {
        failures.push("the two loops do not load the same number of times".to_string());
    }
    if failures.is_empty() {
        Ok((our_count, their_count))
    } else {
        Err(format!("{}\n\n{counts}", failures.join("\n")))
    }
}

/// Builds both functions for `target`, holds the cut text to the goldens and
/// the Luminus loop to the verdict.
fn parity_on(target: Target) {
    if LATER.contains(&PROGRAM) {
        return;
    }
    let (luminus, c) = both_cut(target);
    let dir = parity_dir();
    let name = golden_name(target);
    snapshot(&dir.join(format!("binary_search.{name}.s")), &luminus);
    snapshot(&dir.join(format!("bsearch.{name}.s")), &c);
    if LATER_TARGETS
        .iter()
        .any(|(later, _)| *later == target_name(target))
    {
        assert!(
            verdict(&luminus, &c).is_err(),
            "the loop on {} holds the verdict now: take it out of LATER_TARGETS",
            target_name(target)
        );
        return;
    }
    match verdict(&luminus, &c) {
        // Shown with `--nocapture`, for a reader who wants the numbers.
        Ok((ours, theirs)) => println!(
            "{}: Luminus {} instructions, {} loads; C {} instructions, {} loads",
            target_name(target),
            ours.instructions,
            ours.loads,
            theirs.instructions,
            theirs.loads
        ),
        Err(message) => panic!("on {}: {message}", target_name(target)),
    }
}

#[test]
fn the_hot_loop_of_binary_search_matches_the_c_file_on_arm64_apple() {
    parity_on(Target::Arm64Apple);
}

#[test]
fn the_hot_loop_of_binary_search_matches_the_c_file_on_x86_64_linux() {
    parity_on(Target::X8664Linux);
}

// ---- The parts, on text written by hand -------------------------------------------

/// Arm64 assembly in the shape `clang -S` writes it: comments, directives
/// and a function after the one that is cut.
const ARM64_TEXT: &str = "\t.globl\t_f.g ; -- Begin function f.g
\t.p2align\t2
_f.g:                                  ; @f.g
; %bb.0:                                ; %b0
\tmov\tx9, #0                          ; =0x0
LBB0_2:                                 ; %b2
\tldr\tx11, [x2, x9, lsl #3]
\tadd\tx9, x9, #1
\tcmp\tx9, x1
\tb.lo\tLBB0_2
\tret
                                        ; -- End function
_other:
\tret
                                        ; -- End function
";

/// X86-64 assembly in the shape `clang -S` writes it, with a loop that
/// `clang` rotated: two branches go back.
const X86_TEXT: &str = "f.g:                                    # @f.g
# %bb.0:
\txorl\t%ecx, %ecx
\tjmp\t.LBB0_2
\t.p2align\t4
.LBB0_6:                                #   in Loop: Header=BB0_2 Depth=1
\tdecl\t%esi
.LBB0_2:                                # =>This Inner Loop Header: Depth=1
\tmovl\t(%rdi,%rcx,4), %r9d
\tcmpl\t%edx, %r9d
\tjge\t.LBB0_6
\tincl\t%ecx
\tcmpl\t%esi, %ecx
\tjle\t.LBB0_2
\tmovl\t%ecx, 8(%rax)
\tretq
.Lfunc_end0:
\t.size\tf.g, .Lfunc_end0-f.g
                                        # -- End function
";

#[test]
fn the_cut_of_arm64_keeps_labels_and_instructions_and_drops_the_rest() {
    let cut = cut(Target::Arm64Apple, ARM64_TEXT, "f.g");
    assert_eq!(
        cut.as_deref(),
        Ok(
            "_f.g:\n\tmov\tx9, #0\nLBB0_2:\n\tldr\tx11, [x2, x9, lsl #3]\n\tadd\tx9, x9, #1\n\
            \tcmp\tx9, x1\n\tb.lo\tLBB0_2\n\tret\n"
        )
    );
}

#[test]
fn the_cut_of_x86_keeps_a_label_that_starts_with_a_dot() {
    let cut = cut(Target::X8664Linux, X86_TEXT, "f.g");
    let cut = cut.unwrap_or_else(|message| panic!("{message}"));
    assert!(cut.starts_with("f.g:\n\txorl\t%ecx, %ecx\n"), "{cut}");
    assert!(cut.contains("\n.LBB0_6:\n"), "{cut}");
    assert!(cut.contains("\n.Lfunc_end0:\n"), "{cut}");
    assert!(!cut.contains(".p2align"), "{cut}");
    assert!(!cut.contains(".size"), "{cut}");
    assert!(!cut.contains('#'), "{cut}");
    assert!(cut.ends_with("\tretq\n.Lfunc_end0:\n"), "{cut}");
}

#[test]
fn a_function_that_is_not_there_or_has_no_end_is_an_error() {
    assert!(cut(Target::Arm64Apple, ARM64_TEXT, "f.missing").is_err());
    assert!(cut(Target::Arm64Apple, "_f.g:\n\tret\n", "f.g").is_err());
}

#[test]
fn the_loop_finder_finds_the_one_loop_of_arm64() {
    let cut = cut(Target::Arm64Apple, ARM64_TEXT, "f.g").unwrap_or_default();
    assert_eq!(loops(&read_lines(&cut)).len(), 1);
    let found = innermost_loop(&cut).unwrap_or_else(|message| panic!("{message}"));
    assert_eq!(found.label, "LBB0_2");
    let mnemonics: Vec<&str> = found
        .instructions
        .iter()
        .map(|i| i.mnemonic.as_str())
        .collect();
    assert_eq!(mnemonics, ["ldr", "add", "cmp", "b.lo"]);
    assert_eq!(
        found.instructions.first().map(|i| i.operands.clone()),
        Some(vec!["x11".to_string(), "[x2, x9, lsl #3]".to_string()])
    );
}

#[test]
fn the_loop_finder_takes_the_loop_to_the_header_on_x86() {
    let cut = cut(Target::X8664Linux, X86_TEXT, "f.g").unwrap_or_default();
    // Two branches go back.
    assert_eq!(loops(&read_lines(&cut)).len(), 2);
    let found = innermost_loop(&cut).unwrap_or_else(|message| panic!("{message}"));
    assert_eq!(found.label, ".LBB0_2");
    let mnemonics: Vec<&str> = found
        .instructions
        .iter()
        .map(|i| i.mnemonic.as_str())
        .collect();
    assert_eq!(mnemonics, ["movl", "cmpl", "jge", "incl", "cmpl", "jle"]);
}

#[test]
fn the_loop_finder_takes_the_inner_of_two_nested_loops() {
    let text = "f:\nL1:\n\tadd\tx0, x0, #1\nL2:\n\tsub\tx1, x1, #1\n\tcbnz\tx1, L2\n\
                \tcmp\tx0, x2\n\tb.ne\tL1\n\tret\n";
    let found = innermost_loop(text).unwrap_or_else(|message| panic!("{message}"));
    assert_eq!(found.label, "L2");
    assert_eq!(found.instructions.len(), 2);
}

#[test]
fn a_forward_branch_and_a_jump_back_are_no_loop() {
    let text = "f:\nL1:\n\tadd\tx0, x0, #1\n\tb\tL1\n\tcbz\tx0, L2\nL2:\n\tret\n";
    assert!(loops(&read_lines(text)).is_empty());
}

#[test]
fn a_load_is_a_move_from_memory_and_a_store_is_not() {
    let load = read_instruction("movq\t(%rsi,%rdi,8), %r11");
    let store = read_instruction("movq\t%rcx, 32(%rax)");
    let register = read_instruction("movq\t%rdi, %r9");
    let address = read_instruction("leaq\t8(%rdi), %rax");
    let compare = read_instruction("cmpq\t(%rsi), %rax");
    assert_eq!(load.operands, ["(%rsi,%rdi,8)", "%r11"]);
    assert_eq!(class_of(&load), Ok(Class::Memory));
    assert_eq!(class_of(&store), Ok(Class::Memory));
    assert_eq!(class_of(&register), Ok(Class::Move));
    assert_eq!(class_of(&address), Ok(Class::Arithmetic));
    assert!(loads(&load));
    assert!(!loads(&store));
    assert!(!loads(&register));
    assert!(!loads(&address));
    assert!(loads(&compare));
    assert!(loads(&read_instruction("ldr\tx11, [x2, x1, lsl #3]")));
    assert!(!loads(&read_instruction("str\tx11, [x2]")));
    assert!(!loads(&read_instruction("add\tx1, x9, x11, lsr #1")));
}

#[test]
fn a_mnemonic_the_table_does_not_know_fails_with_its_name() {
    let unknown = read_instruction("madd\tx0, x1, x2, x3");
    assert_eq!(class_of(&unknown), Err("madd".to_string()));
    let luminus = "f:\nL:\n\tmadd\tx0, x1, x2, x3\n\tcbnz\tx0, L\n";
    let c = "g:\nL:\n\tadd\tx0, x1, x2\n\tcbnz\tx0, L\n";
    let message = verdict(luminus, c).err().unwrap_or_default();
    assert!(message.contains("`madd`"), "{message}");
}

#[test]
fn the_verdict_refuses_a_call_a_longer_loop_and_a_new_class() {
    let c = "g:\nL:\n\tldr\tx1, [x0]\n\tadd\tx0, x0, #8\n\tcmp\tx0, x2\n\tb.ne\tL\n";
    let same = "f:\nL:\n\tldr\tx1, [x0]\n\tadd\tx0, x0, #8\n\tcmp\tx0, x2\n\tb.ne\tL\n";
    assert!(verdict(same, c).is_ok());
    let call = "f:\nL:\n\tbl\t_g\n\tcmp\tx0, x2\n\tb.ne\tL\n";
    let message = verdict(call, c).err().unwrap_or_default();
    assert!(message.contains("a call: bl\t_g"), "{message}");
    let trap = "f:\nL:\n\tldr\tx1, [x0]\n\tbrk\t#0x1\n\tb.ne\tL\n";
    let message = verdict(trap, c).err().unwrap_or_default();
    assert!(message.contains("a trap"), "{message}");
    let longer = "f:\nL:\n\tldr\tx1, [x0]\n\tadd\tx0, x0, #8\n\tadd\tx0, x0, #8\n\
                  \tcmp\tx0, x2\n\tb.ne\tL\n";
    let message = verdict(longer, c).err().unwrap_or_default();
    assert!(message.contains("longer"), "{message}");
    assert!(
        message.contains("Luminus: 5 instructions, 1 loads"),
        "{message}"
    );
    let select = "f:\nL:\n\tldr\tx1, [x0]\n\tcsel\tx0, x1, x0, lo\n\tb.ne\tL\n";
    let message = verdict(select, c).err().unwrap_or_default();
    assert!(message.contains("Select"), "{message}");
    let no_load = "f:\nL:\n\tadd\tx0, x0, #8\n\tcmp\tx0, x2\n\tb.ne\tL\n";
    let message = verdict(no_load, c).err().unwrap_or_default();
    assert!(message.contains("same number"), "{message}");
}

#[test]
fn the_verdict_refuses_more_branches_back_than_the_c_function_has() {
    let c = "g:\nL:\n\tldr\tx1, [x0]\n\tadd\tx0, x0, #8\n\tcmp\tx0, x2\n\tb.ne\tL\n";
    let two = "f:\nM:\n\tadd\tx0, x0, #8\nL:\n\tldr\tx1, [x0]\n\tcmp\tx1, x3\n\tb.eq\tM\n\
               \tcmp\tx0, x2\n\tb.ne\tL\n";
    let message = verdict(two, c).err().unwrap_or_default();
    assert!(
        message.contains("2 backward conditional branches"),
        "{message}"
    );
    // The C function rotated the same way is held to the same loop.
    assert!(verdict(two, two).is_ok());
}

#[test]
fn every_mnemonic_of_the_goldens_is_in_the_table() {
    let dir = parity_dir();
    let mut seen = BTreeSet::new();
    for name in [
        "binary_search.arm64.s",
        "binary_search.x86_64.s",
        "bsearch.arm64.s",
        "bsearch.x86_64.s",
    ] {
        let path = dir.join(name);
        let text = fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
        for line in read_lines(&text) {
            if let Line::Instruction(instruction) = line {
                if let Err(mnemonic) = class_of(&instruction) {
                    panic!("{name}: `{mnemonic}` is in no class of the table");
                }
                seen.insert(instruction.mnemonic);
            }
        }
    }
    // The loops of the goldens use these, and each has the class the verdict
    // relies on.
    let expected = [
        ("ldr", Class::Memory),
        ("sub", Class::Arithmetic),
        ("add", Class::Arithmetic),
        ("cmp", Class::Compare),
        ("csel", Class::Select),
        ("csinc", Class::Select),
        ("b.eq", Class::Branch),
        ("b.lo", Class::Branch),
        ("subq", Class::Arithmetic),
        ("shrq", Class::Arithmetic),
        ("addq", Class::Arithmetic),
        ("incq", Class::Arithmetic),
        ("cmpq", Class::Compare),
        ("je", Class::Branch),
        ("jbe", Class::Branch),
    ];
    for (mnemonic, class) in expected {
        assert!(seen.contains(mnemonic), "no `{mnemonic}` in the goldens");
        let instruction = read_instruction(mnemonic);
        assert_eq!(class_of(&instruction), Ok(class), "{mnemonic}");
    }
}
