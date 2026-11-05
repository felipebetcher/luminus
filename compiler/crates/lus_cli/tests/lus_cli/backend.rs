//! `examples/binary_search.lus` from its source to a program that runs.
//!
//! The path is this test's own: the modules, the elaborator and the passes
//! over the core, as `lus build` runs them, then the lowering, the LLVM IR
//! and `clang`. The second check of the definitions is not on it, so the test
//! says what the backend makes of a program the checker accepts, whatever
//! the state of that second check.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, Link, OptLevel, run};
use lus_backend::layout::Target;
use lus_backend::llvm::{EmitOptions, emit_for};
use lus_backend::lower::{Entries, Exported, lower_entries};
use lus_backend::rir::Program;
use lus_core::ids::{GlobalId, Name};
use lus_elab::{DiskFiles, collect, elaborate, load};
use lus_testkit::{repo_root, with_big_stack};

/// The time the program gets before it is killed.
const LIMIT: Duration = Duration::from_secs(20);

/// A fresh directory of this test, under the one Cargo gives the test binary.
fn scratch(name: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("backend")
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)
        .unwrap_or_else(|error| panic!("cannot make {}: {error}", dir.display()));
    dir
}

/// The runtime IR of an example, lowered from its `main` for this target.
/// The file is elaborated and checked from source, and any error of the
/// checker or of the lowering fails the test with what it says.
fn lowered(example: &str, target: Target) -> Program {
    let asked = repo_root().join("examples").join(format!("{example}.lus"));
    lowered_file(&asked, target)
}

/// The same of any file: the runtime IR lowered from its `main`.
fn lowered_file(file: &Path, target: Target) -> Program {
    let example = file.to_string_lossy().into_owned();
    let example = example.as_str();
    let root = repo_root();
    let roots = vec![
        (
            "std".to_string(),
            root.join("std").to_string_lossy().into_owned(),
        ),
        (
            "examples".to_string(),
            root.join("examples").to_string_lossy().into_owned(),
        ),
    ];
    let asked = example.to_string();
    let mut session = load(&DiskFiles, &roots, std::slice::from_ref(&asked));
    collect(&mut session);
    assert!(session.input_errors().is_empty(), "{example} was not read");
    let mut run = elaborate(&session);
    let passes = lus_elab::passes::run(&mut run);
    let said: Vec<String> = session
        .diagnostics()
        .iter()
        .chain(run.diagnostics())
        .chain(&passes)
        .map(|diag| format!("{diag:?}"))
        .collect();
    assert!(said.is_empty(), "{}", said.join("\n"));
    assert!(run.not_checked().is_empty(), "a definition was not checked");

    let module = session
        .modules()
        .iter()
        .find(|module| session.path_of(module.id) == asked)
        .unwrap_or_else(|| panic!("{asked} is not a module of the run"));
    let main = run
        .definitions()
        .iter()
        .find(|defined| defined.module == module.id && run.ctx().text_of(defined.name) == "main")
        .map(|defined| defined.global)
        .unwrap_or_else(|| panic!("{example} has no `main`"));

    let signature = run.ctx().cx().signature();
    let mut qualified = vec![String::new(); signature.global_count() as usize];
    for declared in run.declared() {
        let module = session.name_of(declared.module);
        for index in declared.globals.0..declared.globals.1 {
            let bare = signature
                .global(GlobalId::new(index))
                .map_or_else(String::new, |decl| run.ctx().text_of(decl.name));
            if let Some(slot) = qualified.get_mut(index as usize) {
                *slot = format!("{module}.{bare}");
            }
        }
    }
    let global_name = move |id: GlobalId| {
        qualified
            .get(id.index() as usize)
            .cloned()
            .unwrap_or_default()
    };
    let texts = run.ctx().name_texts().to_vec();
    let names = move |name: Name| {
        texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    };
    let info = run.check_info().clone();
    // The `public` definitions of the file are C symbols (`lang.md` 5), as they
    // are when the command builds it.
    let public: Vec<(GlobalId, String)> = run
        .definitions()
        .iter()
        .filter(|defined| defined.module == module.id)
        .filter(|defined| {
            session
                .items(module.id)
                .get(defined.item.index as usize)
                .is_some_and(|item| item.is_pub)
        })
        .map(|defined| (defined.global, run.ctx().text_of(defined.name)))
        .collect();
    let exports: Vec<Exported<'_>> = public
        .iter()
        .map(|(global, name)| Exported {
            global: *global,
            name,
        })
        .collect();
    let entries = Entries {
        main: Some(main),
        exports: &exports,
        ..Entries::default()
    };
    let (cx, levels) = run.ctx_mut().core_mut();
    match lower_entries(cx, levels, &info, &names, &global_name, entries, target) {
        Ok((program, _)) => program,
        Err(errors) => {
            let said: Vec<String> = errors.iter().map(|error| format!("{error:?}")).collect();
            panic!("{example} was not lowered:\n{}", said.join("\n"))
        }
    }
}

#[test]
fn binary_search_finds_two_and_not_five_and_exits_with_the_index() {
    let Some(target) = Target::host() else {
        // No program runs on a machine that is neither of the two targets.
        return;
    };
    let clang = match Clang::find() {
        Ok(clang) => clang,
        Err(error) => panic!("{error}"),
    };
    let program = with_big_stack(move || lowered("binary_search", target));
    let dir = scratch("binary_search");
    for facts in [true, false] {
        let ir = emit_for(&program, target, EmitOptions { facts }, clang.dialect())
            .unwrap_or_else(|error| panic!("no LLVM IR (facts: {facts}): {error}"));
        let out = dir.join(if facts { "facts" } else { "no-facts" });
        let job = BuildJob {
            ir: &ir,
            link: &[],
            out: out.clone(),
            target,
            opt: OptLevel::O2,
            object_only: false,
        };
        if let Err(error) = clang.build(&job) {
            panic!("clang refused the IR (facts: {facts}): {error}");
        }
        let ran = run(&out, LIMIT).unwrap_or_else(|error| panic!("did not run: {error}"));
        assert_eq!(
            String::from_utf8_lossy(&ran.stdout),
            "2 is found\n5 is not found\n",
            "facts: {facts}"
        );
        // The status is the index the search found 2 at.
        assert_eq!(ran.status, Some(2), "facts: {facts}");
    }
}

/// Two registers of two widths, declared values the linker resolves
/// (`lang.md` 2.2, 4.2 and 5). `main` writes the first twice with one value,
/// reads it once for nothing, then copies it to the second and says what it
/// read.
const REGISTERS: &str = "\
(Host, puts) = std.effects;
(Pointer) = std.memory;
device = std.device;

external PORT: Pointer(u64);
external STATUS: Pointer(u32);

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    device.write(at = PORT, value = 7);
    device.write(at = PORT, value = 7);
    unused = device.read(at = PORT).got;
    seen = device.read(at = PORT).got;
    device.write(at = STATUS, value = 3);
    state = device.read(at = STATUS).got;
    match seen == 7 {
        .Yes { puts(text = \"the port holds 7\"); }
        .No { puts(text = \"the port holds something else\"); }
    };
    match state == 3 {
        .Yes { puts(text = \"the status is 3\"); }
        .No { puts(text = \"the status is something else\"); }
    };
};
";

/// The C file that defines the two symbols on a machine with no such
/// hardware: two globals.
const REGISTERS_C: &str = "\
unsigned long long PORT;
unsigned integer STATUS;
";

/// What is left of the accesses to the two registers in some LLVM IR: how
/// many volatile stores and loads at each width, and whether the two
/// symbols are declared and not defined.
fn accesses(ir: &str) -> ((usize, usize), (usize, usize), bool) {
    let count = |what: &str| ir.lines().filter(|line| line.contains(what)).count();
    let on = |what: &str, symbol: &str| {
        ir.lines()
            .filter(|line| line.contains(what) && line.contains(symbol))
            .count()
    };
    assert_eq!(
        count("store volatile"),
        on("store volatile", "@PORT") + on("store volatile", "@STATUS"),
        "{ir}"
    );
    let external = ["@PORT = external global", "@STATUS = external global"]
        .iter()
        .all(|line| count(line) == 1);
    (
        (
            on("store volatile i64 7, ptr @PORT", ""),
            on("= load volatile i64, ptr @PORT", ""),
        ),
        (
            on("store volatile i32 3, ptr @STATUS", ""),
            on("= load volatile i32, ptr @STATUS", ""),
        ),
        external,
    )
}

#[test]
fn a_register_is_read_and_written_as_written_and_the_linker_gives_its_address() {
    let Some(target) = Target::host() else {
        return;
    };
    let clang = match Clang::find() {
        Ok(clang) => clang,
        Err(error) => panic!("{error}"),
    };
    let dir = scratch("registers");
    let source = dir.join("registers.lus");
    fs::write(&source, REGISTERS).unwrap_or_else(|error| panic!("{error}"));
    let c_file = dir.join("registers.c");
    fs::write(&c_file, REGISTERS_C).unwrap_or_else(|error| panic!("{error}"));
    let program = {
        let source = source.clone();
        with_big_stack(move || lowered_file(&source, target))
    };
    for facts in [true, false] {
        let ir = emit_for(&program, target, EmitOptions { facts }, clang.dialect())
            .unwrap_or_else(|error| panic!("no LLVM IR (facts: {facts}): {error}"));
        // As it is emitted: each write is a volatile store and each read a
        // volatile load, of the width of the register, at a symbol the
        // module declares and does not define. Two writes of one value are
        // two stores, and the read nothing uses is a load.
        assert_eq!(accesses(&ir), ((2, 2), (1, 1), true), "{ir}");
        // In the order they are written.
        let lines: Vec<&str> = ir
            .lines()
            .filter(|line| line.contains("volatile"))
            .collect();
        let kinds: Vec<&str> = lines
            .iter()
            .map(|line| match line.contains("store volatile") {
                true => "store",
                false => "load",
            })
            .collect();
        assert_eq!(
            kinds,
            ["store", "store", "load", "load", "store", "load"],
            "{ir}"
        );

        // After the optimizer: none is merged with another and none is
        // removed.
        let name = if facts { "facts" } else { "no-facts" };
        let written = dir.join(format!("{name}.ll"));
        fs::write(&written, &ir).unwrap_or_else(|error| panic!("{error}"));
        let optimized = dir.join(format!("{name}.O2.ll"));
        let made = std::process::Command::new(clang.program())
            .args(["-O2", "-S", "-emit-llvm", "-Wno-override-module", "-o"])
            .arg(&optimized)
            .arg(&written)
            .output()
            .unwrap_or_else(|error| panic!("clang did not start: {error}"));
        assert!(
            made.status.success(),
            "{}",
            String::from_utf8_lossy(&made.stderr)
        );
        let after = fs::read_to_string(&optimized).unwrap_or_else(|error| panic!("{error}"));
        let on = |what: &str| after.lines().filter(|line| line.contains(what)).count();
        assert_eq!(on("store volatile i64 7, ptr @PORT"), 2, "{after}");
        assert_eq!(on("= load volatile i64, ptr @PORT"), 2, "{after}");
        assert_eq!(on("store volatile i32 3, ptr @STATUS"), 1, "{after}");
        assert_eq!(on("= load volatile i32, ptr @STATUS"), 1, "{after}");
        assert_eq!(on("@PORT = external"), 1, "{after}");
        assert_eq!(on("@STATUS = external"), 1, "{after}");

        // Linked against a C file that defines the two symbols, the
        // program runs and reads back what it wrote.
        for opt in [OptLevel::O0, OptLevel::O2] {
            let out = dir.join(format!("{name}-{}", opt.name()));
            let job = BuildJob {
                ir: &ir,
                link: &[Link::Input(c_file.clone())],
                out: out.clone(),
                target,
                opt,
                object_only: false,
            };
            if let Err(error) = clang.build(&job) {
                panic!("clang refused the IR (facts: {facts}): {error}");
            }
            let ran = run(&out, LIMIT).unwrap_or_else(|error| panic!("did not run: {error}"));
            assert_eq!(
                String::from_utf8_lossy(&ran.stdout),
                "the port holds 7\nthe status is 3\n",
                "facts: {facts}"
            );
            assert_eq!(ran.status, Some(0), "facts: {facts}");
        }
    }
}

/// A block of two registers of two widths behind one declared value
/// (`lang.md` 4.2, 4.6 and 5). `main` reads what each register starts
/// with, writes each, and reads each back: the `Device` of the block is
/// cut by field, and each register is at its own address inside the block.
const BLOCK: &str = "\
(Host, puts) = std.effects;
(Pointer) = std.memory;
device = std.device;

Block = type { Block(status: u32, data: u64) };

external BLOCK: Pointer(Block);

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    first = device.read(at = BLOCK.status.pointer).got;
    second = device.read(at = BLOCK.data.pointer).got;
    device.write(at = BLOCK.status.pointer, value = 3);
    device.write(at = BLOCK.data.pointer, value = 7);
    state = device.read(at = BLOCK.status.pointer).got;
    seen = device.read(at = BLOCK.data.pointer).got;
    match first == 5 {
        .Yes { puts(text = \"the status starts at 5\"); }
        .No { puts(text = \"the status starts at something else\"); }
    };
    match second == 9 {
        .Yes { puts(text = \"the data starts at 9\"); }
        .No { puts(text = \"the data starts at something else\"); }
    };
    match state == 3 {
        .Yes { puts(text = \"the status is 3\"); }
        .No { puts(text = \"the status is something else\"); }
    };
    match seen == 7 {
        .Yes { puts(text = \"the data is 7\"); }
        .No { puts(text = \"the data is something else\"); }
    };
};
";

/// The C file that defines the block: one global, a struct of the two
/// registers, with what each starts with. `left` says what the program
/// left in it, read by C at the offsets C gives the fields.
const BLOCK_C: &str = "\
#include <stdio.h>
struct block { unsigned integer status; unsigned long long data; };
struct block BLOCK = { 5, 9 };
__attribute__((destructor)) static void left(void) {
    printf(\"C reads %u and %llu\\n\", BLOCK.status, BLOCK.data);
}
";

#[test]
fn each_register_of_a_block_is_read_and_written_at_its_own_width_and_offset() {
    let Some(target) = Target::host() else {
        return;
    };
    let clang = match Clang::find() {
        Ok(clang) => clang,
        Err(error) => panic!("{error}"),
    };
    let dir = scratch("register_block");
    let source = dir.join("block.lus");
    fs::write(&source, BLOCK).unwrap_or_else(|error| panic!("{error}"));
    let c_file = dir.join("block.c");
    fs::write(&c_file, BLOCK_C).unwrap_or_else(|error| panic!("{error}"));
    let program = {
        let source = source.clone();
        with_big_stack(move || lowered_file(&source, target))
    };
    for facts in [true, false] {
        let ir = emit_for(&program, target, EmitOptions { facts }, clang.dialect())
            .unwrap_or_else(|error| panic!("no LLVM IR (facts: {facts}): {error}"));
        // As it is emitted: the block is one symbol the module declares
        // and does not define, and each access is volatile, of the width
        // of its register, at the offset of its field, in the order it is
        // written.
        assert_eq!(
            ir.lines()
                .filter(|line| line.contains("@BLOCK = external global"))
                .count(),
            1,
            "{ir}"
        );
        let mut offsets: Vec<(&str, &str)> = Vec::new();
        let mut seen: Vec<(&str, &str, &str)> = Vec::new();
        for line in ir.lines().map(str::trim) {
            // With the facts the address says it stays inside the block.
            if let Some((name, rest)) = line.split_once(" = getelementptr ")
                && let Some((_, offset)) = rest.split_once("i8, ptr @BLOCK, i64 ")
            {
                offsets.push((name, offset));
            }
            if !line.contains("volatile") {
                continue;
            }
            let (kind, width) = match line.contains("store volatile") {
                true => (
                    "store",
                    if line.contains("store volatile i32 ") {
                        "i32"
                    } else {
                        "i64"
                    },
                ),
                false => (
                    "load",
                    if line.contains("load volatile i32,") {
                        "i32"
                    } else {
                        "i64"
                    },
                ),
            };
            let at = line.rsplit("ptr ").next().unwrap_or_default();
            // Every access says its alignment after its address.
            let at = at.split(", align").next().unwrap_or_default();
            let offset = offsets
                .iter()
                .rev()
                .find(|(name, _)| *name == at)
                .map(|(_, offset)| *offset)
                .unwrap_or_else(|| panic!("`{line}` is at no field of the block:\n{ir}"));
            seen.push((kind, width, offset));
        }
        assert_eq!(
            seen,
            [
                ("load", "i32", "0"),
                ("load", "i64", "8"),
                ("store", "i32", "0"),
                ("store", "i64", "8"),
                ("load", "i32", "0"),
                ("load", "i64", "8"),
            ],
            "{ir}"
        );
        assert_eq!(
            ir.lines()
                .filter(|line| line.contains("store volatile i32 3,")
                    || line.contains("store volatile i64 7,"))
                .count(),
            2,
            "{ir}"
        );

        // Linked against a C file that defines the block as a struct, the
        // program reads what C put in each field, and C reads what the
        // program wrote: the two agree on the width and the offset of each
        // register.
        let name = if facts { "facts" } else { "no-facts" };
        for opt in [OptLevel::O0, OptLevel::O2] {
            let out = dir.join(format!("{name}-{}", opt.name()));
            let job = BuildJob {
                ir: &ir,
                link: &[Link::Input(c_file.clone())],
                out: out.clone(),
                target,
                opt,
                object_only: false,
            };
            if let Err(error) = clang.build(&job) {
                panic!("clang refused the IR (facts: {facts}): {error}");
            }
            let ran = run(&out, LIMIT).unwrap_or_else(|error| panic!("did not run: {error}"));
            assert_eq!(
                String::from_utf8_lossy(&ran.stdout),
                "the status starts at 5\nthe data starts at 9\n\
                 the status is 3\nthe data is 7\nC reads 3 and 7\n",
                "facts: {facts}"
            );
            assert_eq!(ran.status, Some(0), "facts: {facts}");
        }
    }
}

/// An array of four registers behind one declared value (`lang.md` 4.2,
/// 4.6 and 5). `main` reads the last register, writes the third, reads it
/// back at an index a function proves below four, and hands the `Device` of
/// a range of two registers to a function that writes the second of them:
/// the `Device` of the array is cut by range and by cell, and mended where
/// the whole is asked.
const ARRAY: &str = "\
(Host, puts) = std.effects;
(Pointer) = std.memory;
memory = std.memory;
device = std.device;
(Device) = std.device;

external REGS: Pointer(Array(u64, 4));

poke = function (at: Pointer(Array(u64, 2)), held: Device(at)) -> (held) {
    device.write(at = at[1].pointer, value = 9);
};

peek = function (i: u64, below: natural(i) < 4, held: Device(REGS)) -> (got: u64, held) {
    seen = device.read(at = REGS[i].pointer).got;
    (got = seen)
};

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    last = device.read(at = REGS[3].pointer).got;
    device.write(at = REGS[2].pointer, value = 7);
    seven = peek(i = 2).got;
    (piece) = memory.slice(at = REGS, from = 1, count = 2);
    poke(at = piece);
    nine = peek(i = 2).got;
    match last == 13 {
        .Yes { puts(text = \"the last register starts at 13\"); }
        .No { puts(text = \"the last register starts at something else\"); }
    };
    match seven == 7 {
        .Yes { puts(text = \"the third register is 7\"); }
        .No { puts(text = \"the third register is something else\"); }
    };
    match nine == 9 {
        .Yes { puts(text = \"the third register is 9\"); }
        .No { puts(text = \"the third register is something else\"); }
    };
};
";

/// The C file that defines the array, with what each register starts
/// with. `left` says what the program left in it.
const ARRAY_C: &str = "\
#include <stdio.h>
unsigned long long REGS[4] = { 10, 11, 12, 13 };
__attribute__((destructor)) static void left(void) {
    printf(\"C reads %llu %llu %llu %llu\\n\", REGS[0], REGS[1], REGS[2], REGS[3]);
}
";

#[test]
fn each_register_of_an_array_is_read_and_written_at_its_index() {
    let Some(target) = Target::host() else {
        return;
    };
    let clang = match Clang::find() {
        Ok(clang) => clang,
        Err(error) => panic!("{error}"),
    };
    let dir = scratch("register_array");
    let source = dir.join("array.lus");
    fs::write(&source, ARRAY).unwrap_or_else(|error| panic!("{error}"));
    let c_file = dir.join("array.c");
    fs::write(&c_file, ARRAY_C).unwrap_or_else(|error| panic!("{error}"));
    let program = {
        let source = source.clone();
        with_big_stack(move || lowered_file(&source, target))
    };
    for facts in [true, false] {
        let ir = emit_for(&program, target, EmitOptions { facts }, clang.dialect())
            .unwrap_or_else(|error| panic!("no LLVM IR (facts: {facts}): {error}"));
        // The moves of the checker are no code: what is left of the
        // registers is two volatile loads in `main`, one in `peek`, and a
        // volatile store in `main` and one in `poke`.
        let count = |what: &str| ir.lines().filter(|line| line.contains(what)).count();
        assert_eq!(count("= load volatile i64"), 2, "{ir}");
        assert_eq!(count("store volatile i64"), 2, "{ir}");
        let name = if facts { "facts" } else { "no-facts" };
        for opt in [OptLevel::O0, OptLevel::O2] {
            let out = dir.join(format!("{name}-{}", opt.name()));
            let job = BuildJob {
                ir: &ir,
                link: &[Link::Input(c_file.clone())],
                out: out.clone(),
                target,
                opt,
                object_only: false,
            };
            if let Err(error) = clang.build(&job) {
                panic!("clang refused the IR (facts: {facts}): {error}");
            }
            let ran = run(&out, LIMIT).unwrap_or_else(|error| panic!("did not run: {error}"));
            assert_eq!(
                String::from_utf8_lossy(&ran.stdout),
                "the last register starts at 13\nthe third register is 7\n\
                 the third register is 9\nC reads 10 11 9 13\n",
                "facts: {facts}"
            );
            assert_eq!(ran.status, Some(0), "facts: {facts}");
        }
    }
}
