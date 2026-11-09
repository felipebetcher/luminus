//! Facts as LLVM attributes, and what `--no-attributes` means.
//!
//! Two snapshots hold one program with every fact on and the same program with
//! the facts off, and the real `clang` reads both for both targets.
//!
//! [`no_attributes_holds`] is the definition of `--no-attributes`: the text of
//! a program emitted with the facts off carries none of the attributes a proof
//! gave, no `nuw`, no `inbounds` but the two of the construction, and no
//! `unreachable` that `llvm.trap` does not precede. Every program of
//! `compiler/tests/rir/` goes through it.

use crate::rir_lib;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use lus_backend::layout::Target;
use lus_backend::llvm::{EmitError, EmitOptions, emit};
use lus_backend::rir::{
    Block, CtorDef, End, FuncId, Function, FunctionFacts, Inst, Op, ParamFacts, Program, Ty,
    ValueId, VariantDef, VariantId,
};
use lus_testkit::rir;
use rir_lib::checked;

/// Where the snapshots of this module live.
fn snapshots() -> PathBuf {
    lus_testkit::repo_root().join("compiler/crates/lus_backend/tests/snapshots/facts")
}

/// The LLVM IR of a program, or the test fails with what stopped the emitter.
fn ir(name: &str, text: &str, target: Target, facts: bool) -> String {
    let program = checked(name, text);
    match emit(&program, target, EmitOptions { facts }) {
        Ok(found) => found,
        Err(error) => panic!("{name} has no LLVM IR: {error}"),
    }
}

/// A program with every fact a proof can give: `total`, a parameter that
/// carries all four parameter facts, a parameter that carries one, parameters
/// that carry none, a result that is never null, a cycle whose results go through memory, a `nuw`, an
/// address of a field and one of an element, a constructor a proof ruled out
/// and an end control never gets to.
const EVERY_FACT: &str = r#"
variant Decision { yes; no; }
variant Wide { full(i64, ptr, i64); empty; }
layout Pair = struct { i64, i64 }
symbol malloc(i64) -> ptr
symbol exit(int)

// Every fact at once: the function is total, its first parameter carries all
// four parameter facts, and its second carries none.
function read_pair(v0: ptr noalias readonly nonnull deref 16, v1: i64) -> (i64) total {
b0(v0: ptr, v1: i64):
    v2 = fieldaddr v0, Pair, 0
    v3 = load v2 : i64
    v4 = fieldaddr v0, Pair, 1
    v5 = load v4 : i64
    v6 = int addnuw i64 v3, v5
    v7 = int mulnuw i64 v6, v1
    return v7
}

// One fact on the address, none on the index, and an element address a proof
// says is in bounds.
function at(v0: ptr nonnull, v1: i64) -> (i64) {
b0(v0: ptr, v1: i64):
    v2 = elemaddr inbounds v0, i64, v1
    v3 = load v2 : i64
    return v3
}

// What it gives back is the address it is given, which is never null.
function same(v0: ptr nonnull) -> (ptr nonnull) total {
b0(v0: ptr):
    return v0
}

// A cycle of two functions whose one result is four scalars, so they write to
// the address they are given: `%ret` carries the facts of the construction,
// and the facts of a proof stand on the same line.
function walk(v0: ptr noalias nonnull deref 16, v1: i64) -> (Wide) cycle 0 {
b0(v0: ptr, v1: i64):
    v2 = const 0
    v3 = compare eq i64 v1, v2 : Decision
    switch v3 { yes => b1, no => b2 }
b1():
    v4 = make Wide.full(v1, v0, v1)
    return v4
b2():
    v5 = const 1
    v6 = int subnuw i64 v1, v5
    tailcall back(v0, v6)
}

function back(v0: ptr noalias nonnull deref 16, v1: i64) -> (Wide) cycle 0 {
b0(v0: ptr, v1: i64):
    tailcall walk(v0, v1)
}

// A proof ruled `empty` out, so the switch has no arm for it.
function only_full(v0: Wide) -> (i64) {
b0(v0: Wide):
    switch v0 { full => b1 }
b1(v1: i64, v2: ptr, v3: i64):
    return v1
}

// A proof beside the divisor said it is a power of two.
function mask(v0: i64, v1: i64 pow2) -> (i64) {
b0(v0: i64, v1: i64):
    v2 = int urem i64 v0, v1
    return v2
}

// A proof says control never gets here.
function nowhere() -> (i64) {
b0():
    unreachable
}

// The address `walk` is given is `nonnull deref 16`, so it is a pair from the
// allocator and not `null`.
function start() -> () {
b0():
    v0 = sizeof Pair
    v1 = callsymbol malloc(v0)
    v2 = null
    v3 = equal v1, v2 : Decision
    switch v3 { yes => b1, no => b2 }
b1():
    v4 = const 1
    callsymbol exit(v4)
    unreachable
b2():
    v5 = const 0
    v6 = call walk(v1, v5)
    v7 = call only_full(v6)
    v8 = call same(v1)
    return
}

main = start
"#;

#[test]
fn every_fact_is_an_attribute_of_the_definition() {
    let found = ir("every_fact", EVERY_FACT, Target::Arm64Apple, true);
    lus_testkit::snapshot(&snapshots().join("every_fact.ll"), &found);
    // The order of the attributes is fixed: `noundef`, then the rows of the
    // table in `llvm::facts`.
    assert!(
        found.contains(
            "define internal fastcc noundef i64 @f.read_pair(\
             ptr noundef noalias readonly nonnull dereferenceable(16) %v0, \
             i64 noundef %v1) mustprogress willreturn nounwind {"
        ),
        "{found}"
    );
    // A parameter with one fact carries that one and nothing else.
    assert!(
        found.contains("@f.at(ptr noundef nonnull %v0, i64 noundef %v1) nounwind {"),
        "{found}"
    );
    // A result that is never null says so after its `noundef`.
    assert!(
        found.contains(
            "define internal fastcc noundef nonnull ptr @f.same(ptr noundef nonnull %v0) \
             mustprogress willreturn nounwind {"
        ),
        "{found}"
    );
    // `%ret` comes first, with the facts of the construction; the facts of a
    // proof stand on the parameters after it.
    assert!(
        found.contains(
            "define internal tailcc void @f.walk(ptr noundef nonnull noalias %ret, \
             ptr noundef noalias nonnull dereferenceable(16) %v0, i64 noundef %v1) nounwind {"
        ),
        "{found}"
    );
    // A power of two is an assume at the entry, in the form LLVM reads one.
    assert!(
        found.contains(
            "@f.mask(i64 noundef %v0, i64 noundef %v1) nounwind {\nb0:\n  \
             %t.0 = call i64 @llvm.ctpop.i64(i64 %v1)\n  \
             %t.1 = icmp eq i64 %t.0, 1\n  \
             call void @llvm.assume(i1 %t.1)\n"
        ),
        "{found}"
    );
    assert!(
        found.contains("declare void @llvm.assume(i1 noundef)"),
        "{found}"
    );
    // A call site carries no fact: every function is `internal`, so LLVM reads
    // the callee.
    assert!(
        found.contains("call tailcc void @f.walk(ptr noundef %t."),
        "{found}"
    );
    assert!(
        !found.contains("call fastcc noundef i64 @f.read_pair(ptr noundef noalias"),
        "{found}"
    );
}

#[test]
fn without_the_facts_the_same_program_carries_none_of_them() {
    let found = ir("every_fact", EVERY_FACT, Target::Arm64Apple, false);
    lus_testkit::snapshot(&snapshots().join("every_fact_no_facts.ll"), &found);
    no_attributes_holds("every_fact", &found);
    // The two `%ret` parameters keep the facts of the construction, and
    // nothing else on any line is one of these words.
    assert_eq!(found.matches("noalias").count(), 2, "{found}");
    assert_eq!(found.matches("nonnull").count(), 2, "{found}");
    assert!(
        found.contains(
            "define internal tailcc void @f.walk(ptr noundef nonnull noalias %ret, \
                        ptr noundef %v0, i64 noundef %v1) nounwind {"
        ),
        "{found}"
    );
    // What is left of the ruled-out constructor and of the end a proof gave is
    // a trap.
    assert!(found.contains("call void @llvm.trap()"), "{found}");
    assert!(
        found.contains("define internal fastcc noundef ptr @f.same(ptr noundef %v0) nounwind {"),
        "{found}"
    );
}

#[test]
fn no_attributes_takes_every_fact_of_every_program_away() {
    // This is the definition of `--no-attributes`: the whole folder of test
    // programs, emitted with the facts off, for both targets.
    let mut seen = 0;
    for path in rir::programs() {
        let name = rir::name_of(&path);
        let program = checked(&name, &lus_testkit::read_text(&path));
        for target in [Target::Arm64Apple, Target::X8664Linux] {
            match emit(&program, target, EmitOptions { facts: false }) {
                Ok(found) => {
                    no_attributes_holds(&name, &found);
                    seen += 1;
                }
                Err(error) => panic!("`{name}` has no LLVM IR: {error}"),
            }
        }
    }
    assert!(seen >= 30, "only {seen} programs came out");
}

#[test]
fn the_facts_a_program_carries_are_there_when_they_are_on() {
    // The test above would hold of a program with no fact at all. This one
    // says that the program `facts.rir` really carries them.
    let name = "facts";
    let text = rir::text_of("facts");
    let found = ir(name, &text, Target::Arm64Apple, true);
    assert!(
        found.contains("ptr noundef noalias readonly nonnull dereferenceable(16) %v0"),
        "{found}"
    );
    assert!(
        found.contains(") mustprogress willreturn nounwind"),
        "{found}"
    );
    assert!(
        found.contains("@f.put(ptr noundef noalias %v0, i64 noundef %v1) nounwind"),
        "{found}"
    );
    assert!(found.contains("nuw"), "{found}");
    assert!(found.contains("getelementptr inbounds i8, ptr"), "{found}");
    assert!(
        found.contains(
            "call void @llvm.assume(i1 true) [ \"nonnull\"(ptr %v1), \"dereferenceable\"(ptr %v1, i64 16) ]"
        ),
        "{found}"
    );
    assert!(found.contains("@llvm.ctpop.i64(i64 2)"), "{found}");
}

#[test]
#[should_panic(expected = "assume")]
fn the_definition_of_no_attributes_catches_a_program_that_carries_facts() {
    // The same program with the facts on has to fail the walk, or the walk
    // says nothing at all. Its first fact is the declaration of the
    // `llvm.assume` its `assume`s call.
    let text = rir::text_of("facts");
    let found = ir("facts", &text, Target::Arm64Apple, true);
    no_attributes_holds("facts", &found);
}

/// A place a proof says control never gets to, and nothing else.
const NOWHERE: &str = r#"
function nowhere() -> (i64) {
b0():
    unreachable
}

function start() -> () {
b0():
    return
}

main = start
"#;

#[test]
#[should_panic(expected = "an unreachable no trap comes before")]
fn the_definition_of_no_attributes_catches_an_unreachable_with_no_trap() {
    let found = ir("nowhere", NOWHERE, Target::Arm64Apple, true);
    no_attributes_holds("nowhere", &found);
}

#[test]
fn an_unreachable_a_trap_comes_before_is_what_no_attributes_leaves() {
    let found = ir("nowhere", NOWHERE, Target::Arm64Apple, false);
    no_attributes_holds("nowhere", &found);
    assert!(found.contains("call void @llvm.trap()"), "{found}");
}

// What `--no-attributes` means, as a test.

/// The attributes no program carries when the facts are off. `noalias` and
/// `nonnull` stand on `%ret` alone, which [`no_attributes_holds`] tells apart
/// by the name of the parameter they are on.
const FORBIDDEN: [&str; 8] = [
    "assume",
    "noalias",
    "readonly",
    "nonnull",
    "dereferenceable",
    "willreturn",
    "mustprogress",
    "nuw",
];

/// Checks that a module emitted with the facts off carries nothing a proof
/// gave.
///
/// The exceptions are of the construction and not of a proof: the `%ret`
/// parameter of a function that writes its results to an address is `nonnull
/// noalias` always, and the `getelementptr` on `%ret` and on the landing
/// `alloca` of a call into such a function is `inbounds` always.
fn no_attributes_holds(name: &str, ir: &str) {
    let allocas: BTreeSet<&str> = ir.lines().filter_map(alloca_name).collect();
    let mut before = "";
    for (number, line) in ir.lines().enumerate() {
        let at = |what: &str| format!("`{name}` line {}: {what}\n{line}", number + 1);
        match define_parts(line) {
            Some((head, params, tail)) => {
                for part in [head, tail] {
                    for word in FORBIDDEN {
                        assert!(!words_of(part).contains(&word), "{}", at(word));
                    }
                }
                for param in params.split(", ") {
                    // A function may take nothing at all.
                    if param.trim().is_empty() {
                        continue;
                    }
                    let Some(bound) = param.split_whitespace().next_back() else {
                        panic!("{}", at("a parameter with no name"));
                    };
                    let allowed: &[&str] = if bound == "%ret" {
                        &["nonnull", "noalias"]
                    } else {
                        &[]
                    };
                    for word in FORBIDDEN {
                        if allowed.contains(&word) {
                            continue;
                        }
                        assert!(!words_of(param).contains(&word), "{}", at(word));
                    }
                    if bound == "%ret" {
                        // The one exception has to be there, or the line above
                        // would let a real `noalias` through.
                        assert!(
                            param == "ptr noundef nonnull noalias %ret",
                            "{}",
                            at("the address of the results is not the one of the construction")
                        );
                    }
                }
            }
            None => {
                for word in FORBIDDEN {
                    assert!(!words_of(line).contains(&word), "{}", at(word));
                }
            }
        }
        if words_of(line).contains(&"inbounds") {
            let base = gep_base(line).unwrap_or("");
            assert!(
                base == "%ret" || allocas.contains(base),
                "{}",
                at("an inbounds a proof gave")
            );
        }
        if line.trim() == "unreachable" {
            assert_eq!(
                before.trim(),
                "call void @llvm.trap()",
                "{}",
                at("an unreachable no trap comes before")
            );
        }
        before = line;
    }
}

/// The head, the parameters and the tail of a `define` line, or nothing when
/// the line is not one.
fn define_parts(line: &str) -> Option<(&str, &str, &str)> {
    if !line.starts_with("define ") {
        return None;
    }
    let open = line.find('(')?;
    let close = line.rfind(')')?;
    let head = line.get(..open)?;
    let params = line.get(open + 1..close)?;
    let tail = line.get(close + 1..)?;
    Some((head, params, tail))
}

/// The words of a line: everything a name of LLVM can be made of, cut at every
/// other character. So `dereferenceable(16)` holds the word
/// `dereferenceable`, and `nounwind` holds no word `nuw`.
fn words_of(line: &str) -> Vec<&str> {
    line.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .filter(|word| !word.is_empty())
        .collect()
}

/// The name an `alloca` binds, or nothing when the line is not one.
fn alloca_name(line: &str) -> Option<&str> {
    let (name, rest) = line.trim().split_once(" = ")?;
    if rest.starts_with("alloca ") {
        Some(name)
    } else {
        None
    }
}

/// What a `getelementptr` walks from.
fn gep_base(line: &str) -> Option<&str> {
    let at = line.find(", ptr ")?;
    let rest = line.get(at + ", ptr ".len()..)?;
    Some(rest.split(',').next()?.trim())
}

// The programs the emitter refuses.

/// A program of one function that takes `params`, carries `facts` and gives
/// nothing back. It is built by hand, because the reader and the verifier both
/// refuse what these tests are about.
fn one_function(params: Vec<Ty>, facts: FunctionFacts) -> Program {
    let mut program = Program::new();
    program.variants.push(VariantDef {
        name: "OptionI64".to_string(),
        ctors: vec![
            CtorDef {
                name: "some".to_string(),
                fields: vec![Ty::I64],
                memory: None,
            },
            CtorDef {
                name: "none".to_string(),
                fields: Vec::new(),
                memory: None,
            },
        ],
        untagged: false,
        tagged: None,
    });
    let params = params
        .into_iter()
        .enumerate()
        .map(|(index, ty)| (ValueId::new(u32::try_from(index).unwrap_or(u32::MAX)), ty))
        .collect();
    program.functions.push(Function {
        name: "reads".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params,
            insts: Vec::new(),
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts,
    });
    program
}

/// Every fact a parameter can carry.
fn every_parameter_fact() -> ParamFacts {
    ParamFacts {
        noalias: true,
        readonly: true,
        nonnull: true,
        dereferenceable: 16,
        power_of_two: false,
    }
}

/// What the emitter says about a program, or the test fails because it came
/// out as text. The answer has to be the same with the facts on and off: a
/// program `--no-attributes` builds and the other does not would be no
/// differential test at all.
fn broken_place(program: &Program) -> String {
    let mut answers = Vec::new();
    for facts in [true, false] {
        match emit(program, Target::Arm64Apple, EmitOptions { facts }) {
            Err(EmitError::Broken(where_)) => answers.push(where_),
            other => panic!("this program is not broken with facts {facts}: {other:?}"),
        }
    }
    let [with, without] = answers.as_slice() else {
        panic!("two answers were asked for");
    };
    assert_eq!(with, without, "the two ways of emitting disagree");
    with.clone()
}

#[test]
fn a_fact_on_a_parameter_that_is_not_an_address_is_broken() {
    for ty in [Ty::I64, Ty::Code] {
        let program = one_function(
            vec![ty],
            FunctionFacts {
                total: false,
                params: vec![every_parameter_fact()],
                nonnull_result: false,
                ..FunctionFacts::default()
            },
        );
        let where_ = broken_place(&program);
        assert!(
            where_.contains("reads") && where_.contains("only an address may carry"),
            "{ty:?}: {where_}"
        );
    }
}

#[test]
fn a_power_of_two_that_is_no_integer_is_broken() {
    let program = one_function(
        vec![Ty::Ptr],
        FunctionFacts {
            total: false,
            params: vec![ParamFacts {
                power_of_two: true,
                ..ParamFacts::default()
            }],
            nonnull_result: false,
            ..FunctionFacts::default()
        },
    );
    let where_ = broken_place(&program);
    assert!(where_.contains("only an integer may be"), "{where_}");
}

#[test]
fn a_result_said_to_be_never_null_that_is_no_one_address_is_broken() {
    let mut program = one_function(Vec::new(), FunctionFacts::default());
    if let Some(function) = program.functions.first_mut() {
        function.facts.nonnull_result = true;
    }
    let where_ = broken_place(&program);
    assert!(where_.contains("gives back no one address"), "{where_}");
}

#[test]
fn a_fact_on_a_variant_with_fields_is_broken() {
    // A parameter that is a variant with fields is several LLVM parameters,
    // and a fact of the RIR belongs to a parameter and not to a scalar.
    let program = one_function(
        vec![Ty::Variant(VariantId::new(0))],
        FunctionFacts {
            total: false,
            params: vec![ParamFacts {
                noalias: true,
                ..ParamFacts::default()
            }],
            nonnull_result: false,
            ..FunctionFacts::default()
        },
    );
    let where_ = broken_place(&program);
    assert!(where_.contains("several LLVM parameters"), "{where_}");
}

#[test]
fn facts_that_are_not_one_for_each_parameter_are_broken() {
    let program = one_function(
        vec![Ty::Ptr, Ty::Ptr],
        FunctionFacts {
            total: false,
            params: vec![every_parameter_fact()],
            nonnull_result: false,
            ..FunctionFacts::default()
        },
    );
    let where_ = broken_place(&program);
    assert!(where_.contains("2 parameters"), "{where_}");
}

#[test]
fn a_parameter_whose_facts_are_all_off_is_no_fact_at_all() {
    // A variant with fields may stand among the parameters of a function that
    // carries facts, as long as its own are off. Its tag is defined, and the
    // slot of the word is not, since one constructor leaves it alone
    // (`lang.md` 5).
    let program = one_function(
        vec![Ty::Ptr, Ty::Variant(VariantId::new(0))],
        FunctionFacts {
            total: true,
            params: vec![every_parameter_fact(), ParamFacts::default()],
            nonnull_result: false,
            ..FunctionFacts::default()
        },
    );
    let found = emit(&program, Target::Arm64Apple, EmitOptions { facts: true });
    let Ok(text) = found else {
        panic!("this program does not come out: {found:?}");
    };
    assert!(
        text.contains(
            "define internal fastcc void @f.reads(\
             ptr noundef noalias readonly nonnull dereferenceable(16) %v0, \
             i64 noundef %v1.0, i64 %v1.1) mustprogress willreturn nounwind {"
        ),
        "{text}"
    );
}

// The real `clang`.

/// The C compiler: `$LUS_CLANG`, else `clang` on the path. A missing one is a
/// failure of the test and never a skip.
fn clang() -> String {
    match std::env::var("LUS_CLANG") {
        Ok(found) if !found.is_empty() => found,
        _ => "clang".to_string(),
    }
}

/// A folder of this test's own, under the temporary directory of the build.
fn temporary(name: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    if let Err(error) = fs::create_dir_all(&folder) {
        panic!("cannot make {}: {error}", folder.display());
    }
    folder
}

/// Compiles one file of LLVM IR to an object, or the test fails with what
/// `clang` said.
fn compiles(path: &Path, extra: &[&str], object: &Path) {
    let clang = clang();
    let found = Command::new(&clang)
        .args(["-x", "ir", "-Wno-override-module", "-c", "-o"])
        .arg(object)
        .args(extra)
        .arg(path)
        .output();
    let found = match found {
        Ok(found) => found,
        Err(error) => panic!(
            "cannot run `{clang}`: {error}. The test needs clang: name it in \
             $LUS_CLANG or put it on the path."
        ),
    };
    assert!(
        found.status.success(),
        "`{clang}` does not read {}:\n{}",
        path.display(),
        String::from_utf8_lossy(&found.stderr)
    );
}

#[test]
fn clang_reads_both_snapshots_for_both_targets() {
    // This is what says that LLVM 21 takes `mustprogress` and `willreturn`
    // where they are written and `dereferenceable(n)` on a parameter.
    let folder = temporary("facts");
    for name in ["every_fact", "every_fact_no_facts"] {
        let path = snapshots().join(format!("{name}.ll"));
        assert!(path.is_file(), "{} is missing", path.display());
        compiles(&path, &[], &folder.join(format!("{name}.host.o")));
        compiles(
            &path,
            &["-target", "x86_64-unknown-linux-gnu"],
            &folder.join(format!("{name}.linux.o")),
        );
    }
}

#[test]
fn the_program_that_carries_facts_compiles_for_both_targets() {
    let folder = temporary("facts_program");
    let text = rir::text_of("facts");
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        for facts in [true, false] {
            let found = ir("facts", &text, target, facts);
            let marks = if facts { "facts" } else { "no_facts" };
            let path = folder.join(format!("facts.{}.{marks}.ll", target.triple()));
            if let Err(error) = fs::write(&path, &found) {
                panic!("cannot write {}: {error}", path.display());
            }
            let mut extra = Vec::new();
            if target == Target::X8664Linux {
                extra.extend(["-target", "x86_64-unknown-linux-gnu"]);
            }
            compiles(
                &path,
                &extra,
                &folder.join(format!("facts.{}.{marks}.o", target.triple())),
            );
        }
    }
}

/// Two functions whose definitions carry attributes, the second calling the
/// first.
const MARKED: &str = "function hot() -> () total inline {\nb0():\n    return\n}\n\
                      function rare() -> () noinline cold {\nb0():\n    call hot()\n    return\n}\n";

#[test]
fn the_attributes_of_the_source_stay_without_the_facts_and_clang_reads_them() {
    // They are no fact a proof gave, so `--no-attributes` keeps them
    // (`lang.md` 5).
    let folder = temporary("marked");
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        for facts in [true, false] {
            let found = ir("marked", MARKED, target, facts);
            let total = if facts {
                " mustprogress willreturn"
            } else {
                ""
            };
            assert!(
                found.contains(&format!("@f.hot(){total} alwaysinline nounwind {{")),
                "{found}"
            );
            assert!(
                found.contains("@f.rare() noinline cold nounwind {"),
                "{found}"
            );
            let marks = if facts { "facts" } else { "no_facts" };
            let path = folder.join(format!("marked.{}.{marks}.ll", target.triple()));
            if let Err(error) = fs::write(&path, &found) {
                panic!("cannot write {}: {error}", path.display());
            }
            let mut extra = Vec::new();
            if target == Target::X8664Linux {
                extra.extend(["-target", "x86_64-unknown-linux-gnu"]);
            }
            compiles(
                &path,
                &extra,
                &folder.join(format!("marked.{}.{marks}.o", target.triple())),
            );
        }
    }
}

#[test]
fn the_entry_point_of_c_carries_no_fact() {
    // `@main` is not a function of the RIR, so nothing a proof gave stands on
    // it whatever the facts say.
    let mut program = one_function(vec![], FunctionFacts::default());
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: Vec::new(),
            insts: vec![Inst {
                results: Vec::new(),
                op: Op::Call {
                    func: FuncId::new(0),
                    args: Vec::new(),
                },
            }],
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    program.main = Some(FuncId::new(1));
    for facts in [true, false] {
        let found = emit(&program, Target::Arm64Apple, EmitOptions { facts });
        let Ok(text) = found else {
            panic!("this program does not come out: {found:?}");
        };
        assert!(
            text.contains("define noundef i32 @main() nounwind {"),
            "{text}"
        );
    }
}
