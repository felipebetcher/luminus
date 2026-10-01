//! The lowering of whole programs (`lang.md` 5): each program under
//! `compiler/tests/build/` is checked as `lus check` does, lowered, verified,
//! compared with the text form beside it, and run by the interpreter, which
//! has to print what its `.expected` says and end with its status.
//!
//! The text form is `NAME.rir`, which the test of the command records from
//! `lus dump rir` (`lus_cli/tests/build.rs`, with `LUS_BLESS=1`). This file
//! only reads it: one writer, so the two never race to record it.

use std::collections::BTreeMap;
use std::path::PathBuf;

use lus_backend::layout::Target;
use lus_backend::llvm::{EmitOptions, emit};
use lus_backend::lower::{LowerError, lower, lower_roots};
use lus_backend::rir::interp::{InterpError, Steps, Strict, Value as RunValue, run, run_function};
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{End, FuncId, Function, Lay, Op, Program, Ty};
use lus_core::check::CheckInfo;
use lus_core::eval::Cx;
use lus_core::ids::{Class, CtorId, GlobalId, Ix, LetId, Mark, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{
    Binder, BranchData, DecidedData, FixData, FixKind, LetData, MatchData, Range, Term, Unfold,
};
use lus_core::term::{LendKind, Place};
use lus_core::term::{PiClass, SortClass, Written};
use lus_core::testing::{Arm, Builder, Memory};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The programs that cannot be lowered yet, each with the code the lowering
/// gives for it. The test asserts this list is exact.
const WAITS: &[(&str, u16)] = &[];

/// Where the programs are.
fn cases_dir() -> PathBuf {
    repo_root().join("compiler").join("tests").join("build")
}

/// The name of every program, in order.
fn cases() -> Vec<String> {
    let mut found: Vec<String> = std::fs::read_dir(cases_dir())
        .map(|entries| {
            entries
                .filter_map(Result::ok)
                .filter(|entry| entry.path().join("main.lus").is_file())
                .map(|entry| entry.file_name().to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    found.sort();
    found
}

/// Checks the program of a case and lowers it for `Arm64Apple`.
fn lower_case(name: &str) -> Result<Program, Vec<LowerError>> {
    let name = name.to_string();
    with_big_stack(move || {
        let root = repo_root();
        let std = root.join("std").to_string_lossy().into_owned();
        // A program of the suite may import a whole program of `examples/`,
        // as `binary_search` imports the search.
        let examples = root.join("examples").to_string_lossy().into_owned();
        let path = cases_dir()
            .join(&name)
            .join("main.lus")
            .to_string_lossy()
            .into_owned();
        let mut session = load(
            &DiskFiles,
            &[("std".to_string(), std), ("examples".to_string(), examples)],
            &[path],
        );
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{name}: {:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let errors = passes::run(&mut run);
        assert!(
            run.diagnostics().is_empty(),
            "{name}: {:?}",
            run.diagnostics()
        );
        assert!(errors.is_empty(), "{name}: {errors:?}");
        let texts = run.ctx().name_texts().to_vec();
        let count = run.ctx().cx().signature().global_count() as usize;
        let mut qualified = vec![String::new(); count];
        for declared in run.declared() {
            let module = session.name_of(declared.module).to_string();
            for index in declared.globals.0..declared.globals.1 {
                let bare = run
                    .ctx()
                    .cx()
                    .signature()
                    .global(GlobalId::new(index))
                    .and_then(|decl| texts.get(decl.name.0 as usize).cloned())
                    .unwrap_or_default();
                if let Some(slot) = qualified.get_mut(index as usize) {
                    *slot = format!("{module}.{bare}");
                }
            }
        }
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| run.ctx().text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let [main] = mains.as_slice() else {
            panic!("{name}: definitions named main: {mains:?}");
        };
        let main = *main;
        let info = run.check_info().clone();
        let (cx, levels) = run.ctx_mut().core_mut();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        let global_name = move |id: GlobalId| {
            qualified
                .get(id.index() as usize)
                .cloned()
                .unwrap_or_default()
        };
        lower(
            cx,
            levels,
            &info,
            &names,
            &global_name,
            main,
            Target::Arm64Apple,
        )
    })
}

/// What a run printed and how it ended, as a `.expected` file writes it.
fn outcome_text(program: &Program) -> String {
    match run(program, Target::Arm64Apple, Steps::DEFAULT) {
        Ok(outcome) => format!(
            "{}exit {}\n",
            String::from_utf8_lossy(&outcome.output),
            outcome.exit
        ),
        Err(error) => format!("the interpreter stopped: {error}\n"),
    }
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn every_program_lowers_verifies_and_runs_as_expected() {
    let mut waiting: Vec<(String, u16)> = Vec::new();
    let mut failures: Vec<String> = Vec::new();
    for name in cases() {
        let program = match lower_case(&name) {
            Ok(program) => program,
            Err(errors) => {
                let code = errors.first().map_or(0, LowerError::code);
                waiting.push((name.clone(), code));
                if !WAITS.iter().any(|(wait, _)| *wait == name) {
                    failures.push(format!("{name}: {errors:?}"));
                }
                continue;
            }
        };
        if let Err(errors) = verify(&program) {
            let text: Vec<String> = errors
                .iter()
                .map(|error| error.describe(&program))
                .collect();
            failures.push(format!("{name} does not verify: {text:#?}"));
            continue;
        }
        let text = print_program(&program);
        if let Err(message) = same_as_recorded(&name, &text) {
            failures.push(message);
        }
        let expected = std::fs::read_to_string(cases_dir().join(format!("{name}.expected")))
            .unwrap_or_default();
        let got = outcome_text(&program);
        if got != expected {
            failures.push(format!(
                "{name} printed\n{got}and not\n{expected}\nthe program:\n{text}"
            ));
        }
    }
    let wanted: Vec<(String, u16)> = WAITS
        .iter()
        .map(|(name, code)| (name.to_string(), *code))
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    assert_eq!(
        waiting, wanted,
        "the list of programs that wait is not exact"
    );
}

/// Compares the text form of a program with its `.rir`, and says where they
/// part when they do. The file is never written here.
fn same_as_recorded(name: &str, text: &str) -> Result<(), String> {
    let path = cases_dir().join(format!("{name}.rir"));
    let Ok(recorded) = std::fs::read_to_string(&path) else {
        return Err(format!(
            "{name}.rir is missing: record it with `LUS_BLESS=1 cargo test -p lus_cli --test build`"
        ));
    };
    if recorded == text {
        return Ok(());
    }
    let mut message = format!("{name}.rir differs from the program the lowering gives:\n");
    let recorded_lines: Vec<&str> = recorded.lines().collect();
    let lines: Vec<&str> = text.lines().collect();
    let first = recorded_lines
        .iter()
        .zip(lines.iter())
        .position(|(old, new)| old != new)
        .unwrap_or(recorded_lines.len().min(lines.len()));
    let end = first + 5;
    for (at, line) in recorded_lines.iter().enumerate().take(end).skip(first) {
        message.push_str(&format!("- {:>4} {line}\n", at + 1));
    }
    for (at, line) in lines.iter().enumerate().take(end).skip(first) {
        message.push_str(&format!("+ {:>4} {line}\n", at + 1));
    }
    Err(message)
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_local_function_bound_as_a_value_calls_itself_with_a_jump() {
    let Ok(program) = lower_case("a_local_function_bound_as_a_value") else {
        panic!("a_local_function_bound_as_a_value does not lower");
    };
    // The function has a cycle of its own, its self call is a tail call, and
    // the address `main` calls through is a function with no cycle.
    let count = function(&program, "main_dmain_dlambda_d0");
    assert!(count.cycle.is_some());
    let own = function_index(&program, "main_dmain_dlambda_d0");
    assert!(count.blocks.iter().any(|block| matches!(
        &block.end,
        End::TailCall { func, .. } if func.index() == own
    )));
    let address = function(&program, "main_dmain_dlambda_d0_dcode");
    assert_eq!(address.cycle, None);
    let text = std::fs::read_to_string(cases_dir().join("a_local_function_bound_as_a_value.rir"))
        .unwrap_or_default();
    assert!(text.contains("tailcall main_dmain_dlambda_d0("), "{text}");
    // Ten million turns in the interpreter, whose frames are bounded.
    assert_eq!(ran(&program), ("zero\n".to_string(), 0));
}

#[test]
fn hello_and_binary_search_are_among_the_programs() {
    let found = cases();
    for name in ["hello", "binary_search"] {
        assert!(found.iter().any(|case| case == name), "{name}");
    }
    assert!(found.len() >= 14, "{found:?}");
}

/// Every instruction of every function of a program.
fn ops(program: &Program) -> Vec<Op> {
    program
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.insts.iter())
        .map(|inst| inst.op.clone())
        .collect()
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_program_of_the_suite_counts_its_functions_by_name() {
    let Ok(program) = lower_case("a_generic_at_two_types") else {
        panic!("a_generic_at_two_types does not lower");
    };
    let names: BTreeMap<&str, usize> = program
        .functions
        .iter()
        .enumerate()
        .map(|(index, function)| (function.name.as_str(), index))
        .collect();
    // One function for each type `identity` is used at (`lang.md` 5).
    let identities = names
        .keys()
        .filter(|name| name.contains("identity"))
        .count();
    assert_eq!(identities, 2, "{names:?}");
    assert!(!ops(&program).is_empty());
}

// ---- core terms written by hand ------------------------------------------------
//
// Each test below elaborates the library with a module of its own beside it,
// then writes definitions of the core by hand on top of it and lowers the
// `main` among them. The library gives `u64`, `World`, `Dec` and the externs;
// the terms are the ones the lowering reads, whatever the elaborator makes.

/// The name of the module the hand-written tests add beside the library.
const HAND: &str = "hand";

/// A record whose erased field stands between two runtime ones, and an
/// extern of the name of the library's `puts` with other C types.
const HAND_SOURCE: &str = "\
import effects (Str);

pub Rec = type Rec {
    rec(* a: u64, n: Nat, * c: u64);
};

pub extern puts: function (* text: Str) -> u64;
";

/// The disk with one file that is not on it.
struct WithHand {
    path: String,
}

impl Files for WithHand {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.path {
            return Ok(HAND_SOURCE.to_string());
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

/// The checked library, and what the tests write on top of it.
struct Hand<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    info: CheckInfo,
    texts: Vec<String>,
    qualified: Vec<String>,
}

impl Hand<'_> {
    fn add(&mut self, term: Term) -> TermId {
        self.cx.store_mut().add(term, Origin(1))
    }

    fn global(&self, qualified: &str) -> GlobalId {
        let found: Vec<usize> = self
            .qualified
            .iter()
            .enumerate()
            .filter(|(_, name)| *name == qualified)
            .map(|(index, _)| index)
            .collect();
        let [index] = found.as_slice() else {
            panic!("globals named {qualified}: {found:?}");
        };
        GlobalId::new(*index as u32)
    }

    fn global_term(&mut self, qualified: &str) -> TermId {
        let id = self.global(qualified);
        self.add(Term::Global(id))
    }

    fn former(&self, text: &str) -> TypeConId {
        let signature = self.cx.signature();
        let found: Vec<TypeConId> = (0..signature.type_con_count())
            .map(TypeConId::new)
            .filter(|id| {
                signature.type_con(*id).is_some_and(|decl| {
                    self.texts.get(decl.name.0 as usize).map(String::as_str) == Some(text)
                })
            })
            .collect();
        let [one] = found.as_slice() else {
            panic!("type formers named {text}: {found:?}");
        };
        *one
    }

    fn ctor(&self, former: TypeConId, number: usize) -> CtorId {
        let decl = self.cx.signature().type_con(former).expect("a type former");
        decl.ctors[number]
    }

    fn u64(&mut self) -> TermId {
        let id = self.cx.signature().builtins().u64_type.expect("u64");
        self.add(Term::Global(id))
    }

    fn world(&mut self) -> TermId {
        let id = self.cx.signature().builtins().host.expect("World");
        self.add(Term::Global(id))
    }

    fn var(&mut self, ix: u32) -> TermId {
        self.add(Term::Var(Ix(ix)))
    }

    fn lit(&mut self, value: u64) -> TermId {
        self.add(Term::U64(value))
    }

    fn app(&mut self, head: TermId, args: &[TermId]) -> TermId {
        let range = self.cx.store_mut().add_terms(args);
        self.add(Term::App(head, range))
    }

    fn call(&mut self, qualified: &str, args: &[TermId]) -> TermId {
        let head = self.global_term(qualified);
        self.app(head, args)
    }

    fn binder(mark: Mark, ty: TermId) -> Binder {
        Binder::new(Name(0), ty, Written::from_mark(mark), false)
    }

    fn pi(&mut self, binders: &[Binder], result: TermId) -> TermId {
        let telescope = self.cx.store_mut().add_telescope(binders);
        self.add(Term::Pi(telescope, result, PiClass::Computed))
    }

    fn lam(&mut self, binders: &[Binder], body: TermId) -> TermId {
        let telescope = self.cx.store_mut().add_telescope(binders);
        self.add(Term::Lam(telescope, body))
    }

    /// A binding, present by the class of its type.
    fn let_in(&mut self, ty: TermId, value: TermId, body: TermId) -> TermId {
        let id: LetId = self.cx.store_mut().add_let(LetData {
            name: Name(0),
            ty,
            written: Written::None,
            twin_of: None,
            value,
            body,
        });
        self.add(Term::Let(id))
    }

    /// Declares a definition with no body yet, so that bodies may name each
    /// other.
    fn declare(&mut self, name: &str, ty: TermId) -> GlobalId {
        let id = self.cx.signature_mut().add_global(GlobalDecl {
            name: Name(0),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        let at = id.index() as usize;
        if self.qualified.len() <= at {
            self.qualified.resize(at + 1, String::new());
        }
        self.qualified[at] = format!("{HAND}.{name}");
        id
    }

    fn set_body(&mut self, id: GlobalId, body: TermId) {
        self.cx
            .signature_mut()
            .set_global_body(id, body)
            .expect("a body set once");
    }

    /// A function type of these binders, each a `u64` at `*`, to `u64`.
    fn words_to_word(&mut self, count: usize) -> TermId {
        let binders: Vec<Binder> = (0..count)
            .map(|_| {
                let word = self.u64();
                Hand::binder(Mark::Many, word)
            })
            .collect();
        let result = self.u64();
        self.pi(&binders, result)
    }

    /// `main = function (1 world: World) -> World { body }`, the body under
    /// `world`: the root the program is lowered from. It is not the type of
    /// `main` (`lang.md` 4.2), so the program is lowered from its root.
    fn main(&mut self, body: TermId) -> GlobalId {
        let world = self.world();
        let world_result = self.world();
        let ty = self.pi(&[Hand::binder(Mark::One, world)], world_result);
        let main = self.declare("main", ty);
        let world = self.world();
        let lam = self.lam(&[Hand::binder(Mark::One, world)], body);
        self.set_body(main, lam);
        main
    }

    fn lower(&mut self, main: GlobalId) -> Result<Program, Vec<LowerError>> {
        let texts = self.texts.clone();
        let qualified = self.qualified.clone();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        let global_name = move |id: GlobalId| {
            qualified
                .get(id.index() as usize)
                .cloned()
                .unwrap_or_default()
        };
        lower(
            self.cx,
            self.levels,
            &self.info,
            &names,
            &global_name,
            main,
            Target::Arm64Apple,
        )
    }
}

/// Runs a test over the checked library with the module of the tests.
fn with_hand(work: impl FnOnce(&mut Hand) + Send) {
    with_big_stack(|| {
        let root = repo_root();
        let library = root.join("std").to_string_lossy().into_owned();
        let path = format!("{library}/{HAND}.lus");
        let files = WithHand { path: path.clone() };
        let mut inputs: Vec<String> = [
            "prelude", "machine", "effects", "memory", "chain", "vec", "ord",
        ]
        .iter()
        .map(|name| format!("{library}/{name}.lus"))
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
        let errors = passes::run(&mut run);
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(errors.is_empty(), "{errors:?}");
        let texts = run.ctx().name_texts().to_vec();
        let count = run.ctx().cx().signature().global_count() as usize;
        let mut qualified = vec![String::new(); count];
        for declared in run.declared() {
            let module = session.name_of(declared.module).to_string();
            for index in declared.globals.0..declared.globals.1 {
                let bare = run
                    .ctx()
                    .cx()
                    .signature()
                    .global(GlobalId::new(index))
                    .and_then(|decl| texts.get(decl.name.0 as usize).cloned())
                    .unwrap_or_default();
                qualified[index as usize] = format!("{module}.{bare}");
            }
        }
        let info = run.check_info().clone();
        let (cx, levels) = run.ctx_mut().core_mut();
        let mut hand = Hand {
            cx,
            levels,
            info,
            texts,
            qualified,
        };
        work(&mut hand);
    });
}

/// The program, or a test that fails with the errors.
fn lowered(result: Result<Program, Vec<LowerError>>) -> Program {
    match result {
        Ok(program) => program,
        Err(errors) => panic!("the lowering refused: {errors:?}"),
    }
}

/// The function whose name starts so.
fn function<'p>(program: &'p Program, name: &str) -> &'p Function {
    program
        .functions
        .iter()
        .find(|function| function.name.starts_with(name))
        .unwrap_or_else(|| {
            let names: Vec<&str> = program.functions.iter().map(|f| f.name.as_str()).collect();
            panic!("no function {name} among {names:?}")
        })
}

/// The number of the function whose name starts so.
fn function_index(program: &Program, name: &str) -> u32 {
    program
        .functions
        .iter()
        .position(|function| function.name.starts_with(name))
        .map(|index| index as u32)
        .unwrap_or_else(|| panic!("no function {name}"))
}

/// The types of the parameters of a function.
fn param_types(function: &Function) -> Vec<Ty> {
    function.blocks[0]
        .params
        .iter()
        .map(|(_, ty)| *ty)
        .collect()
}

/// What a program prints and the status it ends with. A program lowered
/// from its root `hand.main` has no `main`, and its root is run.
fn ran(program: &Program) -> (String, i32) {
    let outcome = match program.main {
        Some(_) => run(program, Target::Arm64Apple, Steps::DEFAULT),
        None => {
            let root = function_index(program, "hand_dmain");
            run_function(
                program,
                Target::Arm64Apple,
                FuncId::new(root),
                &[],
                Steps::DEFAULT,
                Strict::No,
            )
            .map(|(_, outcome)| outcome)
        }
    };
    match outcome {
        Ok(outcome) => (
            String::from_utf8_lossy(&outcome.output).into_owned(),
            outcome.exit,
        ),
        Err(error) => panic!("the interpreter stopped: {error}"),
    }
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_tail_call_in_a_cycle_is_a_tail_call_and_both_functions_carry_the_cycle() {
    with_hand(|hand| {
        // even(world, n) = odd(world, n) and odd(world, n) = even(world, n):
        // one cycle of two definitions, each call in tail position.
        let signature = |hand: &mut Hand| {
            let world = hand.world();
            let word = hand.u64();
            let result = hand.world();
            hand.pi(
                &[
                    Hand::binder(Mark::One, world),
                    Hand::binder(Mark::Many, word),
                ],
                result,
            )
        };
        let even_ty = signature(hand);
        let odd_ty = signature(hand);
        let even = hand.declare("even", even_ty);
        let odd = hand.declare("odd", odd_ty);
        for (from, to) in [(even, odd), (odd, even)] {
            let head = hand.add(Term::Global(to));
            let world = hand.var(1);
            let n = hand.var(0);
            let body = hand.app(head, &[world, n]);
            let world = hand.world();
            let word = hand.u64();
            let lam = hand.lam(
                &[
                    Hand::binder(Mark::One, world),
                    Hand::binder(Mark::Many, word),
                ],
                body,
            );
            hand.set_body(from, lam);
        }
        let head = hand.add(Term::Global(even));
        let world = hand.var(0);
        let five = hand.lit(5);
        let body = hand.app(head, &[world, five]);
        let main = hand.main(body);
        let program = lowered(hand.lower(main));
        let even = function(&program, "hand_deven");
        let odd = function(&program, "hand_dodd");
        assert!(even.cycle.is_some());
        assert_eq!(even.cycle, odd.cycle);
        let odd_id = function_index(&program, "hand_dodd");
        let even_id = function_index(&program, "hand_deven");
        assert!(matches!(
            &even.blocks[0].end,
            End::TailCall { func, args } if func.index() == odd_id && args.len() == 1
        ));
        assert!(matches!(
            &odd.blocks[0].end,
            End::TailCall { func, .. } if func.index() == even_id
        ));
        // `main` is of no cycle, and calls into it with a plain call.
        let main = function(&program, "hand_dmain");
        assert_eq!(main.cycle, None);
        assert!(
            main.blocks[0]
                .insts
                .iter()
                .any(|inst| matches!(inst.op, Op::Call { .. }))
        );
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_loop_with_no_state_is_a_header_block_and_a_jump_to_it() {
    with_hand(|hand| {
        // loop forever() -> World unbounded { forever() }, with no call
        // around it, as a loop of no state is written in the core.
        let telescope = hand.cx.store_mut().add_telescope(&[]);
        let result = hand.world();
        // The body stands under [world, forever]: forever is 0.
        let forever = hand.var(0);
        let body = hand.app(forever, &[]);
        let fix = hand.cx.store_mut().add_fix(FixData {
            name: Name(0),
            kind: FixKind::Loop,
            telescope,
            result,
            body,
            unfold: Unfold::Opaque,
        });
        let body = hand.add(Term::Fix(fix));
        let main = hand.main(body);
        let program = lowered(hand.lower(main));
        let main = function(&program, "hand_dmain");
        assert_eq!(main.blocks.len(), 2);
        let (entry, header) = (&main.blocks[0], &main.blocks[1]);
        assert!(header.params.is_empty());
        assert!(matches!(&entry.end, End::Jump { to, args } if to.index() == 1 && args.is_empty()));
        assert!(
            matches!(&header.end, End::Jump { to, args } if to.index() == 1 && args.is_empty())
        );
        assert!(matches!(
            run(&program, Target::Arm64Apple, Steps(1000)),
            Err(InterpError::OutOfSteps)
        ));
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_loop_with_two_states_is_a_header_block_and_a_jump() {
    with_hand(|hand| {
        // loop spin(* a: u64 = 1, * b: u64 = 2) -> World unbounded { spin(b, a) }
        let word = hand.u64();
        let other = hand.u64();
        let binders = [
            Hand::binder(Mark::Many, word),
            Hand::binder(Mark::Many, other),
        ];
        let telescope = hand.cx.store_mut().add_telescope(&binders);
        let result = hand.world();
        // The body stands under [a, b, spin]: spin is 0, b is 1, a is 2.
        let spin = hand.var(0);
        let b = hand.var(1);
        let a = hand.var(2);
        let body = hand.app(spin, &[b, a]);
        let fix = hand.cx.store_mut().add_fix(FixData {
            name: Name(0),
            kind: FixKind::Loop,
            telescope,
            result,
            body,
            unfold: Unfold::Opaque,
        });
        let head = hand.add(Term::Fix(fix));
        let one = hand.lit(1);
        let two = hand.lit(2);
        let body = hand.app(head, &[one, two]);
        let main = hand.main(body);
        let program = lowered(hand.lower(main));
        let main = function(&program, "hand_dmain");
        assert_eq!(main.blocks.len(), 2);
        let entry = &main.blocks[0];
        let header = &main.blocks[1];
        let types: Vec<Ty> = header.params.iter().map(|(_, ty)| *ty).collect();
        assert_eq!(types, vec![Ty::I64, Ty::I64]);
        assert!(matches!(&entry.end, End::Jump { args, .. } if args.len() == 2));
        // The back edge swaps the two states.
        let (a, b) = (header.params[0].0, header.params[1].0);
        assert!(matches!(
            &header.end,
            End::Jump { to, args } if to.index() == 1 && *args == vec![b, a]
        ));
    });
}

/// `match lt_u64(1, 2) { yes(_) => puts(world, "yes"), no(_) => puts(world,
/// "no") }`, with the world at index `world` where the match stands.
fn match_on_dec(hand: &mut Hand, world: u32) -> TermId {
    let one = hand.lit(1);
    let two = hand.lit(2);
    let scrutinee = hand.call("machine.lt_u64", &[one, two]);
    let dec = hand.former("Dec");
    let motive = hand.world();
    let mut branches = Vec::new();
    for (number, text) in [(0, "yes"), (1, "no")] {
        // Under the one field of the branch, the world is one further out.
        let world = hand.var(world + 1);
        let bytes = hand.cx.store_mut().add_str(text.as_bytes());
        let text = hand.add(Term::Str(bytes));
        let body = hand.call("effects.puts", &[world, text]);
        let hypotheses = hand.cx.store_mut().add_telescope(&[]);
        branches.push(BranchData {
            ctor: Some(hand.ctor(dec, number)),
            names: Range::empty(),
            hypotheses,
            body,
        });
    }
    let branches = hand.cx.store_mut().add_branches(&branches);
    let id = hand.cx.store_mut().add_match(MatchData {
        scrutinee,
        type_con: Some(dec),
        motive_name: Name(0),
        motive,
        branches,
        default: None,
    });
    hand.add(Term::Match(id))
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_match_in_tail_position_returns_from_each_branch_and_has_no_join() {
    with_hand(|hand| {
        let body = match_on_dec(hand, 0);
        let main = hand.main(body);
        let program = lowered(hand.lower(main));
        let main = function(&program, "hand_dmain");
        assert_eq!(main.blocks.len(), 3);
        assert!(matches!(main.blocks[0].end, End::Switch { .. }));
        for block in &main.blocks[1..] {
            assert!(matches!(block.end, End::Return(_)), "{:?}", block.end);
        }
        assert_eq!(ran(&program), ("yes\n".to_string(), 0));
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_match_out_of_tail_position_meets_in_a_join_block() {
    with_hand(|hand| {
        // world = match ...; world
        let world_ty = hand.world();
        let value = match_on_dec(hand, 0);
        let rest = hand.var(0);
        let body = hand.let_in(world_ty, value, rest);
        let main = hand.main(body);
        let program = lowered(hand.lower(main));
        let main = function(&program, "hand_dmain");
        assert_eq!(main.blocks.len(), 4);
        for block in &main.blocks[1..3] {
            assert!(matches!(&block.end, End::Jump { to, .. } if to.index() == 3));
        }
        assert!(matches!(main.blocks[3].end, End::Return(_)));
        assert_eq!(ran(&program), ("yes\n".to_string(), 0));
    });
}

/// `apply = function (* x: u64, * f: function (* y: u64) -> u64) -> u64 {
/// f(x) }`.
fn define_apply(hand: &mut Hand) -> GlobalId {
    let word = hand.u64();
    let f = hand.words_to_word(1);
    let result = hand.u64();
    let ty = hand.pi(
        &[Hand::binder(Mark::Many, word), Hand::binder(Mark::Many, f)],
        result,
    );
    let apply = hand.declare("apply", ty);
    let f = hand.var(0);
    let x = hand.var(1);
    let body = hand.app(f, &[x]);
    let word = hand.u64();
    let f = hand.words_to_word(1);
    let lam = hand.lam(
        &[Hand::binder(Mark::Many, word), Hand::binder(Mark::Many, f)],
        body,
    );
    hand.set_body(apply, lam);
    apply
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_named_function_passed_as_a_value_is_called_by_its_address() {
    with_hand(|hand| {
        let apply = define_apply(hand);
        // same = function (* y: u64) -> u64 { y }; exit(world, apply(9, same))
        let ty = hand.words_to_word(1);
        let same = hand.declare("same", ty);
        let y = hand.var(0);
        let word = hand.u64();
        let lam = hand.lam(&[Hand::binder(Mark::Many, word)], y);
        hand.set_body(same, lam);
        let head = hand.add(Term::Global(apply));
        let nine = hand.lit(9);
        let value = hand.add(Term::Global(same));
        let call = hand.app(head, &[nine, value]);
        let world = hand.var(0);
        let body = hand.call("effects.exit", &[world, call]);
        let main = hand.main(body);
        let program = lowered(hand.lower(main));
        let apply = function(&program, "hand_dapply");
        assert_eq!(param_types(apply), vec![Ty::I64, Ty::Code]);
        assert!(apply.blocks[0].insts.iter().any(|inst| matches!(
            &inst.op,
            Op::CallCode { params, results, .. }
                if *params == vec![Ty::I64] && *results == vec![Ty::I64]
        )));
        assert_eq!(ran(&program), (String::new(), 9));
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_field_of_a_record_in_memory_is_counted_among_the_fields_that_exist() {
    with_hand(|hand| {
        // p: Ptr(Rec) = null(Rec); q: Ptr(u64) = p.c; world. The erased `n`
        // stands between `a` and `c`, so `c` is field 1 of the struct.
        let rec = hand.former("Rec");
        let rec_ty = hand.add(Term::TypeCon(rec));
        let ptr_rec = hand.call("memory.Ptr", &[rec_ty]);
        let rec_ty = hand.add(Term::TypeCon(rec));
        let null = hand.call("memory.null", &[rec_ty]);
        let word = hand.u64();
        let ptr_word = hand.call("memory.Ptr", &[word]);
        let p = hand.var(0);
        let field = hand.add(Term::Proj(p, 2, Name(0)));
        let world = hand.var(2);
        let inner = hand.let_in(ptr_word, field, world);
        let body = hand.let_in(ptr_rec, null, inner);
        let main = hand.main(body);
        let program = lowered(hand.lower(main));
        let main = function(&program, "hand_dmain");
        let found: Vec<&Op> = main.blocks[0]
            .insts
            .iter()
            .map(|inst| &inst.op)
            .filter(|op| matches!(op, Op::FieldAddr { .. }))
            .collect();
        let [Op::FieldAddr { of, field, .. }] = found.as_slice() else {
            panic!("{found:?}");
        };
        assert_eq!(*field, 1);
        let layout = program.layout(*of).expect("a struct");
        assert_eq!(layout.fields, vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)]);
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_cast_lowers_to_its_argument() {
    with_hand(|hand| {
        // exit(world, cast(Nat, zero, zero, function (x: Nat) { u64 }, 42,
        // refl(Nat, zero)))
        let nat = hand.cx.signature().builtins().nat.expect("Nat");
        let zero = hand.cx.signature().builtins().zero.expect("zero");
        let nat_ty = hand.add(Term::TypeCon(nat));
        let from = hand.add(Term::Ctor(zero));
        let to = hand.add(Term::Ctor(zero));
        let word = hand.u64();
        let nat_binder = hand.add(Term::TypeCon(nat));
        let family = hand.lam(&[Hand::binder(Mark::Erased, nat_binder)], word);
        let value = hand.lit(42);
        let eq = hand.former("Eq");
        let refl = hand.ctor(eq, 0);
        let refl = hand.add(Term::Ctor(refl));
        let nat_arg = hand.add(Term::TypeCon(nat));
        let zero_arg = hand.add(Term::Ctor(zero));
        let proof = hand.app(refl, &[nat_arg, zero_arg]);
        let cast = hand.call("prelude.cast", &[nat_ty, from, to, family, value, proof]);
        let world = hand.var(0);
        let body = hand.call("effects.exit", &[world, cast]);
        let main = hand.main(body);
        let program = lowered(hand.lower(main));
        let cast = function(&program, "prelude_dcast");
        assert_eq!(cast.blocks.len(), 1);
        let [(value, Ty::I64)] = cast.blocks[0].params.as_slice() else {
            panic!("{:?}", cast.blocks[0].params);
        };
        assert!(cast.blocks[0].insts.is_empty());
        assert_eq!(cast.blocks[0].end, End::Return(vec![*value]));
        assert_eq!(ran(&program), (String::new(), 42));
    });
}

/// A definition `function (1 world: World) -> World` whose body binds a
/// decided hole of goal `u64` at runtime.
fn holding_a_hole(hand: &mut Hand, name: &str) -> GlobalId {
    let world = hand.world();
    let result = hand.world();
    let ty = hand.pi(&[Hand::binder(Mark::One, world)], result);
    let id = hand.declare(name, ty);
    let goal = hand.u64();
    let decided = hand.cx.store_mut().add_decided(DecidedData {
        goal,
        hypotheses: Range::empty(),
        certificate: None,
    });
    let hole = hand.add(Term::Decided(decided));
    let world = hand.var(1);
    let word = hand.u64();
    let body = hand.let_in(word, hole, world);
    let world = hand.world();
    let lam = hand.lam(&[Hand::binder(Mark::One, world)], body);
    hand.set_body(id, lam);
    id
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_decided_hole_in_a_runtime_position_is_a_defect_of_the_compiler() {
    with_hand(|hand| {
        let failing = holding_a_hole(hand, "failing");
        let head = hand.add(Term::Global(failing));
        let world = hand.var(0);
        let body = hand.app(head, &[world]);
        let main = hand.main(body);
        let Err(errors) = hand.lower(main) else {
            panic!("a decided hole was lowered");
        };
        let codes: Vec<u16> = errors.iter().map(LowerError::code).collect();
        assert_eq!(codes, vec![9003], "{errors:?}");
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn every_instance_that_fails_gives_its_own_error() {
    with_hand(|hand| {
        let first = holding_a_hole(hand, "first");
        let second = holding_a_hole(hand, "second");
        // world = first(world); second(world)
        let world_ty = hand.world();
        let head = hand.add(Term::Global(first));
        let world = hand.var(0);
        let call = hand.app(head, &[world]);
        let head = hand.add(Term::Global(second));
        let world = hand.var(0);
        let rest = hand.app(head, &[world]);
        let body = hand.let_in(world_ty, call, rest);
        let main = hand.main(body);
        let Err(errors) = hand.lower(main) else {
            panic!("the holes were lowered");
        };
        let codes: Vec<u16> = errors.iter().map(LowerError::code).collect();
        assert_eq!(codes, vec![9003, 9003], "{errors:?}");
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_runtime_binding_of_a_type_that_holds_itself_has_no_layout() {
    with_hand(|hand| {
        // xs: List(u64) = nil(u64); world
        let list = hand.former("List");
        let nil = hand.ctor(list, 0);
        let head = hand.add(Term::TypeCon(list));
        let word = hand.u64();
        let ty = hand.app(head, &[word]);
        let nil = hand.add(Term::Ctor(nil));
        let word = hand.u64();
        let value = hand.app(nil, &[word]);
        let world = hand.var(1);
        let body = hand.let_in(ty, value, world);
        let main = hand.main(body);
        let Err(errors) = hand.lower(main) else {
            panic!("a List was laid out");
        };
        let codes: Vec<u16> = errors.iter().map(LowerError::code).collect();
        assert_eq!(codes, vec![6002], "{errors:?}");
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn two_externs_of_one_c_name_with_two_c_types_are_refused() {
    with_hand(|hand| {
        // n: u64 = hand.puts("a"); effects.puts(world, "b")
        let bytes = hand.cx.store_mut().add_str(b"a");
        let text = hand.add(Term::Str(bytes));
        let own = hand.call("hand.puts", &[text]);
        let world = hand.var(1);
        let bytes = hand.cx.store_mut().add_str(b"b");
        let text = hand.add(Term::Str(bytes));
        let library = hand.call("effects.puts", &[world, text]);
        let word = hand.u64();
        let body = hand.let_in(word, own, library);
        let main = hand.main(body);
        let Err(errors) = hand.lower(main) else {
            panic!("one symbol got two C types");
        };
        let codes: Vec<u16> = errors.iter().map(LowerError::code).collect();
        assert_eq!(codes, vec![6006], "{errors:?}");
        let [LowerError::SymbolHasTwoTypes { symbol, .. }] = errors.as_slice() else {
            panic!("{errors:?}");
        };
        assert_eq!(symbol, "puts");
    });
}

// ---- core terms from nothing ------------------------------------------------------
//
// These programs are written in the core with no library under them: `u64`
// and `World` are declared here, so each test reads the lowering alone.

/// A program written from nothing: the builder, and the qualified name of
/// each definition it declared.
struct Bare {
    b: Builder,
    names: BTreeMap<GlobalId, String>,
}

impl Bare {
    fn new() -> Bare {
        let mut b = Builder::new();
        let many = b.sort_of(SortClass::Many);
        let word = b.declare_global("u64", many, None, Unfold::Opaque, GlobalKind::Extern);
        let one = b.sort_of(SortClass::One);
        // A token: a type with no size, so `world` is named at runtime and has
        // no leaf (`lang.md` 3.3).
        let world = b.declare("World", one);
        let builtins = b.signature.builtins_mut();
        builtins.u64_type = Some(word);
        builtins.host = Some(world);
        Bare {
            b,
            names: BTreeMap::new(),
        }
    }

    fn word(&mut self) -> TermId {
        let id = self.b.signature.builtins().u64_type.expect("u64");
        self.b.global(id)
    }

    fn world(&mut self) -> TermId {
        let id = self.b.signature.builtins().host.expect("World");
        self.b.global(id)
    }

    fn define(&mut self, name: &str, ty: TermId, body: TermId) -> GlobalId {
        let id = self.b.define(name, ty, body);
        self.names.insert(id, format!("hand.{name}"));
        id
    }

    /// `function (state: u64, x: u64) -> u64`, the type of a function value
    /// that takes its state explicitly.
    fn stepper(&mut self) -> TermId {
        let word = self.word();
        let state = self.b.written(Written::None, "state", word);
        let word = self.word();
        let x = self.b.written(Written::None, "x", word);
        let word = self.word();
        self.b.pi(&[state, x], word)
    }

    /// `function (state, x) { body }` of the stepper's type.
    fn step_lambda(&mut self, body: TermId) -> TermId {
        let word = self.word();
        let state = self.b.written(Written::None, "state", word);
        let word = self.word();
        let x = self.b.written(Written::None, "x", word);
        self.b.lam(&[state, x], body)
    }

    /// `apply = function (f: function (state: u64, x: u64) -> u64, n: 0 u64,
    /// state: u64, x: u64) -> u64 { f(state, x) }`.
    fn apply(&mut self) -> GlobalId {
        let binders = |bare: &mut Bare| {
            let stepper = bare.stepper();
            let f = bare.b.written(Written::None, "f", stepper);
            let word = bare.word();
            let n = bare.b.written(Written::Ghost, "n", word);
            let word = bare.word();
            let state = bare.b.written(Written::None, "state", word);
            let word = bare.word();
            let x = bare.b.written(Written::None, "x", word);
            vec![f, n, state, x]
        };
        let signature = binders(self);
        let word = self.word();
        let ty = self.b.pi(&signature, word);
        let own = binders(self);
        let f = self.b.var(3);
        let state = self.b.var(1);
        let x = self.b.var(0);
        let call = self.b.app(f, &[state, x]);
        let body = self.b.lam(&own, call);
        self.define("apply", ty, body)
    }

    /// `main = function (1 world: World) -> World { body }`, the body under
    /// `world`: the root the program is lowered from. It is not the type of
    /// `main` (`lang.md` 4.2), so the program is lowered from its root.
    fn main(&mut self, body: TermId) -> GlobalId {
        let world = self.world();
        let binder = self.b.written(Written::Once, "world", world);
        let result = self.world();
        let ty = self.b.pi(&[binder], result);
        let world = self.world();
        let binder = self.b.written(Written::Once, "world", world);
        let lam = self.b.lam(&[binder], body);
        self.define("main", ty, lam)
    }

    /// `main` of `offset = 10; r = apply(f, 7, offset, 5); world`.
    fn main_applying(&mut self, apply: GlobalId, f: TermId) -> GlobalId {
        let head = self.b.global(apply);
        let ghost = self.b.u64_lit(7);
        let offset = self.b.var(0);
        let five = self.b.u64_lit(5);
        let call = self.b.app(head, &[f, ghost, offset, five]);
        let world = self.b.var(2);
        let word = self.word();
        let inner = self.b.let_in("r", word, call, world);
        let ten = self.b.u64_lit(10);
        let word = self.word();
        let body = self.b.let_in("offset", word, ten, inner);
        self.main(body)
    }

    /// `Proof = 0 type { Mk }`: a type of class `0` with no size.
    fn proof(&mut self) -> (TypeConId, CtorId) {
        let proof = self.b.declare_type_of("Proof", &[], &[], Some(Class::Zero));
        let mk = self.b.declare_ctor(proof, "Mk", &[], &[]);
        (proof, mk)
    }

    /// `function (x: u64) -> u64`.
    fn word_to_word(&mut self) -> TermId {
        let word = self.word();
        let x = self.b.written(Written::None, "x", word);
        let word = self.word();
        self.b.pi(&[x], word)
    }

    fn lower(self, main: GlobalId) -> Result<Program, Vec<LowerError>> {
        self.lower_with(main, CheckInfo::default())
    }

    fn lower_with(mut self, main: GlobalId, info: CheckInfo) -> Result<Program, Vec<LowerError>> {
        let mut levels = self.b.level_graph();
        let mut cx = self.b.take_cx();
        let b = &self.b;
        let names = |name: Name| b.text(name);
        let qualified = self.names.clone();
        let global_name = move |id: GlobalId| qualified.get(&id).cloned().unwrap_or_default();
        lower_roots(
            &mut cx,
            &mut levels,
            &info,
            &names,
            &global_name,
            &[main],
            Target::Arm64Apple,
        )
    }
}

/// Every instruction of one function.
fn ops_of(function: &Function) -> Vec<Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.insts.iter())
        .map(|inst| inst.op.clone())
        .collect()
}

#[test]
fn a_lambda_with_explicit_state_is_a_function_of_its_own_parameters() {
    // `r = apply(function (state, x) { state }, 7, offset, 5)`: the lambda
    // takes what it needs as state, so it captures nothing, and its value is
    // its address alone (`lang.md` 4.5 and 5).
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        let body = bare.b.var(1);
        let lambda = bare.step_lambda(body);
        let main = bare.main_applying(apply, lambda);
        let program = lowered(bare.lower(main));

        let lambda = function(&program, "hand_dmain_dlambda_d0");
        assert_eq!(param_types(lambda), vec![Ty::I64, Ty::I64]);
        let own = function_index(&program, "hand_dmain_dlambda_d0");
        // The ghost `n` has no parameter, and the function value is one code
        // leaf.
        let apply = function(&program, "hand_dapply");
        assert_eq!(param_types(apply), vec![Ty::Code, Ty::I64, Ty::I64]);
        assert!(ops_of(apply).iter().any(|op| matches!(
            op,
            Op::CallCode { args, params, .. }
                if args.len() == 2 && params.as_slice() == [Ty::I64, Ty::I64]
        )));
        let main = function(&program, "hand_dmain");
        assert!(
            ops_of(main)
                .iter()
                .any(|op| matches!(op, Op::ConstCode(func) if func.index() == own))
        );
    });
}

#[test]
fn a_lambda_that_reads_a_runtime_variable_around_it_is_a_defect() {
    // The checker refuses a runtime capture (LUS4004), so one that reaches
    // the lowering is an error of the compiler, never a closure.
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        // Under [world, offset, state, x], `offset` is index 2.
        let body = bare.b.var(2);
        let lambda = bare.step_lambda(body);
        let main = bare.main_applying(apply, lambda);
        let Err(errors) = bare.lower(main) else {
            panic!("a runtime capture was lowered");
        };
        assert!(
            errors
                .iter()
                .all(|error| matches!(error, LowerError::Internal { .. })),
            "{errors:?}"
        );
    });
}

#[test]
fn a_definition_whose_value_is_another_global_is_that_global() {
    // `step = function (state, x) { x }` and `again = step`, as a re-export
    // is. A call of `again` calls `step`, and `again` as a value is the
    // address of `step`: `again` has no function of its own (`lang.md` 5).
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        let ty = bare.stepper();
        let body = bare.b.var(0);
        let lam = bare.step_lambda(body);
        let step = bare.define("step", ty, lam);
        let ty = bare.stepper();
        let body = bare.b.global(step);
        let again = bare.define("again", ty, body);
        let ty = bare.stepper();
        let body = bare.b.global(again);
        let twice = bare.define("twice", ty, body);

        // main: offset = 10; r = apply(again, 7, offset, 5), and in its body
        // s = twice(r, 4).
        let head = bare.b.global(twice);
        let r = bare.b.var(0);
        let four = bare.b.u64_lit(4);
        let call = bare.b.app(head, &[r, four]);
        let world = bare.b.var(3);
        let word = bare.word();
        let tail = bare.b.let_in("s", word, call, world);
        let value = bare.b.global(again);
        let ghost = bare.b.u64_lit(7);
        let offset = bare.b.var(0);
        let five = bare.b.u64_lit(5);
        let head = bare.b.global(apply);
        let first = bare.b.app(head, &[value, ghost, offset, five]);
        let word = bare.word();
        let inner = bare.b.let_in("r", word, first, tail);
        let ten = bare.b.u64_lit(10);
        let word = bare.word();
        let body = bare.b.let_in("offset", word, ten, inner);
        let main = bare.main(body);
        let program = lowered(bare.lower(main));

        let names: Vec<&str> = program
            .functions
            .iter()
            .map(|function| function.name.as_str())
            .collect();
        for alias in ["hand_dagain", "hand_dtwice"] {
            assert!(
                !names.iter().any(|name| name.starts_with(alias)),
                "{names:?}"
            );
        }
        let step = function_index(&program, "hand_dstep");
        let ops = ops_of(function(&program, "hand_dmain"));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::Call { func, .. } if func.index() == step)),
            "{ops:?}"
        );
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::ConstCode(func) if func.index() == step)),
            "{ops:?}"
        );
    });
}

/// The functions whose name starts so, in the order they were declared.
fn functions_named<'p>(program: &'p Program, prefix: &str) -> Vec<&'p Function> {
    program
        .functions
        .iter()
        .filter(|function| function.name.starts_with(prefix))
        .collect()
}

/// A test that fails unless the lowering refused with defects only.
fn defects_only(result: Result<Program, Vec<LowerError>>) {
    let Err(errors) = result else {
        panic!("the lowering gave a program");
    };
    assert!(
        errors
            .iter()
            .all(|error| matches!(error, LowerError::Internal { .. })),
        "{errors:?}"
    );
}

#[test]
fn a_nested_lambda_and_two_lambdas_are_each_a_function_of_their_own() {
    // outer = function (state, x) { apply(function (state, x) { x }, 7, state, x) }
    // main: offset = 10; r = apply(outer, 7, offset, 5);
    //       r2 = apply(function (state, x) { state }, 7, r, 5); world
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        let inner_body = bare.b.var(0);
        let inner = bare.step_lambda(inner_body);
        let head = bare.b.global(apply);
        let ghost = bare.b.u64_lit(7);
        let state = bare.b.var(1);
        let x = bare.b.var(0);
        let call = bare.b.app(head, &[inner, ghost, state, x]);
        let outer = bare.step_lambda(call);
        let other_body = bare.b.var(1);
        let other = bare.step_lambda(other_body);
        let head = bare.b.global(apply);
        let ghost = bare.b.u64_lit(7);
        let r = bare.b.var(0);
        let five = bare.b.u64_lit(5);
        let second = bare.b.app(head, &[other, ghost, r, five]);
        let world = bare.b.var(3);
        let word = bare.word();
        let tail = bare.b.let_in("r2", word, second, world);
        let head = bare.b.global(apply);
        let ghost = bare.b.u64_lit(7);
        let offset = bare.b.var(0);
        let five = bare.b.u64_lit(5);
        let first = bare.b.app(head, &[outer, ghost, offset, five]);
        let word = bare.word();
        let inner_let = bare.b.let_in("r", word, first, tail);
        let ten = bare.b.u64_lit(10);
        let word = bare.word();
        let body = bare.b.let_in("offset", word, ten, inner_let);
        let main = bare.main(body);
        let program = lowered(bare.lower(main));

        let lambdas = functions_named(&program, "hand_dmain_dlambda_d");
        assert_eq!(lambdas.len(), 3, "{:?}", program.functions);
        for lambda in &lambdas {
            assert_eq!(param_types(lambda), vec![Ty::I64, Ty::I64]);
            assert_eq!(lambda.results, vec![Ty::I64]);
        }
        let codes = |function: &Function| {
            ops_of(function)
                .iter()
                .filter(|op| matches!(op, Op::ConstCode(_)))
                .count()
        };
        // `main` takes the address of the outer lambda and of the other one,
        // and the outer lambda that of the inner one.
        assert_eq!(codes(function(&program, "hand_dmain")), 2);
        assert_eq!(lambdas.iter().map(|lambda| codes(lambda)).sum::<usize>(), 1);
    });
}

#[test]
fn a_lambda_that_names_a_token_around_it_is_a_defect() {
    // A token has no leaf, and naming it inside a lambda is a runtime capture
    // all the same, which the checker refuses (`lang.md` 2.5).
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        // Under [world, offset, state, x], `world` is index 3; under one more
        // binding, `x` is index 1.
        let outer_world = bare.b.var(3);
        let x = bare.b.var(1);
        let ty = bare.world();
        let body = bare.b.let_in("w", ty, outer_world, x);
        let lambda = bare.step_lambda(body);
        let main = bare.main_applying(apply, lambda);
        defects_only(bare.lower(main));
    });
}

#[test]
fn an_alias_cycle_is_a_defect_and_the_lowering_ends() {
    // a = b and b = a: no checked program has it, and the walk of aliases
    // stops.
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        let ty = bare.stepper();
        let a = bare
            .b
            .declare_global("a", ty, None, Unfold::Transparent, GlobalKind::Def);
        bare.names.insert(a, "hand.a".to_string());
        let ty = bare.stepper();
        let body = bare.b.global(a);
        let b = bare.define("b", ty, body);
        let body = bare.b.global(b);
        assert!(bare.b.signature.set_global_body(a, body).is_ok());
        let value = bare.b.global(a);
        let main = bare.main_applying(apply, value);
        defects_only(bare.lower(main));
    });
}

#[test]
fn an_alias_of_an_extern_calls_the_extern() {
    // ext is an extern symbol, again = ext; main: r = again(5); world.
    with_big_stack(|| {
        let mut bare = Bare::new();
        let ty = bare.word_to_word();
        let ext = bare
            .b
            .declare_global("ext", ty, None, Unfold::Opaque, GlobalKind::Extern);
        bare.names.insert(ext, "hand.ext".to_string());
        let ty = bare.word_to_word();
        let body = bare.b.global(ext);
        let again = bare.define("again", ty, body);
        let head = bare.b.global(again);
        let five = bare.b.u64_lit(5);
        let call = bare.b.app(head, &[five]);
        let world = bare.b.var(1);
        let word = bare.word();
        let body = bare.b.let_in("r", word, call, world);
        let main = bare.main(body);
        let program = lowered(bare.lower(main));
        assert!(functions_named(&program, "hand_dagain").is_empty());
        let ops = ops_of(function(&program, "hand_dmain"));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::CallSymbol { args, .. } if args.len() == 1)),
            "{ops:?}"
        );
    });
}

#[test]
fn a_function_value_in_a_field_of_a_record_is_its_address() {
    // pair = (f = function (state, x) { state }, n = 5);
    // r = apply(pair.f, 7, pair.n, 5); world
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        let stepper = bare.stepper();
        let f = bare.b.written(Written::None, "f", stepper);
        let word = bare.word();
        let n = bare.b.written(Written::None, "n", word);
        let pair_ty = bare.b.tuple_ty(&[f, n]);
        let state = bare.b.var(1);
        let lambda = bare.step_lambda(state);
        let five = bare.b.u64_lit(5);
        let pair = bare.b.tuple(pair_ty, &[lambda, five]);
        let head = bare.b.global(apply);
        let base = bare.b.var(0);
        let field_f = bare.b.proj(base, 0, "f");
        let ghost = bare.b.u64_lit(7);
        let base = bare.b.var(0);
        let field_n = bare.b.proj(base, 1, "n");
        let five = bare.b.u64_lit(5);
        let call = bare.b.app(head, &[field_f, ghost, field_n, five]);
        let world = bare.b.var(2);
        let word = bare.word();
        let rest = bare.b.let_in("r", word, call, world);
        let body = bare.b.let_in("pair", pair_ty, pair, rest);
        let main = bare.main(body);
        let program = lowered(bare.lower(main));
        let lambda = function_index(&program, "hand_dmain_dlambda_d0");
        let ops = ops_of(function(&program, "hand_dmain"));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::ConstCode(func) if func.index() == lambda)),
            "{ops:?}"
        );
        let apply = function(&program, "hand_dapply");
        assert_eq!(param_types(apply), vec![Ty::Code, Ty::I64, Ty::I64]);
    });
}

#[test]
fn a_binding_of_class_zero_that_may_not_end_runs() {
    // diverge = function () -> Proof { .Mk }, a function the checker says
    // may not end, and main: p: Proof = diverge(); world. A binding of class
    // `0` whose value may not end runs where it is written (`lang.md` 2.8);
    // one that ends is erased.
    let build = || {
        let mut bare = Bare::new();
        let (proof, mk) = bare.proof();
        let result = bare.b.type_con(proof);
        let ty = bare.b.pi(&[], result);
        let body = bare.b.ctor(mk);
        let body = bare.b.lam(&[], body);
        let diverge = bare.define("diverge", ty, body);
        let head = bare.b.global(diverge);
        let value = bare.b.app(head, &[]);
        let world = bare.b.var(1);
        let ty = bare.b.type_con(proof);
        let body = bare.b.let_in("p", ty, value, world);
        let main = bare.main(body);
        (bare, main, diverge)
    };
    with_big_stack(move || {
        let calls = |program: &Program| {
            ops_of(function(program, "hand_dmain"))
                .iter()
                .filter(|op| matches!(op, Op::Call { .. }))
                .count()
        };
        let (bare, main, diverge) = build();
        let mut may_not_end = vec![false; diverge.index() as usize + 1];
        may_not_end[diverge.index() as usize] = true;
        let info = CheckInfo {
            may_not_end,
            ..CheckInfo::default()
        };
        let program = lowered(bare.lower_with(main, info));
        assert_eq!(calls(&program), 1);
        let (bare, main, _) = build();
        let program = lowered(bare.lower(main));
        assert_eq!(calls(&program), 0);
    });
}

#[test]
fn a_state_of_class_zero_of_a_loop_has_no_parameter() {
    // loop spin(p: Proof = .Mk, a: u64 = 1) unbounded { spin(p, a) }
    with_big_stack(|| {
        let mut bare = Bare::new();
        let (proof, mk) = bare.proof();
        let ty = bare.b.type_con(proof);
        let p = bare.b.written(Written::None, "p", ty);
        let word = bare.word();
        let a = bare.b.written(Written::None, "a", word);
        let result = bare.world();
        // The body stands under [p, a, spin].
        let spin = bare.b.var(0);
        let p_var = bare.b.var(2);
        let a_var = bare.b.var(1);
        let body = bare.b.app(spin, &[p_var, a_var]);
        let fix = bare
            .b
            .fix_of_kind("spin", FixKind::Loop, &[p, a], result, body, Unfold::Opaque);
        let start = bare.b.ctor(mk);
        let one = bare.b.u64_lit(1);
        let body = bare.b.app(fix, &[start, one]);
        let main = bare.main(body);
        let program = lowered(bare.lower(main));
        let main = function(&program, "hand_dmain");
        let header = &main.blocks[1];
        let types: Vec<Ty> = header.params.iter().map(|(_, ty)| *ty).collect();
        assert_eq!(types, vec![Ty::I64]);
    });
}

/// `Pack = type { Pack(P: 0 Type, proof: P, n: u64) }`, a value of it, and
/// `main` of `pk = .Pack(Proof, .Mk, 5); r = match pk { .Pack(P, proof, n)
/// { branch } }; world`. `branch` stands under [world, pk, P, proof, n].
fn main_over_a_pack(bare: &mut Bare, branch: TermId) -> GlobalId {
    main_over_a_pack_knowing(bare, branch, false)
}

/// The same, and with `knowing` the branch has the hypothesis `h: Eq(Pack,
/// pk, .Pack(P, proof, n))` after its fields (`lang.md` 2.6), so `branch`
/// stands under [world, pk, P, proof, n, h]. `Eq` is declared either way,
/// so both programs have the same signature; it is the `Eq` hypotheses are
/// stated with only when `knowing`, since a branch owes its hypothesis
/// wherever one can be stated.
fn main_over_a_pack_knowing(bare: &mut Bare, branch: TermId, knowing: bool) -> GlobalId {
    let any = bare.b.sort();
    let a = bare.b.written(Written::None, "A", any);
    let av = bare.b.var(0);
    let left = bare.b.written(Written::None, "a", av);
    let av = bare.b.var(1);
    let right = bare.b.written(Written::None, "b", av);
    let eq = bare
        .b
        .declare_type_of("Eq", &[a, left, right], &[], Some(Class::Zero));
    bare.b.declare_ctor(eq, "Refl", &[], &[]);
    if knowing {
        bare.b.signature.builtins_mut().eq = Some(eq);
    }
    let (proof_ty, mk) = bare.proof();
    let pack = bare.b.declare_type("Pack", &[], &[]);
    let zero = bare.b.sort_of(SortClass::Zero);
    let p = bare.b.written(Written::None, "P", zero);
    let pv = bare.b.var(0);
    let proof = bare.b.written(Written::None, "proof", pv);
    let word = bare.word();
    let n = bare.b.written(Written::None, "n", word);
    let pack_ctor = bare.b.declare_ctor(pack, "Pack", &[p, proof, n], &[]);
    let head = bare.b.ctor(pack_ctor);
    let p_arg = bare.b.type_con(proof_ty);
    let proof_arg = bare.b.ctor(mk);
    let five = bare.b.u64_lit(5);
    let value = bare.b.app(head, &[p_arg, proof_arg, five]);
    let scrutinee = bare.b.var(0);
    let motive = bare.word();
    let taken = bare
        .b
        .match_on(scrutinee, pack, motive, &[(pack_ctor, branch)]);
    let taken = if knowing {
        // Under [world, pk, P, proof, n]: pk is 3.
        let head = bare.b.type_con(eq);
        let of = bare.b.type_con(pack);
        let pk = bare.b.var(3);
        let ctor = bare.b.ctor(pack_ctor);
        let fields = [bare.b.var(2), bare.b.var(1), bare.b.var(0)];
        let taken_apart = bare.b.app(ctor, &fields);
        let ty = bare.b.app(head, &[of, pk, taken_apart]);
        let h = bare.b.erased("h", ty);
        bare.b.with_hypotheses(taken, 0, &[h])
    } else {
        taken
    };
    let world = bare.b.var(2);
    let word = bare.word();
    let rest = bare.b.let_in("r", word, taken, world);
    let ty = bare.b.type_con(pack);
    let body = bare.b.let_in("pk", ty, value, rest);
    bare.main(body)
}

#[test]
fn a_hypothesis_of_a_branch_is_erased_and_moves_its_fields_by_one() {
    // `r = match pk { .Pack(P, proof, n) { m = n; m } }`, once with no
    // hypothesis and once with `h` after the fields: `n` is index 0, then
    // index 1, `m` is bound past `h`, and the two lower to the same program
    // (`lang.md` 2.6).
    let lower_with = |knowing: bool| {
        with_big_stack(move || {
            let mut bare = Bare::new();
            let n = bare.b.var(u32::from(knowing));
            let m = bare.b.var(0);
            let word = bare.word();
            let branch = bare.b.let_in("m", word, n, m);
            let main = main_over_a_pack_knowing(&mut bare, branch, knowing);
            print_program(&lowered(bare.lower(main)))
        })
    };
    let plain = lower_with(false);
    let knowing = lower_with(true);
    assert!(plain.contains("hand_dmain"), "{plain}");
    assert_eq!(plain, knowing);
}

#[test]
fn a_type_of_class_zero_from_a_branch_keeps_its_class_at_a_call() {
    // use_it = function (P: 0 Type, proof: P, n: u64) -> u64 { n }, called
    // in the branch as use_it(P, proof, n): `proof` is erased at the caller
    // and at the instance (`lang.md` 1.3 rule 3 and 5).
    with_big_stack(|| {
        let mut bare = Bare::new();
        let binders = |bare: &mut Bare| {
            let zero = bare.b.sort_of(SortClass::Zero);
            let p = bare.b.written(Written::None, "P", zero);
            let pv = bare.b.var(0);
            let proof = bare.b.written(Written::None, "proof", pv);
            let word = bare.word();
            let n = bare.b.written(Written::None, "n", word);
            vec![p, proof, n]
        };
        let own = binders(&mut bare);
        let word = bare.word();
        let ty = bare.b.pi(&own, word);
        let own = binders(&mut bare);
        let n = bare.b.var(0);
        let lam = bare.b.lam(&own, n);
        let use_it = bare.define("use_it", ty, lam);
        let head = bare.b.global(use_it);
        let p = bare.b.var(2);
        let proof = bare.b.var(1);
        let n = bare.b.var(0);
        let branch = bare.b.app(head, &[p, proof, n]);
        let main = main_over_a_pack(&mut bare, branch);
        let program = lowered(bare.lower(main));
        assert_eq!(
            param_types(function(&program, "hand_duse__it")),
            vec![Ty::I64]
        );
        let ops = ops_of(function(&program, "hand_dmain"));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::Call { args, .. } if args.len() == 1)),
            "{ops:?}"
        );
    });
}

#[test]
fn a_lambda_over_a_type_of_class_zero_from_a_branch_takes_nothing_for_it() {
    // In the branch: f: function (proof: P) -> u64 = function (proof) { 7 };
    // f(proof). The call passes nothing, as the lambda takes nothing.
    with_big_stack(|| {
        let mut bare = Bare::new();
        let p = bare.b.var(2);
        let proof = bare.b.written(Written::None, "proof", p);
        let word = bare.word();
        let fty = bare.b.pi(&[proof], word);
        let p = bare.b.var(2);
        let proof = bare.b.written(Written::None, "proof", p);
        let seven = bare.b.u64_lit(7);
        let lambda = bare.b.lam(&[proof], seven);
        let f = bare.b.var(0);
        let proof = bare.b.var(2);
        let call = bare.b.app(f, &[proof]);
        let branch = bare.b.let_in("f", fty, lambda, call);
        let main = main_over_a_pack(&mut bare, branch);
        let program = lowered(bare.lower(main));
        let lambda = function(&program, "hand_dmain_dlambda_d0");
        assert_eq!(param_types(lambda), Vec::<Ty>::new());
        let ops = ops_of(function(&program, "hand_dmain"));
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Op::CallCode { params, args, .. } if params.is_empty() && args.is_empty()
            )),
            "{ops:?}"
        );
    });
}

#[test]
fn a_generic_record_at_a_type_of_class_zero_from_a_branch_holds_nothing_of_it() {
    // Box = type (T: Type) { Box(held: T, n: u64) }; in the branch:
    // bx: Box(P) = .Box(proof, n); bx.n. `held` is erased at `P`.
    with_big_stack(|| {
        let mut bare = Bare::new();
        let sort = bare.b.sort();
        let t = bare.b.written(Written::None, "T", sort);
        let boxed = bare.b.declare_type("Box", &[t], &[]);
        let tv = bare.b.var(0);
        let held = bare.b.written(Written::None, "held", tv);
        let word = bare.word();
        let n = bare.b.written(Written::None, "n", word);
        let box_ctor = bare.b.declare_ctor(boxed, "Box", &[held, n], &[]);
        let head = bare.b.type_con(boxed);
        let p = bare.b.var(2);
        let ty = bare.b.app(head, &[p]);
        let head = bare.b.ctor(box_ctor);
        let p = bare.b.var(2);
        let proof = bare.b.var(1);
        let n = bare.b.var(0);
        let value = bare.b.app(head, &[p, proof, n]);
        let bx = bare.b.var(0);
        let field = bare.b.proj(bx, 1, "n");
        let branch = bare.b.let_in("bx", ty, value, field);
        let main = main_over_a_pack(&mut bare, branch);
        lowered(bare.lower(main));
    });
}

/// `count = function (state: u64, x: u64) -> u64 { body }`, a local
/// function applied to 1 and 2 in `main`. `body` stands under [state, x,
/// count]: `count` is 0, `x` 1 and `state` 2.
fn main_calling_a_local_function(bare: &mut Bare, body: TermId) -> GlobalId {
    let word = bare.word();
    let state = bare.b.written(Written::None, "state", word);
    let word = bare.word();
    let x = bare.b.written(Written::None, "x", word);
    let result = bare.word();
    let fix = bare
        .b
        .fix("count", &[state, x], result, body, Unfold::Transparent);
    let one = bare.b.u64_lit(1);
    let two = bare.b.u64_lit(2);
    let call = bare.b.app(fix, &[one, two]);
    let world = bare.b.var(1);
    let word = bare.word();
    let body = bare.b.let_in("r", word, call, world);
    bare.main(body)
}

#[test]
fn self_of_a_local_function_inside_a_lambda_is_a_direct_call() {
    // count(state, x) = apply(function (s, y) { self(s, y) }, 7, state, x):
    // inside a lambda `self` is the enclosing function (`lang.md` 2.5).
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        // Under [state, x, count, s, y].
        let own = bare.b.var(2);
        let s = bare.b.var(1);
        let y = bare.b.var(0);
        let call = bare.b.app(own, &[s, y]);
        let lambda = bare.step_lambda(call);
        let head = bare.b.global(apply);
        let ghost = bare.b.u64_lit(7);
        let state = bare.b.var(2);
        let x = bare.b.var(1);
        let body = bare.b.app(head, &[lambda, ghost, state, x]);
        let main = main_calling_a_local_function(&mut bare, body);
        let program = lowered(bare.lower(main));
        let count = function_index(&program, "hand_dmain_dlambda_d0");
        let lambda = function(&program, "hand_dmain_dlambda_d1");
        let ops = ops_of(lambda);
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::Call { func, args } if func.index() == count && args.len() == 2)),
            "{ops:?}"
        );
    });
}

#[test]
fn self_of_a_local_function_as_a_value_is_its_address() {
    // count(state, x) = apply(self, 7, state, x).
    with_big_stack(|| {
        let mut bare = Bare::new();
        let apply = bare.apply();
        let head = bare.b.global(apply);
        let own = bare.b.var(0);
        let ghost = bare.b.u64_lit(7);
        let state = bare.b.var(2);
        let x = bare.b.var(1);
        let body = bare.b.app(head, &[own, ghost, state, x]);
        let main = main_calling_a_local_function(&mut bare, body);
        let program = lowered(bare.lower(main));
        // A local function has a cycle of its own, so its address is that
        // of a function with none that calls it.
        let address = function_index(&program, "hand_dmain_dlambda_d0_dcode");
        let ops = ops_of(function(&program, "hand_dmain_dlambda_d0"));
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::ConstCode(func) if func.index() == address)),
            "{ops:?}"
        );
    });
}

#[test]
fn a_generic_match_on_a_binder_its_instance_erases_is_refused_there() {
    // count = function (T: Type, o: Option(T), n: u64) -> u64 {
    //     match o { .None { 0 } .Some(value) { n } } }
    // main: r = count(Proof, .None, 5); world. At `Proof`, of class `0`, `o`
    // is erased and both constructors fit it: the instance is refused, with
    // the definition, the argument and the binder (`lang.md` 5, LUS6008).
    with_big_stack(|| {
        let mut bare = Bare::new();
        let (proof, _) = bare.proof();
        let sort = bare.b.sort();
        let tp = bare.b.written(Written::None, "T", sort);
        let option = bare.b.declare_type("Option", &[tp], &[]);
        let none = bare.b.declare_ctor(option, "None", &[], &[]);
        let tv = bare.b.var(0);
        let value = bare.b.written(Written::None, "value", tv);
        let some = bare.b.declare_ctor(option, "Some", &[value], &[]);
        let binders = |bare: &mut Bare| {
            let sort = bare.b.sort();
            let t = bare.b.written(Written::None, "T", sort);
            let head = bare.b.type_con(option);
            let tv = bare.b.var(0);
            let ot = bare.b.app(head, &[tv]);
            let o = bare.b.written(Written::None, "o", ot);
            let word = bare.word();
            let n = bare.b.written(Written::None, "n", word);
            vec![t, o, n]
        };
        let own = binders(&mut bare);
        let word = bare.word();
        let ty = bare.b.pi(&own, word);
        let own = binders(&mut bare);
        let scrutinee = bare.b.var(1);
        let zero = bare.b.u64_lit(0);
        let n = bare.b.var(1);
        let motive = bare.word();
        let found = bare
            .b
            .match_on(scrutinee, option, motive, &[(none, zero), (some, n)]);
        let lam = bare.b.lam(&own, found);
        let count = bare.define("count", ty, lam);

        let head = bare.b.global(count);
        let at = bare.b.type_con(proof);
        let empty = bare.b.ctor(none);
        let of = bare.b.type_con(proof);
        let empty = bare.b.app(empty, &[of]);
        let five = bare.b.u64_lit(5);
        let call = bare.b.app(head, &[at, empty, five]);
        let world = bare.b.var(1);
        let word = bare.word();
        let body = bare.b.let_in("r", word, call, world);
        let main = bare.main(body);
        let Err(errors) = bare.lower(main) else {
            panic!("the lowering gave a program");
        };
        let [
            LowerError::ErasedAtInstance {
                definition,
                argument,
                binder,
                ..
            },
        ] = errors.as_slice()
        else {
            panic!("{errors:?}");
        };
        assert_eq!(*definition, count);
        assert_eq!((argument.as_str(), binder.as_str()), ("Proof", "T"));
        assert_eq!(errors[0].code(), 6008);
    });
}

// ---- memory, on core terms --------------------------------------------------------
//
// These programs are written in the core over the declarations of `memory.lus`
// that the memory terms read (`lus_core::testing::Memory`), with `Unit`, `nat`
// and `Lt` beside them. Each root is lowered alone and run by the interpreter.

/// The memory fixture, with what a read, a write and an index are typed by.
struct Mem {
    m: Memory,
    names: BTreeMap<GlobalId, String>,
    unit: TypeConId,
    unit_value: CtorId,
    nat: GlobalId,
    lt: GlobalId,
}

impl Mem {
    fn new() -> Mem {
        let mut m = Memory::new();
        let many = Some(Class::Many);
        let unit = m.b.declare_type_of("Unit", &[], &[], many);
        let unit_value = m.b.declare_ctor(unit, "unit", &[], &[]);
        let word = m.u64_ty;
        let x = m.b.written(Written::None, "x", word);
        let nat_ty = m.nat_ty;
        let ty = m.b.pi(&[x], nat_ty);
        let nat =
            m.b.declare_global("nat", ty, None, Unfold::Opaque, GlobalKind::Extern);
        let nat_ty = m.nat_ty;
        let a = m.b.written(Written::None, "a", nat_ty);
        let nat_ty = m.nat_ty;
        let b = m.b.written(Written::None, "b", nat_ty);
        let zero = m.b.sort_of(SortClass::Zero);
        let ty = m.b.pi(&[a, b], zero);
        let lt =
            m.b.declare_global("Lt", ty, None, Unfold::Opaque, GlobalKind::Extern);
        let builtins = m.b.signature.builtins_mut();
        builtins.unit = Some(unit);
        builtins.nat_of_u64 = Some(nat);
        builtins.lt = Some(lt);
        Mem {
            m,
            names: BTreeMap::new(),
            unit,
            unit_value,
            nat,
            lt,
        }
    }

    fn word(&mut self) -> TermId {
        self.m.u64_ty
    }

    /// `.unit`, the one value of `Unit`.
    fn unit_ctor(&self) -> CtorId {
        self.unit_value
    }

    fn unit(&mut self) -> TermId {
        self.m.b.type_con(self.unit)
    }

    fn define(&mut self, name: &str, ty: TermId, body: TermId) -> GlobalId {
        let id = self.m.b.define(name, ty, body);
        self.names.insert(id, format!("hand.{name}"));
        id
    }

    /// `Array(u64, n)`.
    fn words(&mut self, n: u64) -> TermId {
        let word = self.word();
        let n = self.m.b.nat_lit(n);
        self.m.b.array(word, n)
    }

    /// `_: Unit = e; body`: a statement.
    fn then(&mut self, e: TermId, body: TermId) -> TermId {
        let unit = self.unit();
        self.m.b.let_in("_", unit, e, body)
    }

    /// `Read(Index(Cell(ix), k))` with a closed index.
    fn read_at(&mut self, ix: u32, k: u64) -> TermId {
        let cell = self.m.b.cell(ix);
        let k = self.m.b.u64_lit(k);
        let at = self.m.b.index_place(cell, k);
        self.m.b.read(at)
    }

    /// `Write(Index(Cell(ix), k), value)` with a closed index.
    fn write_at(&mut self, ix: u32, k: u64, value: TermId) -> TermId {
        let cell = self.m.b.cell(ix);
        let k = self.m.b.u64_lit(k);
        let at = self.m.b.index_place(cell, k);
        self.m.b.write(at, value)
    }

    /// `name = function (x: u64) -> u64 { body }`.
    fn of_word(&mut self, name: &str, body: TermId) -> GlobalId {
        let word = self.word();
        let x = self.m.b.written(Written::None, "x", word);
        let word = self.word();
        let ty = self.m.b.pi(&[x], word);
        let word = self.word();
        let x = self.m.b.written(Written::None, "x", word);
        let lam = self.m.b.lam(&[x], body);
        self.define(name, ty, lam)
    }

    fn lower(mut self, roots: &[GlobalId]) -> Result<Program, Vec<LowerError>> {
        let mut levels = self.m.b.level_graph();
        let mut cx = self.m.b.take_cx();
        let b = &self.m.b;
        let names = |name: Name| b.text(name);
        let qualified = self.names.clone();
        let global_name = move |id: GlobalId| qualified.get(&id).cloned().unwrap_or_default();
        lower_roots(
            &mut cx,
            &mut levels,
            &CheckInfo::default(),
            &names,
            &global_name,
            roots,
            Target::Arm64Apple,
        )
    }
}

/// What a root gives for these arguments, run by the interpreter.
fn call_root(program: &Program, name: &str, args: &[u64]) -> Vec<u64> {
    let root = function_index(program, name);
    let args: Vec<RunValue> = args.iter().map(|arg| RunValue::I64(*arg)).collect();
    let (results, _) = run_function(
        program,
        Target::Arm64Apple,
        FuncId::new(root),
        &args,
        Steps::DEFAULT,
        Strict::No,
    )
    .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
    results
        .iter()
        .map(|value| match value {
            RunValue::I64(bits) => *bits,
            other => panic!("not a word: {other:?}"),
        })
        .collect()
}

fn count_ops(function: &Function, wanted: impl Fn(&Op) -> bool) -> usize {
    ops_of(function).iter().filter(|op| wanted(op)).count()
}

#[test]
fn a_local_array_written_into_lives_in_a_slot_filled_by_a_loop() {
    // f = function (x: u64) -> u64 {
    //     buf: Array(u64, 3) = [x; 3]; mut buf[1] = 5; buf[k] }
    // for k = 1 and k = 2 (`lang.md` 2.10 and 5).
    with_big_stack(|| {
        let mut mem = Mem::new();
        let mut roots = Vec::new();
        for (name, k) in [("one", 1), ("two", 2)] {
            let read = mem.read_at(1, k);
            let five = mem.m.b.u64_lit(5);
            let write = mem.write_at(0, 1, five);
            let body = mem.then(write, read);
            let word = mem.word();
            let x = mem.m.b.var(0);
            let three = mem.m.b.nat_lit(3);
            let filled = mem.m.b.repeat(word, x, three);
            let ty = mem.words(3);
            let body = mem.m.b.let_in("buf", ty, filled, body);
            roots.push(mem.of_word(name, body));
        }
        let program = lowered(mem.lower(&roots));
        for facts in [true, false] {
            let emitted = emit(&program, Target::Arm64Apple, EmitOptions { facts });
            assert!(emitted.is_ok(), "{emitted:?}");
        }
        assert_eq!(call_root(&program, "hand_done", &[7]), vec![5]);
        assert_eq!(call_root(&program, "hand_dtwo", &[7]), vec![7]);
        let one = function(&program, "hand_done");
        assert_eq!(
            count_ops(one, |op| matches!(
                op,
                Op::Slot(Lay::Array { count: 3, .. })
            )),
            1
        );
        // `[x; 3]` is a loop of stores: a header block the loop jumps back
        // to, and one store in it; the write is one more.
        assert_eq!(count_ops(one, |op| matches!(op, Op::Store { .. })), 2);
        assert!(one.blocks.len() >= 4, "{:?}", one.blocks.len());
        assert!(ops_of(one).iter().all(|op| !matches!(
            op,
            Op::ElemAddr {
                in_bounds: false,
                ..
            }
        )));
    });
}

#[test]
fn a_list_literal_in_a_slot_is_stored_element_by_element() {
    // f = function (x: u64) -> u64 { buf: Array(u64, 2) = [x, 7]; mut buf[0] = 9; buf[k] }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let mut roots = Vec::new();
        for (name, k) in [("first", 0), ("second", 1)] {
            let read = mem.read_at(1, k);
            let nine = mem.m.b.u64_lit(9);
            let write = mem.write_at(0, 0, nine);
            let body = mem.then(write, read);
            let word = mem.word();
            let x = mem.m.b.var(0);
            let seven = mem.m.b.u64_lit(7);
            let items = mem.m.b.list(word, &[x, seven]);
            let ty = mem.words(2);
            let body = mem.m.b.let_in("buf", ty, items, body);
            roots.push(mem.of_word(name, body));
        }
        let program = lowered(mem.lower(&roots));
        assert_eq!(call_root(&program, "hand_dfirst", &[3]), vec![9]);
        assert_eq!(call_root(&program, "hand_dsecond", &[3]), vec![7]);
        let first = function(&program, "hand_dfirst");
        assert_eq!(count_ops(first, |op| matches!(op, Op::Store { .. })), 3);
    });
}

#[test]
fn an_array_read_only_at_closed_indices_stays_in_registers() {
    // f = function (x: u64) -> u64 { pair: Array(u64, 2) = [x; 2]; pair[1] }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let read = mem.read_at(0, 1);
        let word = mem.word();
        let x = mem.m.b.var(0);
        let two = mem.m.b.nat_lit(2);
        let filled = mem.m.b.repeat(word, x, two);
        let ty = mem.words(2);
        let body = mem.m.b.let_in("pair", ty, filled, read);
        let root = mem.of_word("f", body);
        let program = lowered(mem.lower(&[root]));
        assert_eq!(call_root(&program, "hand_df", &[11]), vec![11]);
        let f = function(&program, "hand_df");
        assert!(
            ops_of(f)
                .iter()
                .all(|op| !matches!(op, Op::Slot(_) | Op::Load { .. } | Op::Store { .. }))
        );
    });
}

#[test]
fn an_index_that_runs_puts_the_array_in_a_slot() {
    // f = function (i: u64, ok: 0 Lt(nat(i), 3)) -> u64 {
    //     buf: Array(u64, 3) = [10, 20, 30]; buf[i] }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let binders = |mem: &mut Mem| {
            let word = mem.word();
            let i = mem.m.b.written(Written::None, "i", word);
            let head = mem.m.b.global(mem.nat);
            let iv = mem.m.b.var(0);
            let of = mem.m.b.app(head, &[iv]);
            let three = mem.m.b.nat_lit(3);
            let lt = mem.m.b.global(mem.lt);
            let fact = mem.m.b.app(lt, &[of, three]);
            let ok = mem.m.b.written(Written::Ghost, "ok", fact);
            vec![i, ok]
        };
        let own = binders(&mut mem);
        let word = mem.word();
        let ty = mem.m.b.pi(&own, word);
        let own = binders(&mut mem);
        let cell = mem.m.b.cell(0);
        let i = mem.m.b.var(2);
        let at = mem.m.b.index_place(cell, i);
        let read = mem.m.b.read(at);
        let word = mem.word();
        let items: Vec<TermId> = [10, 20, 30].iter().map(|n| mem.m.b.u64_lit(*n)).collect();
        let items = mem.m.b.list(word, &items);
        let array = mem.words(3);
        let body = mem.m.b.let_in("buf", array, items, read);
        let lam = mem.m.b.lam(&own, body);
        let root = mem.define("f", ty, lam);
        let program = lowered(mem.lower(&[root]));
        for (i, got) in [(0, 10), (1, 20), (2, 30)] {
            assert_eq!(call_root(&program, "hand_df", &[i]), vec![got]);
        }
        let f = function(&program, "hand_df");
        assert!(ops_of(f).iter().any(|op| matches!(op, Op::Slot(_))));
        assert!(ops_of(f).iter().any(|op| matches!(
            op,
            Op::ElemAddr {
                in_bounds: true,
                ..
            }
        )));
    });
}

#[test]
fn a_lend_of_a_local_is_its_slot_and_a_lend_of_a_lend_gives_the_holder_a_slot() {
    // f = function (x: u64) -> u64 {
    //     y = x; r: Ref(u64, y) = ref y; rr: Ref(Ref(u64, y), r) = ref r;
    //     rr.deref.deref }
    with_big_stack(|| {
        let mut mem = Mem::new();
        // Under [x, y, r, rr].
        let rr = mem.m.b.cell(0);
        let r = mem.m.b.val_place(rr);
        let y = mem.m.b.val_place(r);
        let body = mem.m.b.read(y);
        // `rr`'s type and value, under [x, y, r].
        let word = mem.word();
        let y_cell = mem.m.b.cell(1);
        let inner = mem.m.b.ref_ty(word, y_cell);
        let r_cell = mem.m.b.cell(0);
        let outer = mem.m.b.ref_ty(inner, r_cell);
        let r_cell = mem.m.b.cell(0);
        let lend = mem.m.b.lend(LendKind::Ref, r_cell);
        let body = mem.m.b.let_in("rr", outer, lend, body);
        // `r`'s, under [x, y].
        let word = mem.word();
        let y_cell = mem.m.b.cell(0);
        let ty = mem.m.b.ref_ty(word, y_cell);
        let y_cell = mem.m.b.cell(0);
        let lend = mem.m.b.lend(LendKind::Ref, y_cell);
        let body = mem.m.b.let_in("r", ty, lend, body);
        let word = mem.word();
        let x = mem.m.b.var(0);
        let body = mem.m.b.let_in("y", word, x, body);
        let root = mem.of_word("f", body);
        let program = lowered(mem.lower(&[root]));
        assert_eq!(call_root(&program, "hand_df", &[42]), vec![42]);
        let f = function(&program, "hand_df");
        // `y` and `r` are lent, so each has a slot; `rr` is not.
        assert_eq!(count_ops(f, |op| matches!(op, Op::Slot(_))), 2);
        assert_eq!(
            count_ops(f, |op| matches!(
                op,
                Op::Load {
                    volatile: false,
                    ..
                }
            )),
            2
        );
    });
}

#[test]
fn a_call_with_a_mut_argument_passes_the_address_and_reads_nothing_back() {
    // set = function (c: 0 Place, m: Mut(u64, c)) { m.deref = 42 }
    // f = function (x: u64) -> u64 { y = x; set(y, mut y); y }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let binders = |mem: &mut Mem| {
            let place = mem.m.place_ty;
            let c = mem.m.b.written(Written::Ghost, "c", place);
            let word = mem.word();
            let at = mem.m.b.abstract_place(0);
            let lent = mem.m.b.mut_ty(word, at);
            let m = mem.m.b.written(Written::None, "m", lent);
            vec![c, m]
        };
        let own = binders(&mut mem);
        let unit = mem.unit();
        let ty = mem.m.b.pi(&own, unit);
        let own = binders(&mut mem);
        let m = mem.m.b.cell(0);
        let at = mem.m.b.val_place(m);
        let answer = mem.m.b.u64_lit(42);
        let write = mem.m.b.write(at, answer);
        let lam = mem.m.b.lam(&own, write);
        let set = mem.define("set", ty, lam);

        // Under [x, y], and the read under the statement too.
        let y = mem.m.b.cell(1);
        let read = mem.m.b.read(y);
        let head = mem.m.b.global(set);
        let y = mem.m.b.cell(0);
        let place = mem.m.b.place_term(y);
        let y = mem.m.b.cell(0);
        let lend = mem.m.b.lend(LendKind::Mut, y);
        let call = mem.m.b.app(head, &[place, lend]);
        let body = mem.then(call, read);
        let word = mem.word();
        let x = mem.m.b.var(0);
        let body = mem.m.b.let_in("y", word, x, body);
        let root = mem.of_word("f", body);
        let program = lowered(mem.lower(&[set, root]));
        assert_eq!(call_root(&program, "hand_df", &[1]), vec![42]);
        let set = function(&program, "hand_dset");
        assert_eq!(param_types(set), vec![Ty::Ptr]);
        assert!(set.results.is_empty());
        let f = function(&program, "hand_df");
        assert!(
            ops_of(f)
                .iter()
                .any(|op| matches!(op, Op::Call { args, .. } if args.len() == 1))
        );
    });
}

#[test]
fn a_loop_state_that_is_lent_lives_in_a_slot_stored_at_the_head_of_each_turn() {
    // Bit = type { yes; no };
    // f = function (x: u64) -> u64 {
    //     loop go(y: u64 = x, again: Bit = .yes) {
    //         r: Ref(u64, y) = ref y;
    //         match again { .yes { go(5, .no) } .no { r.deref } } } }
    // The second turn reads 5 through the lend: the slot of `y` holds the
    // value of the turn, not the one it started with (`lang.md` 5).
    with_big_stack(|| {
        let mut mem = Mem::new();
        let bit = mem.m.b.declare_type_of("Bit", &[], &[], Some(Class::Many));
        let yes = mem.m.b.declare_ctor(bit, "yes", &[], &[]);
        let no = mem.m.b.declare_ctor(bit, "no", &[], &[]);
        // Under [x, y, again, go, r].
        let r = mem.m.b.cell(0);
        let through = mem.m.b.val_place(r);
        let read = mem.m.b.read(through);
        let go = mem.m.b.var(1);
        let five = mem.m.b.u64_lit(5);
        let stop = mem.m.b.ctor(no);
        let again = mem.m.b.app(go, &[five, stop]);
        let scrutinee = mem.m.b.var(2);
        let motive = mem.word();
        let body = mem
            .m
            .b
            .match_on(scrutinee, bit, motive, &[(yes, again), (no, read)]);
        // `r`, under [x, y, again, go].
        let word = mem.word();
        let y = mem.m.b.cell(2);
        let ty = mem.m.b.ref_ty(word, y);
        let y = mem.m.b.cell(2);
        let lend = mem.m.b.lend(LendKind::Ref, y);
        let body = mem.m.b.let_in("r", ty, lend, body);
        let word = mem.word();
        let y = mem.m.b.written(Written::None, "y", word);
        let flag = mem.m.b.type_con(bit);
        let again = mem.m.b.written(Written::None, "again", flag);
        let result = mem.word();
        let fix = mem.m.b.fix_of_kind(
            "go",
            FixKind::Loop,
            &[y, again],
            result,
            body,
            Unfold::Opaque,
        );
        let x = mem.m.b.var(0);
        let start = mem.m.b.ctor(yes);
        let body = mem.m.b.app(fix, &[x, start]);
        let root = mem.of_word("f", body);
        let program = lowered(mem.lower(&[root]));
        for facts in [true, false] {
            let emitted = emit(&program, Target::Arm64Apple, EmitOptions { facts });
            assert!(emitted.is_ok(), "{emitted:?}");
        }
        assert_eq!(call_root(&program, "hand_df", &[7]), vec![5]);
        let f = function(&program, "hand_df");
        // One slot for `y`, which the head of the loop fills at each turn:
        // one store, reached by both the entry and the jump back.
        assert_eq!(count_ops(f, |op| matches!(op, Op::Slot(_))), 1);
        assert_eq!(count_ops(f, |op| matches!(op, Op::Store { .. })), 1);
        assert_eq!(count_ops(f, |op| matches!(op, Op::Load { .. })), 1);
        assert!(
            f.blocks
                .iter()
                .any(|block| matches!(block.end, End::Jump { .. }))
        );
    });
}

#[test]
fn consume_and_return_on_a_path_passes_what_a_name_passes_and_writes_the_path() {
    // Pair = type { mk(a: u64, b: u64) }; Wrap = type { wrap(p: Pair, n: u64) };
    // swap = function (q: Pair) -> Pair { match q { .mk(a, b) { .mk(b, a) } } }
    // f = function (x: u64) -> u64 {
    //     z: Wrap = .wrap(.mk(x, 7), 0); mut z.p = swap(z.p); z.p.a }
    // `swap` takes and gives back the leaves of a `Pair`, the same whether
    // its argument is a name or the path `z.p` (`lang.md` 5).
    with_big_stack(|| {
        let mut mem = Mem::new();
        let pair = mem.m.b.declare_type("Pair", &[], &[]);
        let word = mem.word();
        let a = mem.m.b.written(Written::None, "a", word);
        let word = mem.word();
        let b = mem.m.b.written(Written::None, "b", word);
        let mk = mem.m.b.declare_ctor(pair, "mk", &[a, b], &[]);
        let wrap_ty = mem.m.b.declare_type("Wrap", &[], &[]);
        let held = mem.m.b.type_con(pair);
        let p = mem.m.b.written(Written::None, "p", held);
        let word = mem.word();
        let n = mem.m.b.written(Written::None, "n", word);
        let wrap = mem.m.b.declare_ctor(wrap_ty, "wrap", &[p, n], &[]);

        // swap, its body under [q, a, b].
        let head = mem.m.b.ctor(mk);
        let second = mem.m.b.var(0);
        let first = mem.m.b.var(1);
        let swapped = mem.m.b.app(head, &[second, first]);
        let scrutinee = mem.m.b.var(0);
        let motive = mem.m.b.type_con(pair);
        let arms = [Arm {
            ctor: Some(mk),
            names: &["a", "b"],
            body: swapped,
        }];
        let body = mem
            .m
            .b
            .match_full(scrutinee, Some(pair), "q", motive, &arms, None);
        let held = mem.m.b.type_con(pair);
        let q = mem.m.b.written(Written::None, "q", held);
        let result = mem.m.b.type_con(pair);
        let ty = mem.m.b.pi(&[q], result);
        let held = mem.m.b.type_con(pair);
        let q = mem.m.b.written(Written::None, "q", held);
        let lam = mem.m.b.lam(&[q], body);
        let swap = mem.define("swap", ty, lam);

        // f: under [x, z, _] the read, under [x, z] the write.
        let z = mem.m.b.cell(1);
        let zp = mem.m.b.proj_place(z, 0, "p");
        let zpa = mem.m.b.proj_place(zp, 0, "a");
        let read = mem.m.b.read(zpa);
        let z = mem.m.b.cell(0);
        let zp = mem.m.b.proj_place(z, 0, "p");
        let taken = mem.m.b.read(zp);
        let head = mem.m.b.global(swap);
        let call = mem.m.b.app(head, &[taken]);
        let z = mem.m.b.cell(0);
        let zp = mem.m.b.proj_place(z, 0, "p");
        let write = mem.m.b.write(zp, call);
        let body = mem.then(write, read);
        let head = mem.m.b.ctor(mk);
        let x = mem.m.b.var(0);
        let seven = mem.m.b.u64_lit(7);
        let inner = mem.m.b.app(head, &[x, seven]);
        let head = mem.m.b.ctor(wrap);
        let zero = mem.m.b.u64_lit(0);
        let value = mem.m.b.app(head, &[inner, zero]);
        let ty = mem.m.b.type_con(wrap_ty);
        let body = mem.m.b.let_in("z", ty, value, body);
        let root = mem.of_word("f", body);
        let program = lowered(mem.lower(&[root]));
        assert_eq!(call_root(&program, "hand_df", &[3]), vec![7]);
        let swap = function(&program, "hand_dswap");
        assert_eq!(param_types(swap), vec![Ty::I64, Ty::I64]);
        assert_eq!(swap.results, vec![Ty::I64, Ty::I64]);
        let f = function(&program, "hand_df");
        assert_eq!(count_ops(f, |op| matches!(op, Op::Slot(_))), 1);
        // The path is read leaf by leaf into the call and written back leaf
        // by leaf from its result.
        assert!(
            ops_of(f)
                .iter()
                .any(|op| matches!(op, Op::Call { args, .. } if args.len() == 2))
        );
    });
}

/// A reader over a cell of its own, as the core writes a parameter
/// `name: Ref T`: the hidden `c: 0 Place`, then `name: Ref(T, c)`
/// (`lang.md` 4.6). `ty` is made under `c`.
fn hidden_reader(mem: &mut Mem, name: &str, ty: impl Fn(&mut Mem) -> TermId) -> [Binder; 2] {
    let place = mem.m.place_ty;
    let cell = mem.m.b.implicit(Mark::Erased, "c", place);
    let held = ty(mem);
    let at = mem.m.b.abstract_place(0);
    let lent = mem.m.b.ref_ty(held, at);
    let reader = mem.m.b.written(Written::None, name, lent);
    [cell, reader]
}

impl Mem {
    /// Declares `Host`, the root capability, a token.
    fn host(&mut self) -> GlobalId {
        let one = self.m.b.sort_of(SortClass::One);
        let host = self.m.b.declare("Host", one);
        self.m.b.signature.builtins_mut().host = Some(host);
        host
    }

    /// `effects.puts: function (host: Ref Host, text: Ref Str)`, with the
    /// hidden place before each reader.
    fn puts(&mut self, host: GlobalId) -> GlobalId {
        let [c, reader] = hidden_reader(self, "host", |mem| mem.m.b.global(host));
        let str_type = self.m.str_type;
        let [d, text] = hidden_reader(self, "text", |mem| mem.m.b.global(str_type));
        let unit = self.unit();
        let ty = self.m.b.pi(&[c, reader, d, text], unit);
        let id = self
            .m
            .b
            .declare_global("puts", ty, None, Unfold::Opaque, GlobalKind::Extern);
        self.names.insert(id, "effects.puts".to_string());
        id
    }

    /// `main = function (host: Ref Host) { body }`, the body under
    /// [c, host].
    fn main(&mut self, host: GlobalId, body: TermId) -> GlobalId {
        let own = hidden_reader(self, "host", |mem| mem.m.b.global(host));
        let unit = self.unit();
        let ty = self.m.b.pi(&own, unit);
        let own = hidden_reader(self, "host", |mem| mem.m.b.global(host));
        let lam = self.m.b.lam(&own, body);
        self.define("main", ty, lam)
    }

    fn lower_main(mut self, main: GlobalId) -> Result<Program, Vec<LowerError>> {
        let mut levels = self.m.b.level_graph();
        let mut cx = self.m.b.take_cx();
        let b = &self.m.b;
        let names = |name: Name| b.text(name);
        let qualified = self.names.clone();
        let global_name = move |id: GlobalId| qualified.get(&id).cloned().unwrap_or_default();
        lower(
            &mut cx,
            &mut levels,
            &CheckInfo::default(),
            &names,
            &global_name,
            main,
            Target::Arm64Apple,
        )
    }
}

/// `puts(host, text)` under [c, host], `text` a string literal.
fn puts_call(mem: &mut Mem, puts: GlobalId, text: &str) -> TermId {
    let head = mem.m.b.global(puts);
    let c = mem.m.b.var(1);
    let host = mem.m.b.var(0);
    let fixed = mem.m.b.place(Place::Static);
    let d = mem.m.b.place_term(fixed);
    let text = mem.m.b.str_lit(text);
    mem.m.b.app(head, &[c, host, d, text])
}

#[test]
fn main_lends_the_host_and_is_the_c_main_of_a_program_that_runs() {
    // main = function (host: Ref Host) { puts(host, text = "hello"); }
    // In the core `host` has a hidden place before it; neither has a leaf,
    // so `main` takes nothing, and the program runs from it (`lang.md` 4.2
    // and 5).
    with_big_stack(|| {
        let mut mem = Mem::new();
        let host = mem.host();
        let puts = mem.puts(host);
        let call = puts_call(&mut mem, puts, "hello");
        let unit = mem.unit();
        let unit_value = mem.m.b.ctor(mem.unit_ctor());
        let body = mem.m.b.let_in("_", unit, call, unit_value);
        let main = mem.main(host, body);
        let program = lowered(mem.lower_main(main));
        let entry = program.main.expect("the program has a main");
        let f = program
            .function(entry)
            .expect("main is a function of the program");
        assert!(f.blocks[0].params.is_empty());
        assert!(f.results.is_empty());
        let puts = &program.symbols[0];
        assert_eq!(puts.name, "puts");
        assert_eq!(puts.params, vec![lus_backend::rir::CType::ConstPtr]);
        let outcome = run(&program, Target::Arm64Apple, Steps::DEFAULT)
            .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
        assert_eq!(outcome.output, b"hello\n");
        assert_eq!(outcome.exit, 0);
        for facts in [true, false] {
            let emitted = emit(&program, Target::X8664Linux, EmitOptions { facts })
                .unwrap_or_else(|error| panic!("the program is emitted: {error:?}"));
            assert!(emitted.contains("define noundef i32 @main()"), "{emitted}");
        }
    });
}

/// Builds the type and the value of a `main` over `Host`.
type Shape = fn(&mut Mem, GlobalId) -> (TermId, TermId);

#[test]
fn a_main_that_does_not_lend_the_host_over_a_cell_of_its_own_is_refused() {
    // `function (host: Ref Const Host)`, a reader of static data;
    // `function (c: 0 Place, host: Mut(Host, c))`; and
    // `function (c: 0 Place, host: Ref(Host, c)) -> u64`: none is the type
    // of `main` (LUS6005).
    let shapes: [Shape; 3] = [
        |mem, host| {
            let token = mem.m.b.global(host);
            let fixed = mem.m.b.place(Place::Static);
            let lent = mem.m.b.ref_ty(token, fixed);
            let binder = mem.m.b.written(Written::None, "host", lent);
            let unit = mem.unit();
            let ty = mem.m.b.pi(&[binder], unit);
            let token = mem.m.b.global(host);
            let fixed = mem.m.b.place(Place::Static);
            let lent = mem.m.b.ref_ty(token, fixed);
            let binder = mem.m.b.written(Written::None, "host", lent);
            let unit_value = mem.m.b.ctor(mem.unit_ctor());
            (ty, mem.m.b.lam(&[binder], unit_value))
        },
        |mem, host| {
            let binders = |mem: &mut Mem| {
                let place = mem.m.place_ty;
                let cell = mem.m.b.implicit(Mark::Erased, "c", place);
                let token = mem.m.b.global(host);
                let at = mem.m.b.abstract_place(0);
                let lent = mem.m.b.mut_ty(token, at);
                let writer = mem.m.b.written(Written::None, "host", lent);
                [cell, writer]
            };
            let own = binders(mem);
            let unit = mem.unit();
            let ty = mem.m.b.pi(&own, unit);
            let own = binders(mem);
            let unit_value = mem.m.b.ctor(mem.unit_ctor());
            (ty, mem.m.b.lam(&own, unit_value))
        },
        |mem, host| {
            let own = hidden_reader(mem, "host", |mem| mem.m.b.global(host));
            let word = mem.word();
            let ty = mem.m.b.pi(&own, word);
            let own = hidden_reader(mem, "host", |mem| mem.m.b.global(host));
            let zero = mem.m.b.u64_lit(0);
            (ty, mem.m.b.lam(&own, zero))
        },
    ];
    for shape in shapes {
        with_big_stack(move || {
            let mut mem = Mem::new();
            let host = mem.host();
            let (ty, lam) = shape(&mut mem, host);
            let main = mem.define("main", ty, lam);
            let Err(errors) = mem.lower_main(main) else {
                panic!("the lowering gave a program");
            };
            let codes: Vec<u16> = errors.iter().map(LowerError::code).collect();
            assert_eq!(codes, vec![6005], "{errors:?}");
        });
    }
}

/// `name = function (a: 0 Place, p: Ptr(T, region, whole, a)) -> result { body }`.
fn over_a_pointer(
    mem: &mut Mem,
    name: &str,
    elem: TermId,
    region: GlobalId,
    result: TermId,
    body: TermId,
) -> GlobalId {
    let binders = |mem: &mut Mem| {
        let place = mem.m.place_ty;
        let a = mem.m.b.written(Written::Ghost, "a", place);
        let alloc = mem.m.b.var(0);
        let ptr = mem.m.ptr_of(elem, region, alloc);
        let p = mem.m.b.written(Written::None, "p", ptr);
        vec![a, p]
    };
    let own = binders(mem);
    let ty = mem.m.b.pi(&own, result);
    let own = binders(mem);
    let lam = mem.m.b.lam(&own, body);
    mem.define(name, ty, lam)
}

#[test]
fn a_read_and_a_write_through_a_static_pointer_are_volatile_and_a_heap_one_not() {
    // get = function (a: 0 Place, p: Ptr(u64, region, whole, a)) -> u64 {
    //     p.deref = 3; p.deref }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let mut roots = Vec::new();
        for (name, region) in [("device", mem.m.static_region), ("cell", mem.m.heap)] {
            let p = mem.m.b.cell(1);
            let at = mem.m.b.val_place(p);
            let read = mem.m.b.read(at);
            let p = mem.m.b.cell(0);
            let at = mem.m.b.val_place(p);
            let three = mem.m.b.u64_lit(3);
            let write = mem.m.b.write(at, three);
            let body = mem.then(write, read);
            let word = mem.word();
            let result = mem.word();
            roots.push(over_a_pointer(&mut mem, name, word, region, result, body));
        }
        let program = lowered(mem.lower(&roots));
        let device = function(&program, "hand_ddevice");
        assert_eq!(param_types(device), vec![Ty::Ptr]);
        assert!(
            ops_of(device)
                .iter()
                .any(|op| matches!(op, Op::Load { volatile: true, .. }))
        );
        assert!(
            ops_of(device)
                .iter()
                .any(|op| matches!(op, Op::Store { volatile: true, .. }))
        );
        let cell = function(&program, "hand_dcell");
        assert!(ops_of(cell).iter().all(|op| !matches!(
            op,
            Op::Load { volatile: true, .. } | Op::Store { volatile: true, .. }
        )));
        assert!(ops_of(cell).iter().all(|op| !matches!(op, Op::Slot(_))));
    });
}

#[test]
fn a_field_through_a_pointer_is_a_field_address_and_one_load() {
    // Pair = type { mk(a: u64, b: u64) };
    // second = function (a: 0 Place, p: Ptr(Pair, heap, whole, a)) -> u64 { p.deref.b }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let pair = mem.m.b.declare_type("Pair", &[], &[]);
        let word = mem.word();
        let a = mem.m.b.written(Written::None, "a", word);
        let word = mem.word();
        let b = mem.m.b.written(Written::None, "b", word);
        mem.m.b.declare_ctor(pair, "mk", &[a, b], &[]);
        let p = mem.m.b.cell(0);
        let at = mem.m.b.val_place(p);
        let field = mem.m.b.proj_place(at, 1, "b");
        let body = mem.m.b.read(field);
        let elem = mem.m.b.type_con(pair);
        let result = mem.word();
        let heap = mem.m.heap;
        let root = over_a_pointer(&mut mem, "second", elem, heap, result, body);
        let program = lowered(mem.lower(&[root]));
        let second = function(&program, "hand_dsecond");
        let ops = ops_of(second);
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::FieldAddr { field: 1, .. })),
            "{ops:?}"
        );
        assert_eq!(count_ops(second, |op| matches!(op, Op::Load { .. })), 1);
    });
}

#[test]
fn a_lend_of_static_data_that_is_no_string_has_no_emitter() {
    // f = function (x: u64) -> u64 { r: Ref(u64, static) = ref <static>; x }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let x = mem.m.b.var(1);
        let word = mem.word();
        let fixed = mem.m.b.place(Place::Static);
        let ty = mem.m.b.ref_ty(word, fixed);
        let fixed = mem.m.b.place(Place::Static);
        let lend = mem.m.b.lend(LendKind::Ref, fixed);
        let body = mem.m.b.let_in("r", ty, lend, x);
        let root = mem.of_word("f", body);
        let Err(errors) = mem.lower(&[root]) else {
            panic!("the lowering gave a program");
        };
        let codes: Vec<u16> = errors.iter().map(LowerError::code).collect();
        assert_eq!(codes, vec![9004], "{errors:?}");
    });
}

#[test]
fn a_string_literal_is_the_address_of_its_bytes() {
    // f = function (x: u64) -> u64 { text = "hi"; x }: a `Ref Const Str`
    // is one address (`lang.md` 5).
    with_big_stack(|| {
        let mut mem = Mem::new();
        let x = mem.m.b.var(1);
        let str_ty = mem.m.b.global(mem.m.str_type);
        let fixed = mem.m.b.place(Place::Static);
        let ty = mem.m.b.ref_ty(str_ty, fixed);
        let text = mem.m.b.str_lit("hi");
        let body = mem.m.b.let_in("text", ty, text, x);
        let root = mem.of_word("f", body);
        let program = lowered(mem.lower(&[root]));
        let f = function(&program, "hand_df");
        assert!(ops_of(f).iter().any(|op| matches!(op, Op::ConstString(_))));
    });
}

#[test]
fn a_repeat_of_empty_cells_stores_nothing() {
    // f = function (x: u64) -> u64 {
    //     buf: Array(u64, 2) = [.Uninit; 2]; mut buf[0] = x; mut buf[1] = 4; buf[0] }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let read = mem.read_at(2, 0);
        let four = mem.m.b.u64_lit(4);
        let second = mem.write_at(1, 1, four);
        let body = mem.then(second, read);
        let x = mem.m.b.var(1);
        let first = mem.write_at(0, 0, x);
        let body = mem.then(first, body);
        let word = mem.word();
        let uninit = mem.m.b.ctor(mem.m.uninit);
        let word_again = mem.word();
        let uninit = mem.m.b.app(uninit, &[word_again]);
        let two = mem.m.b.nat_lit(2);
        let empty = mem.m.b.repeat(word, uninit, two);
        let ty = mem.words(2);
        let body = mem.m.b.let_in("buf", ty, empty, body);
        let root = mem.of_word("f", body);
        let program = lowered(mem.lower(&[root]));
        assert_eq!(call_root(&program, "hand_df", &[8]), vec![8]);
        let f = function(&program, "hand_df");
        assert_eq!(count_ops(f, |op| matches!(op, Op::Store { .. })), 2);
    });
}

#[test]
fn a_repeat_written_through_a_mut_of_a_length_that_runs_is_a_loop_to_that_count() {
    // fill = function (c: 0 Place, n: u64, p: Mut(Array(u64, nat(n)), c), v: u64) {
    //     p.deref = [v; nat(n)] }
    // f = function (x: u64) -> u64 {
    //     buf: Array(u64, 3) = [0; 3]; fill(buf, 3, mut buf, x); buf[2] }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let binders = |mem: &mut Mem| {
            let place = mem.m.place_ty;
            let c = mem.m.b.written(Written::Ghost, "c", place);
            let word = mem.word();
            let n = mem.m.b.written(Written::None, "n", word);
            let head = mem.m.b.global(mem.nat);
            let nv = mem.m.b.var(0);
            let length = mem.m.b.app(head, &[nv]);
            let word = mem.word();
            let array = mem.m.b.array(word, length);
            let at = mem.m.b.abstract_place(1);
            let lent = mem.m.b.mut_ty(array, at);
            let p = mem.m.b.written(Written::None, "p", lent);
            let word = mem.word();
            let v = mem.m.b.written(Written::None, "v", word);
            vec![c, n, p, v]
        };
        let own = binders(&mut mem);
        let unit = mem.unit();
        let ty = mem.m.b.pi(&own, unit);
        let own = binders(&mut mem);
        let p = mem.m.b.cell(1);
        let at = mem.m.b.val_place(p);
        let head = mem.m.b.global(mem.nat);
        let nv = mem.m.b.var(2);
        let length = mem.m.b.app(head, &[nv]);
        let word = mem.word();
        let v = mem.m.b.var(0);
        let items = mem.m.b.repeat(word, v, length);
        let write = mem.m.b.write(at, items);
        let lam = mem.m.b.lam(&own, write);
        let fill = mem.define("fill", ty, lam);

        // Under [x, buf], and the read under the statement too.
        let read = mem.read_at(1, 2);
        let head = mem.m.b.global(fill);
        let buf = mem.m.b.cell(0);
        let place = mem.m.b.place_term(buf);
        let three = mem.m.b.u64_lit(3);
        let buf = mem.m.b.cell(0);
        let lend = mem.m.b.lend(LendKind::Mut, buf);
        let x = mem.m.b.var(1);
        let call = mem.m.b.app(head, &[place, three, lend, x]);
        let body = mem.then(call, read);
        let word = mem.word();
        let zero = mem.m.b.u64_lit(0);
        let three = mem.m.b.nat_lit(3);
        let zeros = mem.m.b.repeat(word, zero, three);
        let ty = mem.words(3);
        let body = mem.m.b.let_in("buf", ty, zeros, body);
        let root = mem.of_word("f", body);
        let program = lowered(mem.lower(&[root]));
        for facts in [true, false] {
            let emitted = emit(&program, Target::X8664Linux, EmitOptions { facts });
            assert!(emitted.is_ok(), "{emitted:?}");
        }
        assert_eq!(call_root(&program, "hand_df", &[6]), vec![6]);
        let fill = function(&program, "hand_dfill");
        assert_eq!(param_types(fill), vec![Ty::I64, Ty::Ptr, Ty::I64]);
        assert_eq!(count_ops(fill, |op| matches!(op, Op::Store { .. })), 1);
        assert!(ops_of(fill).iter().any(|op| matches!(
            op,
            Op::ElemAddr {
                in_bounds: true,
                ..
            }
        )));
    });
}

#[test]
fn a_parameter_indexed_where_the_index_runs_gets_a_slot() {
    // pick = function (buf: Array(u64, 2), i: u64, ok: 0 Lt(nat(i), 2)) -> u64 { buf[i] }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let binders = |mem: &mut Mem| {
            let array = mem.words(2);
            let buf = mem.m.b.written(Written::None, "buf", array);
            let word = mem.word();
            let i = mem.m.b.written(Written::None, "i", word);
            let head = mem.m.b.global(mem.nat);
            let iv = mem.m.b.var(0);
            let of = mem.m.b.app(head, &[iv]);
            let two = mem.m.b.nat_lit(2);
            let lt = mem.m.b.global(mem.lt);
            let fact = mem.m.b.app(lt, &[of, two]);
            let ok = mem.m.b.written(Written::Ghost, "ok", fact);
            vec![buf, i, ok]
        };
        let own = binders(&mut mem);
        let word = mem.word();
        let ty = mem.m.b.pi(&own, word);
        let own = binders(&mut mem);
        let cell = mem.m.b.cell(2);
        let i = mem.m.b.var(1);
        let at = mem.m.b.index_place(cell, i);
        let read = mem.m.b.read(at);
        let lam = mem.m.b.lam(&own, read);
        let pick = mem.define("pick", ty, lam);
        let program = lowered(mem.lower(&[pick]));
        let pick = function(&program, "hand_dpick");
        assert_eq!(param_types(pick), vec![Ty::I64, Ty::I64, Ty::I64]);
        assert_eq!(count_ops(pick, |op| matches!(op, Op::Slot(_))), 1);
        assert_eq!(call_root(&program, "hand_dpick", &[4, 9, 1]), vec![9]);
        assert_eq!(call_root(&program, "hand_dpick", &[4, 9, 0]), vec![4]);
    });
}

#[test]
fn a_field_of_a_branch_indexed_where_the_index_runs_gets_a_slot() {
    // pick = function (i: u64, ok: 0 Lt(nat(i), 2), pair: (a: Array(u64, 2), n: u64)) -> u64 {
    //     match pair { (a, n) { a[i] } } }
    with_big_stack(|| {
        let mut mem = Mem::new();
        let binders = |mem: &mut Mem| {
            let word = mem.word();
            let i = mem.m.b.written(Written::None, "i", word);
            let head = mem.m.b.global(mem.nat);
            let iv = mem.m.b.var(0);
            let of = mem.m.b.app(head, &[iv]);
            let two = mem.m.b.nat_lit(2);
            let lt = mem.m.b.global(mem.lt);
            let fact = mem.m.b.app(lt, &[of, two]);
            let ok = mem.m.b.written(Written::Ghost, "ok", fact);
            let array = mem.words(2);
            let a = mem.m.b.written(Written::None, "a", array);
            let word = mem.word();
            let n = mem.m.b.written(Written::None, "n", word);
            let record = mem.m.b.tuple_ty(&[a, n]);
            let pair = mem.m.b.written(Written::None, "pair", record);
            vec![i, ok, pair]
        };
        let own = binders(&mut mem);
        let word = mem.word();
        let ty = mem.m.b.pi(&own, word);
        let own = binders(&mut mem);
        // Under [i, ok, pair, a, n].
        let a = mem.m.b.cell(1);
        let i = mem.m.b.var(4);
        let at = mem.m.b.index_place(a, i);
        let read = mem.m.b.read(at);
        let scrutinee = mem.m.b.var(0);
        let motive = mem.word();
        let arms = [Arm {
            ctor: None,
            names: &["a", "n"],
            body: read,
        }];
        let found = mem
            .m
            .b
            .match_full(scrutinee, None, "pair", motive, &arms, None);
        let lam = mem.m.b.lam(&own, found);
        let pick = mem.define("pick", ty, lam);
        let program = lowered(mem.lower(&[pick]));
        let pick = function(&program, "hand_dpick");
        assert_eq!(param_types(pick), vec![Ty::I64; 4]);
        assert_eq!(count_ops(pick, |op| matches!(op, Op::Slot(_))), 1);
        assert_eq!(call_root(&program, "hand_dpick", &[1, 4, 9, 5]), vec![9]);
        assert_eq!(call_root(&program, "hand_dpick", &[0, 4, 9, 5]), vec![4]);
    });
}

// ---- `main` where the library lends ---------------------------------------------

#[test]
fn a_main_that_takes_a_reader_of_the_host_still_lowers() {
    // main = function (host: Ref Host) { }: where the library declares no
    // `Ref`, the `Host` is lent, over a cell a hidden erased binder names.
    with_big_stack(|| {
        let mut mem = Mem::new();
        let one = mem.m.b.sort_of(SortClass::One);
        let host = mem.m.b.declare("Host", one);
        mem.m.b.signature.builtins_mut().host = Some(host);
        assert!(mem.m.b.signature.builtins().ref_type.is_none());
        let binders = |mem: &mut Mem| {
            let place = mem.m.place_ty;
            let cell = mem.m.b.written(Written::Ghost, "c", place);
            let (held, over) = (mem.m.b.global(host), mem.m.b.abstract_place(0));
            let reader = mem.m.b.ref_ty(held, over);
            let host = mem.m.b.written(Written::None, "host", reader);
            vec![cell, host]
        };
        let own = binders(&mut mem);
        let unit = mem.unit();
        let ty = mem.m.b.pi(&own, unit);
        let own = binders(&mut mem);
        let done = mem.m.b.ctor(mem.unit_ctor());
        let lam = mem.m.b.lam(&own, done);
        let main = mem.define("main", ty, lam);

        let mut levels = mem.m.b.level_graph();
        let mut cx = mem.m.b.take_cx();
        let b = &mem.m.b;
        let names = |name: Name| b.text(name);
        let program = lowered(lower(
            &mut cx,
            &mut levels,
            &CheckInfo::default(),
            &names,
            &|_| "hand.main".to_string(),
            main,
            Target::Arm64Apple,
        ));
        let main = function(&program, "hand_dmain");
        assert_eq!(
            program.main,
            Some(FuncId::new(function_index(&program, "hand_dmain")))
        );
        assert!(param_types(main).is_empty());
        assert!(main.results.is_empty());
        let outcome = run(&program, Target::Arm64Apple, Steps::DEFAULT)
            .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
        assert_eq!(outcome.exit, 0);
    });
}
