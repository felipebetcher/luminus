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
use lus_backend::lower::{LowerError, lower};
use lus_backend::rir::interp::{InterpError, Steps, run};
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{End, Function, Lay, Op, Program, Ty};
use lus_core::check::CheckInfo;
use lus_core::eval::Cx;
use lus_core::ids::{CtorId, GlobalId, Ix, LetId, Mark, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{
    Binder, BranchData, DecidedData, FixData, FixKind, LetData, MatchData, Range, Term, Unfold,
};
use lus_core::term::{PiClass, Written};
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
#[ignore = "LATER: B2"]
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
#[ignore = "LATER: B2"]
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
#[ignore = "LATER: B2"]
fn hello_and_rc_main_are_among_the_programs() {
    let found = cases();
    for name in ["hello", "rc_main"] {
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
#[ignore = "LATER: M1"]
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

    /// A binding with the mark usage would have inferred for it.
    fn let_in(&mut self, mark: Mark, ty: TermId, value: TermId, body: TermId) -> TermId {
        let id: LetId = self.cx.store_mut().add_let(LetData {
            name: Name(0),
            ty,
            written: Written::None,
            twin_of: None,
            value,
            body,
        });
        let at = id.index() as usize;
        if self.info.let_marks.len() <= at {
            self.info.let_marks.resize(at + 1, Mark::Erased);
        }
        self.info.let_marks[at] = mark;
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
    /// `world`.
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
            "prelude", "machine", "effects", "memory", "pool", "chain", "vec", "rc",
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

/// What a program prints and the status it ends with.
fn ran(program: &Program) -> (String, i32) {
    match run(program, Target::Arm64Apple, Steps::DEFAULT) {
        Ok(outcome) => (
            String::from_utf8_lossy(&outcome.output).into_owned(),
            outcome.exit,
        ),
        Err(error) => panic!("the interpreter stopped: {error}"),
    }
}

#[test]
#[ignore = "LATER: B2"]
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
#[ignore = "LATER: B2"]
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
        let at = fix.index() as usize;
        if hand.info.loop_marks.len() <= at {
            hand.info.loop_marks.resize(at + 1, Vec::new());
        }
        hand.info.loop_marks[at] = Vec::new();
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
#[ignore = "LATER: B2"]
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
        let at = fix.index() as usize;
        if hand.info.loop_marks.len() <= at {
            hand.info.loop_marks.resize(at + 1, Vec::new());
        }
        hand.info.loop_marks[at] = vec![Mark::Many, Mark::Many];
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
#[ignore = "LATER: B2"]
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
#[ignore = "LATER: B2"]
fn a_match_out_of_tail_position_meets_in_a_join_block() {
    with_hand(|hand| {
        // world = match ...; world
        let world_ty = hand.world();
        let value = match_on_dec(hand, 0);
        let rest = hand.var(0);
        let body = hand.let_in(Mark::One, world_ty, value, rest);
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
#[ignore = "LATER: B2"]
fn a_lambda_with_one_capture_takes_it_first_and_is_called_by_its_address() {
    with_hand(|hand| {
        let apply = define_apply(hand);
        // k: u64 = 7; r: u64 = apply(5, function (* y: u64) { k });
        // exit(world, r). Under [world, k, y], k is 1.
        let captured = hand.var(1);
        let word = hand.u64();
        let lambda = hand.lam(&[Hand::binder(Mark::Many, word)], captured);
        let head = hand.add(Term::Global(apply));
        let five = hand.lit(5);
        let call = hand.app(head, &[five, lambda]);
        let world = hand.var(2);
        let r = hand.var(0);
        let exit = hand.call("effects.exit", &[world, r]);
        let word = hand.u64();
        let inner = hand.let_in(Mark::Many, word, call, exit);
        let word = hand.u64();
        let seven = hand.lit(7);
        let body = hand.let_in(Mark::Many, word, seven, inner);
        let main = hand.main(body);
        let program = lowered(hand.lower(main));

        let lambda = function(&program, "hand_dmain_dlambda_d");
        assert_eq!(param_types(lambda), vec![Ty::I64, Ty::I64]);
        assert_eq!(lambda.results, vec![Ty::I64]);
        // It gives back its first parameter, the capture.
        let capture = lambda.blocks[0].params[0].0;
        assert_eq!(lambda.blocks[0].end, End::Return(vec![capture]));

        // `apply` is an instance of its own for the closure: its own
        // parameter, then the address, then the capture.
        let apply = function(&program, "hand_dapply");
        assert_eq!(param_types(apply), vec![Ty::I64, Ty::Code, Ty::I64]);
        let x = apply.blocks[0].params[0].0;
        let code = apply.blocks[0].params[1].0;
        let held = apply.blocks[0].params[2].0;
        let wanted = Op::CallCode {
            code,
            params: vec![Ty::I64, Ty::I64],
            results: vec![Ty::I64],
            args: vec![held, x],
        };
        assert!(
            apply.blocks[0].insts.iter().any(|inst| inst.op == wanted),
            "{:?}",
            apply.blocks[0].insts
        );
        let main = function(&program, "hand_dmain");
        let lambda_id = function_index(&program, "hand_dmain_dlambda_d");
        assert!(main.blocks[0].insts.iter().any(|inst| matches!(
            inst.op,
            Op::ConstCode(func) if func.index() == lambda_id
        )));
        assert_eq!(ran(&program), (String::new(), 7));
    });
}

#[test]
#[ignore = "LATER: B2"]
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
#[ignore = "LATER: B2"]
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
        let inner = hand.let_in(Mark::Many, ptr_word, field, world);
        let body = hand.let_in(Mark::Many, ptr_rec, null, inner);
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
#[ignore = "LATER: B2"]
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
    let body = hand.let_in(Mark::Many, word, hole, world);
    let world = hand.world();
    let lam = hand.lam(&[Hand::binder(Mark::One, world)], body);
    hand.set_body(id, lam);
    id
}

#[test]
#[ignore = "LATER: B2"]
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
#[ignore = "LATER: B2"]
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
        let body = hand.let_in(Mark::One, world_ty, call, rest);
        let main = hand.main(body);
        let Err(errors) = hand.lower(main) else {
            panic!("the holes were lowered");
        };
        let codes: Vec<u16> = errors.iter().map(LowerError::code).collect();
        assert_eq!(codes, vec![9003, 9003], "{errors:?}");
    });
}

#[test]
#[ignore = "LATER: B2"]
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
        let body = hand.let_in(Mark::Many, ty, value, world);
        let main = hand.main(body);
        let Err(errors) = hand.lower(main) else {
            panic!("a List was laid out");
        };
        let codes: Vec<u16> = errors.iter().map(LowerError::code).collect();
        assert_eq!(codes, vec![6002], "{errors:?}");
    });
}

#[test]
#[ignore = "LATER: B2"]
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
        let body = hand.let_in(Mark::Many, word, own, library);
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
