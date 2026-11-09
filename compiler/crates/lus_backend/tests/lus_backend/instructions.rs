//! The instructions of the library that the backend has in its table
//! (`lang.md` 5), on core terms made by hand with `lus_core::testing`: the
//! atomic instructions of `atomic.lus` (`lang.md` 4.10), `spawn` and `join`
//! of `threads.lus` (`lang.md` 4.2), the registers of `device.lus`
//! (`lang.md` 4.2), `resolve` of `prophecy.lus` (`lang.md` 4.9), the numbers
//! of addresses of `memory.lus`, the bytes of `bytes.lus` (`lang.md` 2.10)
//! and the integers of `fixed_integers.lus` (`lang.md` 2.11).
//!
//! The programs are written in the core with no library under them. `u64`,
//! `Pointer`, a token, a fact and `Decision` are declared here, and each extern of the
//! library is declared under its qualified name, and is that name of the
//! table of the library, with the binders its file gives it, in order, since the table reads an argument by its place. The
//! type of a binder that is not in the program is the simplest there is: a
//! token is a `Token`, and what is erased is a `Fact`.
//!
//! Each root is lowered at its one instance. A `start` written in the text
//! form of the runtime IR calls the roots and ends with a status, and that
//! program is run both ways: by the interpreter of the runtime IR, and built
//! by `clang` at `-O0` and at `-O2`, with the facts of the proofs and without
//! them. The two have to agree.
//!
//! The rows of `bytes.lus` are planned with the types a call gives them and
//! written into a `main` by hand, and that program is run both ways.

use lus_kernel::Checked;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, OptLevel, run as run_built};
use lus_backend::layout::Target;
use lus_backend::llvm::{Dialect, EmitOptions, emit, emit_for};
use lus_backend::lower::erase::Presence;
use lus_backend::lower::externs::{ExternArg, ExternCall, Externs, Plan};
use lus_backend::lower::leaves::Leaves;
use lus_backend::lower::{Entries, LowerError, lower_entries};
use lus_backend::rir::build::FunctionBuilder;
use lus_backend::rir::interp::{InterpError, Steps, Strict, run_with};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{
    BlockId, CArg, CType, CheckedOp, Compare, CtorDef, End, Function, IntOp, Lay, Op, Order,
    Program, Rmw, Ty, ValueId, VariantId, Wrap,
};
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::region::Region;
use lus_core::testing::{Builder, Scope};
use lus_core::value::{Env, Value};
use lus_term::check::{CheckInfo, Kind};
use lus_term::ids::{Class, CtorId, GlobalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::term::{Binder, SortClass, Written};
use lus_testkit::with_big_stack;

// ---- the fixture ------------------------------------------------------------------

/// What a binder of a declaration is.
#[derive(Clone, Copy)]
enum Is {
    /// `u64`.
    Word,
    /// `Pointer(u64)`.
    Cell,
    /// `const MemoryOrder`, a key.
    Order,
    /// `const ReadModifyWrite`, the key of an update in place.
    Rmw,
    /// `ghost Fact`: erased.
    Erased,
    /// `Token`: counted, and nothing in the program.
    Token,
    /// A type written by the test, under the binders before it.
    Of(TermId),
}

/// A program written from nothing: the builder, and the qualified name of
/// each global.
struct Hand {
    b: Builder,
    names: BTreeMap<GlobalId, String>,
    /// `Integer` of `fixed_integers.lus`, the former of the integer types, and
    /// the types of its keys, `Sign` and `Width`, with their constructors
    /// by name.
    integer: GlobalId,
    sign: TypeConId,
    width: TypeConId,
    keys: BTreeMap<&'static str, CtorId>,
    /// `u64`, which is `FixedInteger(.Unsigned, .Bits64)`.
    word: TermId,
    /// `Pointer`, the former.
    reference: GlobalId,
    /// `Token`.
    token: TermId,
    /// `Fact`, and `fact`, the one value of it a test names.
    fact_ty: TermId,
    fact: GlobalId,
    /// `Decision = type { Yes, No }`.
    dec: TypeConId,
    yes: CtorId,
    no: CtorId,
    /// `MemoryOrder` of `atomic.lus`, and its constructors by name.
    order: TypeConId,
    orders: BTreeMap<&'static str, CtorId>,
    /// `ReadModifyWrite` of `atomic.lus`, and its constructors by name.
    rmw: TypeConId,
    rmws: BTreeMap<&'static str, CtorId>,
    /// `Result = type (T: Type, E: Type) { Ok(value: T), Error(reason: E) }`.
    result: TypeConId,
}

impl Hand {
    fn new() -> Hand {
        let mut b = Builder::new();
        let mut names = BTreeMap::new();
        let sign = b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let width = b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let mut keys = BTreeMap::new();
        for name in ["Unsigned", "Signed"] {
            keys.insert(name, b.declare_ctor(sign, name, &[], &[]));
        }
        for name in ["Bits8", "Bits16", "Bits32", "Bits64"] {
            keys.insert(name, b.declare_ctor(width, name, &[], &[]));
        }
        // extern Integer: function (sign: Sign, width: Width) -> free Type;
        let (sign_ty, width_ty) = (b.type_con(sign), b.type_con(width));
        let params = [
            b.written(Written::None, "sign", sign_ty),
            b.written(Written::None, "width", width_ty),
        ];
        let many = b.sort_of(SortClass::Many);
        let former_ty = b.pi(&params, many);
        let integer = b.declare("FixedInteger", former_ty);
        names.insert(integer, "fixed_integers.FixedInteger".to_string());
        let head = b.global(integer);
        let word_keys = [b.ctor(keys["Unsigned"]), b.ctor(keys["Bits64"])];
        let word = b.app(head, &word_keys);
        // extern Pointer: function (T: Type) -> free Type;
        let sort = b.sort();
        let param = b.written(Written::None, "T", sort);
        let many = b.sort_of(SortClass::Many);
        let ty = b.pi(&[param], many);
        let reference = b.declare("Pointer", ty);
        names.insert(reference, "memory.Pointer".to_string());
        let tracked = b.sort_of(SortClass::Tracked);
        let token_id = b.declare("Token", tracked);
        let token = b.global(token_id);
        let zero = b.sort_of(SortClass::Zero);
        let fact_id = b.declare("Fact", zero);
        let fact_ty = b.global(fact_id);
        let fact = b.declare("fact", fact_ty);
        let dec = b.declare_type_of("Decision", &[], &[], Some(Class::Many));
        let yes = b.declare_ctor(dec, "Yes", &[], &[]);
        let no = b.declare_ctor(dec, "No", &[], &[]);
        let order = b.declare_type_of("Order", &[], &[], Some(Class::Zero));
        let mut orders = BTreeMap::new();
        for name in [
            "Relaxed",
            "Acquire",
            "Release",
            "AcquireRelease",
            "Sequential",
        ] {
            orders.insert(name, b.declare_ctor(order, name, &[], &[]));
        }
        let rmw = b.declare_type_of("ReadModifyWrite", &[], &[], Some(Class::Zero));
        let mut rmws = BTreeMap::new();
        for name in ["Sum", "Difference"] {
            rmws.insert(name, b.declare_ctor(rmw, name, &[], &[]));
        }
        let (sort, other) = (b.sort(), b.sort());
        let (value_ty, reason_ty) = (b.erased("T", sort), b.erased("E", other));
        let result = b.declare_type("Result", &[value_ty, reason_ty], &[]);
        let under = b.var(1);
        let value = b.written(Written::None, "value", under);
        b.declare_ctor(result, "Ok", &[value], &[]);
        let under = b.var(0);
        let reason = b.written(Written::None, "reason", under);
        b.declare_ctor(result, "Error", &[reason], &[]);
        // The checker gives a declared type a size when it is in the
        // backend's table (`lang.md` 3.3): `Integer` at a closed width, and
        // `Pointer`.
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersFixedInteger, Found::Global(integer));
        builtins.set(Known::FixedIntegersSign, Found::Type(sign));
        builtins.set(
            Known::FixedIntegersSignUnsigned,
            Found::Ctor(keys["Unsigned"]),
        );
        builtins.set(Known::FixedIntegersSignSigned, Found::Ctor(keys["Signed"]));
        builtins.set(Known::FixedIntegersWidth, Found::Type(width));
        builtins.set_all(
            Known::WIDTHS,
            ["Bits8", "Bits16", "Bits32", "Bits64"].map(|name| Found::Ctor(keys[name])),
        );
        builtins.set(Known::MemoryPointer, Found::Global(reference));
        Hand {
            b,
            names,
            integer,
            sign,
            width,
            keys,
            word,
            reference,
            token,
            fact_ty,
            fact,
            dec,
            yes,
            no,
            order,
            orders,
            rmw,
            rmws,
            result,
        }
    }

    /// `Result(value, reason)`.
    fn result_of(&mut self, value: TermId, reason: TermId) -> TermId {
        let head = self.b.type_con(self.result);
        self.b.app(head, &[value, reason])
    }

    /// `Pointer(ty)`.
    fn ref_of(&mut self, ty: TermId) -> TermId {
        let head = self.b.global(self.reference);
        self.b.app(head, &[ty])
    }

    /// `Decision`.
    fn dec_ty(&mut self) -> TermId {
        self.b.type_con(self.dec)
    }

    /// The order of this name, a value.
    fn order_of(&mut self, name: &str) -> TermId {
        let ctor = *self.orders.get(name).expect("an order");
        self.b.ctor(ctor)
    }

    /// The operation of an update in place, `.Difference` or `.Sum`, a value.
    fn rmw_of(&mut self, sub: bool) -> TermId {
        let ctor = *self
            .rmws
            .get(if sub { "Difference" } else { "Sum" })
            .expect("an operation");
        self.b.ctor(ctor)
    }

    /// The value of a fact, for an argument that is erased.
    fn erased(&mut self) -> TermId {
        self.b.global(self.fact)
    }

    /// One binder.
    fn binder(&mut self, name: &str, is: Is) -> Binder {
        match is {
            Is::Word => self.b.written(Written::None, name, self.word),
            Is::Cell => {
                let ty = self.ref_of(self.word);
                self.b.written(Written::None, name, ty)
            }
            Is::Order => {
                let ty = self.b.type_con(self.order);
                let mut binder = self.b.written(Written::None, name, ty);
                binder.key = true;
                binder
            }
            Is::Rmw => {
                let ty = self.b.type_con(self.rmw);
                let mut binder = self.b.written(Written::None, name, ty);
                binder.key = true;
                binder
            }
            Is::Erased => self.b.erased(name, self.fact_ty),
            Is::Token => self.b.written(Written::None, name, self.token),
            Is::Of(ty) => self.b.written(Written::None, name, ty),
        }
    }

    fn binders(&mut self, list: &[(&str, Is)]) -> Vec<Binder> {
        list.iter()
            .map(|(name, is)| self.binder(name, *is))
            .collect()
    }

    /// A tuple type of these fields.
    fn tuple_ty(&mut self, fields: &[(&str, Is)]) -> TermId {
        let binders = self.binders(fields);
        self.b.tuple_ty(&binders)
    }

    /// Declares an extern of the library under its qualified name,
    /// `module.name`. It takes or gives a token, so a call of it is no term
    /// (rule 6 of `lang.md` 1.3), which the checker says of it.
    fn declare(&mut self, qualified: &str, params: &[(&str, Is)], result: TermId) -> GlobalId {
        let binders = self.binders(params);
        self.declare_of(qualified, &binders, result)
    }

    /// The same, of binders a test wrote one by one.
    fn declare_of(&mut self, qualified: &str, binders: &[Binder], result: TermId) -> GlobalId {
        let id = self.function_of(qualified, binders, result);
        self.b
            .signature
            .set_action(id)
            .expect("the global is declared");
        id
    }

    /// Declares an extern of the library that takes and gives no token: a
    /// function of its arguments, whose call is a term.
    fn function_of(&mut self, qualified: &str, binders: &[Binder], result: TermId) -> GlobalId {
        let ty = self.b.pi(binders, result);
        let name = qualified.rsplit('.').next().unwrap_or(qualified);
        let id = self.b.declare(name, ty);
        self.b.note_known(id, qualified);
        self.names.insert(id, qualified.to_string());
        id
    }

    fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        let head = self.b.global(global);
        self.b.app(head, args)
    }
}

/// The body of a definition as a block reads: its parameters, then one
/// binding for each statement.
#[derive(Default)]
struct Body {
    scope: Scope,
    params: Vec<Binder>,
    /// Each binding: its name, its type and its value.
    lets: Vec<(String, TermId, TermId)>,
}

impl Hand {
    /// One more parameter.
    fn param(&mut self, body: &mut Body, name: &str, is: Is) {
        let binder = self.binder(name, is);
        body.params.push(binder);
        body.scope.push(name);
    }

    /// A variable in scope, by its name.
    fn v(&mut self, body: &Body, name: &str) -> TermId {
        body.scope.var(&mut self.b, name)
    }

    /// A field of a variable in scope, by its number.
    fn field(&mut self, body: &Body, name: &str, field: u32) -> TermId {
        let base = self.v(body, name);
        self.b.proj(base, field, "_")
    }

    /// One more statement: `name = value;`, of the type `ty`.
    fn bind(&mut self, body: &mut Body, name: &str, ty: TermId, value: TermId) {
        body.lets.push((name.to_string(), ty, value));
        body.scope.push(name);
    }

    /// The statements of a body around its value.
    fn close(&mut self, body: &Body, value: TermId) -> TermId {
        let mut term = value;
        for (bound, ty, value) in body.lets.iter().rev() {
            term = self.b.let_in(bound, *ty, *value, term);
        }
        term
    }

    /// Ends the body with its value and defines `name`, of the type
    /// `function (params) -> result`.
    fn define(&mut self, name: &str, body: Body, result: TermId, value: TermId) -> GlobalId {
        let term = self.close(&body, value);
        let ty = self.b.pi(&body.params, result);
        let lam = self.b.lam(&body.params, term);
        let id = self.b.define(name, ty, lam);
        self.names.insert(id, format!("hand.{name}"));
        id
    }

    /// Lowers what the roots reach, for the target of this machine.
    fn lower(mut self, roots: &[GlobalId]) -> Program {
        let region = Region::new();
        let mut levels = self.b.level_graph();
        let mut cx = self.b.take_cx(&region);
        // Every definition written here runs, as the checker would find.
        let info = CheckInfo {
            erased: vec![Kind::Runs; cx.signature().global_count() as usize],
            ..CheckInfo::default()
        };
        let b = &self.b;
        let names = |name: Name| b.text(name);
        let qualified = self.names.clone();
        let global_name = move |id: GlobalId| qualified.get(&id).cloned().unwrap_or_default();
        let entries = Entries {
            roots,
            ..Entries::default()
        };
        let checked = Checked::assumed(cx.signature());
        match lower_entries(
            &mut cx,
            &mut levels,
            &checked,
            &info,
            &names,
            &global_name,
            entries,
            target(),
        ) {
            Ok((program, _)) => program,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        }
    }
}

/// The target a program is lowered for: this machine's, so that `clang`
/// builds what the interpreter ran.
fn target() -> Target {
    Target::host().unwrap_or(Target::Arm64Apple)
}

// ---- what a program is --------------------------------------------------------------

/// The function of a definition a test wrote.
fn function<'p>(program: &'p Program, name: &str) -> &'p Function {
    let name = format!("hand_d{name}");
    program
        .functions
        .iter()
        .find(|function| function.name == name)
        .unwrap_or_else(|| {
            let names: Vec<&str> = program.functions.iter().map(|f| f.name.as_str()).collect();
            panic!("no function {name} among {names:?}")
        })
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

/// The types of the parameters of a function.
fn param_types(function: &Function) -> Vec<Ty> {
    function.params().iter().map(|(_, ty)| *ty).collect()
}

/// The program with `start`, written in the text form, as its `main`. The
/// text may declare what `start` calls of C before it.
fn with_start(program: &Program, start: &str) -> Program {
    let text = format!("{}\n{start}\nmain = start\n", print_program(program));
    let whole = match parse_program(&text) {
        Ok(whole) => whole,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("{}\ndoes not read:\n{text}", lines.join("\n"));
        }
    };
    if let Err(found) = verify(&whole) {
        let lines: Vec<String> = found.iter().map(|error| error.describe(&whole)).collect();
        panic!("{}\ndoes not verify:\n{text}", lines.join("\n"));
    }
    whole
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

/// The directory a test builds in, emptied: a stale file of an earlier run
/// would be read as this run's.
fn build_dir(name: &str, rest: &[&str]) -> PathBuf {
    let mut dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("instructions")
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

/// The `clang` of this machine. A machine with none fails here with the
/// driver's message.
fn clang() -> Clang {
    match Clang::find() {
        Ok(found) => found,
        Err(error) => panic!("{error}"),
    }
}

/// The same of the program `clang` builds from the LLVM IR, at `-O0` and at
/// `-O2`, with the facts of the proofs and without them.
fn built(program: &Program, name: &str) -> String {
    let clang = clang();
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
            let result = match run_built(&out, Duration::from_secs(20)) {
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

/// What a program prints and ends with, by the interpreter and by the
/// program `clang` builds, which have to agree.
fn ran_both_ways(program: &Program, name: &str) -> String {
    let text = interpreted(program);
    assert_eq!(built(program, name), text, "`{name}` built by clang");
    text
}

/// The LLVM IR of a program for a target, with the facts of the proofs.
fn llvm(program: &Program, target: Target) -> String {
    match emit(program, target, EmitOptions { facts: true }) {
        Ok(module) => module,
        Err(error) => panic!("the program has no LLVM IR: {error:?}"),
    }
}

/// The lines of one function of a module of LLVM, from its `define` to its
/// `}`, each without the spaces around it.
fn llvm_lines(module: &str, name: &str) -> Vec<String> {
    let head = format!("@f.{name}(");
    let lines: Vec<String> = module
        .lines()
        .skip_while(|line| !(line.starts_with("define") && line.contains(&head)))
        .skip(1)
        .take_while(|line| *line != "}")
        .map(|line| line.trim().to_string())
        .collect();
    assert!(!lines.is_empty(), "no function {name} in:\n{module}");
    lines
}

/// The assembly `clang` writes for a module at `-O2`, for a target.
fn assembly(module: &str, target: Target, name: &str) -> String {
    let dir = build_dir(name, &["assembly"]);
    let (ir, out) = (dir.join("module.ll"), dir.join("module.s"));
    if let Err(error) = std::fs::write(&ir, module) {
        panic!("cannot write {}: {error}", ir.display());
    }
    let ran = Command::new(clang().program())
        .args(["-O2", "-S", "-Wno-override-module", "-target"])
        .arg(target.triple())
        .arg("-o")
        .arg(&out)
        .arg(&ir)
        .output()
        .unwrap_or_else(|error| panic!("clang did not run: {error}"));
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    std::fs::read_to_string(&out).unwrap_or_else(|error| panic!("no assembly: {error}"))
}

/// The instructions of one function of an assembly file, from its label to
/// its `ret`: no label, no directive and no comment.
fn assembly_of(text: &str, symbol: &str) -> Vec<String> {
    let label = format!("{symbol}:");
    let lines: Vec<String> = text
        .lines()
        .skip_while(|line| !line.starts_with(&label))
        .skip(1)
        .map(|line| line.split(';').next().unwrap_or("").trim().to_string())
        .filter(|line| !line.is_empty() && !line.ends_with(':'))
        .filter(|line| !line.starts_with('.') && !line.starts_with('#'))
        .collect();
    let end = lines
        .iter()
        .position(|line| line.starts_with("ret"))
        .unwrap_or_else(|| panic!("no `{symbol}` that returns in:\n{text}"));
    lines[..=end].to_vec()
}

// ---- the atomic instructions ----------------------------------------------------------

/// The externs of `atomic.lus` that run, with the binders the file gives
/// each, in order (`lang.md` 4.10).
struct Atomic {
    load: GlobalId,
    /// `(got: u64, ..)`, what `load` gives.
    loaded: TermId,
    store: GlobalId,
    /// What `store` gives: tokens and facts.
    stored: TermId,
    compare_exchange: GlobalId,
    /// `(found: u64, ok: Decision, ..)`.
    exchanged: TermId,
    rmw: GlobalId,
    /// `(old: u64, ..)`.
    fetched: TermId,
    fence: GlobalId,
    /// What `fence` gives: tokens.
    fenced: TermId,
}

impl Atomic {
    fn new(hand: &mut Hand) -> Atomic {
        use Is::{Cell, Erased, Order, Rmw, Token, Word};
        let loaded = hand.tuple_ty(&[
            ("got", Word),
            ("r", Erased),
            ("now", Erased),
            ("cell", Token),
            ("seen", Token),
            ("saw", Erased),
            ("after", Erased),
            ("wrote", Erased),
            ("read", Erased),
            ("mask", Token),
        ]);
        let load = hand.declare(
            "atomic.load",
            &[
                ("at", Cell),
                ("order", Order),
                ("id", Erased),
                ("rule", Erased),
                ("value", Erased),
                ("w", Erased),
                ("part", Erased),
                ("thread", Erased),
                ("bound", Erased),
                ("before", Erased),
                ("cell", Token),
                ("seen", Token),
                ("saw", Erased),
                ("mask", Token),
            ],
            loaded,
        );
        let stored = hand.tuple_ty(&[
            ("next", Erased),
            ("now", Erased),
            ("cell", Token),
            ("seen", Token),
            ("saw", Erased),
            ("turn", Token),
            ("wrote", Erased),
            ("after", Erased),
            ("behind", Erased),
            ("carries", Erased),
            ("mask", Token),
        ]);
        let store = hand.declare(
            "atomic.store",
            &[
                ("at", Cell),
                ("value", Word),
                ("order", Order),
                ("id", Erased),
                ("rule", Erased),
                ("old", Erased),
                ("w", Erased),
                ("part", Erased),
                ("thread", Erased),
                ("bound", Erased),
                ("before", Erased),
                ("released", Erased),
                ("cell", Token),
                ("seen", Token),
                ("turn", Token),
                ("saw", Erased),
                ("did", Erased),
                ("mask", Token),
            ],
            stored,
        );
        let dec = hand.dec_ty();
        let exchanged = hand.tuple_ty(&[
            ("found", Word),
            ("ok", Is::Of(dec)),
            ("now", Erased),
            ("seen", Token),
            ("saw", Erased),
            ("after", Erased),
            ("outcome", Token),
            ("mask", Token),
        ]);
        let compare_exchange = hand.declare(
            "atomic.compare_exchange",
            &[
                ("at", Cell),
                ("expected", Word),
                ("desired", Word),
                ("success", Order),
                ("failure", Order),
                ("id", Erased),
                ("rule", Erased),
                ("value", Erased),
                ("w", Erased),
                ("part", Erased),
                ("thread", Erased),
                ("bound", Erased),
                ("before", Erased),
                ("released", Erased),
                ("open", Erased),
                ("cell", Token),
                ("seen", Token),
                ("saw", Erased),
                ("did", Erased),
                ("mask", Token),
            ],
            exchanged,
        );
        let fetched = hand.tuple_ty(&[
            ("old", Word),
            ("same", Erased),
            ("new", Erased),
            ("added", Erased),
            ("next", Erased),
            ("now", Erased),
            ("cell", Token),
            ("seen", Token),
            ("saw", Erased),
            ("after", Erased),
            ("above", Erased),
            ("wrote", Erased),
            ("turn", Token),
            ("carries", Erased),
            ("read", Erased),
            ("mask", Token),
        ]);
        let fetch = [
            ("at", Cell),
            ("by", Word),
            ("op", Rmw),
            ("order", Order),
            ("id", Erased),
            ("rule", Erased),
            ("value", Erased),
            ("w", Erased),
            ("part", Erased),
            ("thread", Erased),
            ("bound", Erased),
            ("before", Erased),
            ("released", Erased),
            ("open", Erased),
            ("count_rule_is_never_held", Erased),
            ("fits", Erased),
            ("cell", Token),
            ("seen", Token),
            ("saw", Erased),
            ("did", Erased),
            ("mask", Token),
        ];
        let rmw = hand.declare("atomic.read_modify_write", &fetch, fetched);
        let fenced = hand.tuple_ty(&[("got", Token), ("released", Token), ("mask", Token)]);
        let fence = hand.declare(
            "atomic.fence",
            &[
                ("order", Order),
                ("P", Erased),
                ("Q", Erased),
                ("thread", Erased),
                ("bound", Erased),
                ("pending", Token),
                ("held", Token),
                ("mask", Token),
            ],
            fenced,
        );
        Atomic {
            load,
            loaded,
            store,
            stored,
            compare_exchange,
            exchanged,
            rmw,
            fetched,
            fence,
            fenced,
        }
    }
}

impl Hand {
    /// The arguments of a call of an atomic instruction: the ones in the
    /// program, then the order or the two orders, then what is left of the
    /// `count` binders, each a fact or the token `held`.
    fn atomic_args(
        &mut self,
        body: &Body,
        first: &[TermId],
        orders: &[&str],
        tokens: &[usize],
        count: usize,
    ) -> Vec<TermId> {
        let mut args = first.to_vec();
        for order in orders {
            args.push(self.order_of(order));
        }
        for place in args.len()..count {
            args.push(match tokens.contains(&place) {
                true => self.v(body, "held"),
                false => self.erased(),
            });
        }
        args
    }

    /// `get = function (at: Pointer(u64), held: Token) -> u64 {
    ///     atomic.load(at, order).got
    /// }`
    fn get(&mut self, atomic: &Atomic, name: &str, order: &str) -> GlobalId {
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "held", Is::Token);
        let at = self.v(&body, "at");
        let args = self.atomic_args(&body, &[at], &[order], &[10, 11, 13], 14);
        let call = self.call(atomic.load, &args);
        self.bind(&mut body, "read", atomic.loaded, call);
        let got = self.field(&body, "read", 0);
        self.define(name, body, self.word, got)
    }

    /// `put = function (at: Pointer(u64), value: u64, held: Token) -> Token {
    ///     atomic.store(at, value, order).cell
    /// }`
    fn put(&mut self, atomic: &Atomic, name: &str, order: &str) -> GlobalId {
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "value", Is::Word);
        self.param(&mut body, "held", Is::Token);
        let (at, value) = (self.v(&body, "at"), self.v(&body, "value"));
        let args = self.atomic_args(&body, &[at, value], &[order], &[12, 13, 14, 17], 18);
        let call = self.call(atomic.store, &args);
        self.bind(&mut body, "wrote", atomic.stored, call);
        let cell = self.field(&body, "wrote", 2);
        self.define(name, body, self.token, cell)
    }

    /// `swap = function (at: Pointer(u64), expected: u64, desired: u64, held:
    /// Token) -> (found: u64, ok: Dec) {
    ///     did = atomic.compare_exchange(at, expected, desired, success, failure);
    ///     (found = did.found, ok = did.ok)
    /// }`
    fn swap(&mut self, atomic: &Atomic, name: &str, success: &str, failure: &str) -> GlobalId {
        let body = self.swap_body(atomic, success, failure);
        let dec = self.dec_ty();
        let result = self.tuple_ty(&[("found", Is::Word), ("ok", Is::Of(dec))]);
        let (found, ok) = (self.field(&body, "did", 0), self.field(&body, "did", 1));
        let value = self.b.tuple(result, &[found, ok]);
        self.define(name, body, result, value)
    }

    /// The parameters of `swap` and its one statement.
    fn swap_body(&mut self, atomic: &Atomic, success: &str, failure: &str) -> Body {
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "expected", Is::Word);
        self.param(&mut body, "desired", Is::Word);
        self.param(&mut body, "held", Is::Token);
        let first = [
            self.v(&body, "at"),
            self.v(&body, "expected"),
            self.v(&body, "desired"),
        ];
        let args = self.atomic_args(&body, &first, &[success, failure], &[15, 16, 19], 20);
        let call = self.call(atomic.compare_exchange, &args);
        self.bind(&mut body, "did", atomic.exchanged, call);
        body
    }

    /// `claimed = function (at: Pointer(u64), expected: u64, desired: u64, held:
    /// Token) -> u64 {
    ///     did = atomic.compare_exchange(at, expected, desired, success, failure);
    ///     match did.ok { .Yes { 1 } .No { 0 } }
    /// }`
    fn claimed(&mut self, atomic: &Atomic, name: &str) -> GlobalId {
        let body = self.swap_body(atomic, "Sequential", "Sequential");
        let ok = self.field(&body, "did", 1);
        let (one, none) = (self.b.u64_lit(1), self.b.u64_lit(0));
        let (dec, yes, no, motive) = (self.dec, self.yes, self.no, self.word);
        let value = self.b.match_on(ok, dec, motive, &[(yes, one), (no, none)]);
        self.define(name, body, self.word, value)
    }

    /// `step = function (at: Pointer(u64), by: u64, held: Token) -> u64 {
    ///     atomic.rmw(at, by, op, order).old
    /// }`, with `op` `.Add` or `.Sub`.
    fn step(&mut self, atomic: &Atomic, name: &str, sub: bool, order: &str) -> GlobalId {
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "by", Is::Word);
        self.param(&mut body, "held", Is::Token);
        let (at, by) = (self.v(&body, "at"), self.v(&body, "by"));
        let op = self.rmw_of(sub);
        let args = self.atomic_args(&body, &[at, by, op], &[order], &[16, 17, 20], 21);
        let call = self.call(atomic.rmw, &args);
        self.bind(&mut body, "did", atomic.fetched, call);
        let old = self.field(&body, "did", 0);
        self.define(name, body, self.word, old)
    }

    /// `settle = function (held: Token) -> Token { atomic.fence(order).mask }`
    fn settle(&mut self, atomic: &Atomic, name: &str, order: &str) -> GlobalId {
        let mut body = Body::default();
        self.param(&mut body, "held", Is::Token);
        let args = self.atomic_args(&body, &[], &[order], &[5, 6, 7], 8);
        let call = self.call(atomic.fence, &args);
        self.bind(&mut body, "did", atomic.fenced, call);
        let mask = self.field(&body, "did", 2);
        self.define(name, body, self.token, mask)
    }
}

/// The `Decision` of a lowered program.
fn dec_of(program: &Program) -> VariantId {
    let index = program
        .variants
        .iter()
        .position(|variant| variant.name == "Decision")
        .expect("the program has a Decision");
    VariantId::new(index as u32)
}

#[test]
fn each_atomic_instruction_is_one_instruction_at_the_order_of_its_key() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        let atomic = Atomic::new(&mut hand);
        let roots = [
            hand.get(&atomic, "get", "Relaxed"),
            hand.get(&atomic, "acquired", "Acquire"),
            hand.put(&atomic, "put", "Release"),
            hand.swap(&atomic, "swap", "AcquireRelease", "Relaxed"),
            hand.step(&atomic, "add", false, "Relaxed"),
            hand.step(&atomic, "sub", true, "Sequential"),
            hand.settle(&atomic, "settle", "Sequential"),
        ];
        let program = hand.lower(&roots);
        // The cell, the part of the `Seen`, the turn and the mask are tokens,
        // and the views and the facts are erased: nothing is passed for one,
        // and nothing comes back.
        let get = function(&program, "get");
        assert_eq!(param_types(get), vec![Ty::Ptr]);
        assert_eq!(get.results, vec![Ty::I64]);
        let at = get.params()[0].0;
        assert_eq!(
            ops_of(get),
            vec![Op::AtomicLoad {
                from: at,
                order: Order::Relaxed
            }]
        );
        let get = function(&program, "acquired");
        assert!(matches!(
            ops_of(get).as_slice(),
            [Op::AtomicLoad {
                order: Order::Acquire,
                ..
            }]
        ));
        let put = function(&program, "put");
        assert_eq!(param_types(put), vec![Ty::Ptr, Ty::I64]);
        assert_eq!(put.results, vec![]);
        let (to, value) = (put.params()[0].0, put.params()[1].0);
        assert_eq!(
            ops_of(put),
            vec![Op::AtomicStore {
                to,
                value,
                order: Order::Release
            }]
        );
        let swap = function(&program, "swap");
        let dec = dec_of(&program);
        assert_eq!(param_types(swap), vec![Ty::Ptr, Ty::I64, Ty::I64]);
        assert_eq!(swap.results, vec![Ty::I64, Ty::Variant(dec)]);
        let params: Vec<_> = swap.params().iter().map(|(value, _)| *value).collect();
        assert_eq!(
            ops_of(swap),
            vec![Op::AtomicExchange {
                at: params[0],
                expected: params[1],
                desired: params[2],
                success: Order::AcquireRelease,
                failure: Order::Relaxed,
                dec,
            }]
        );
        let add = function(&program, "add");
        assert_eq!(add.results, vec![Ty::I64]);
        let (at, by) = (add.params()[0].0, add.params()[1].0);
        assert_eq!(
            ops_of(add),
            vec![Op::AtomicRmw {
                op: Rmw::Add,
                at,
                by,
                order: Order::Relaxed
            }]
        );
        let sub = function(&program, "sub");
        let (at, by) = (sub.params()[0].0, sub.params()[1].0);
        assert_eq!(
            ops_of(sub),
            vec![Op::AtomicRmw {
                op: Rmw::Sub,
                at,
                by,
                order: Order::Sequential
            }]
        );
        let settle = function(&program, "settle");
        assert_eq!(param_types(settle), vec![]);
        assert_eq!(settle.results, vec![]);
        assert_eq!(
            ops_of(settle),
            vec![Op::Fence {
                order: Order::Sequential
            }]
        );
        // No instruction is a call: the table declared no symbol.
        assert!(program.symbols.is_empty(), "{:?}", program.symbols);
    });
}

#[test]
fn one_generic_function_is_lowered_once_for_each_order_of_its_key() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        let atomic = Atomic::new(&mut hand);
        // ordered = function (order: const Order, at: Pointer(u64), held: Token) -> u64 {
        //     atomic.load(at, order).got
        // }
        let mut body = Body::default();
        hand.param(&mut body, "order", Is::Order);
        hand.param(&mut body, "at", Is::Cell);
        hand.param(&mut body, "held", Is::Token);
        let (at, order) = (hand.v(&body, "at"), hand.v(&body, "order"));
        let mut args = vec![at, order];
        for place in 2..14 {
            args.push(match place {
                10 | 11 | 13 => hand.v(&body, "held"),
                _ => hand.erased(),
            });
        }
        let call = hand.call(atomic.load, &args);
        hand.bind(&mut body, "read", atomic.loaded, call);
        let got = hand.field(&body, "read", 0);
        let word = hand.word;
        let ordered = hand.define("ordered", body, word, got);
        // both = function (at: Pointer(u64), held: Token) -> (a: u64, b: u64) {
        //     (a = ordered(.Relaxed, at), b = ordered(.Sequential, at))
        // }
        let mut body = Body::default();
        hand.param(&mut body, "at", Is::Cell);
        hand.param(&mut body, "held", Is::Token);
        let mut calls = Vec::new();
        for order in ["Relaxed", "Sequential"] {
            let args = [
                hand.order_of(order),
                hand.v(&body, "at"),
                hand.v(&body, "held"),
            ];
            calls.push(hand.call(ordered, &args));
        }
        let result = hand.tuple_ty(&[("a", Is::Word), ("b", Is::Word)]);
        let value = hand.b.tuple(result, &calls);
        let both = hand.define("both", body, result, value);

        let program = hand.lower(&[both]);
        let mut orders: Vec<Order> = program
            .functions
            .iter()
            .filter(|function| function.name.starts_with("hand_dordered"))
            .map(|function| match ops_of(function).as_slice() {
                [Op::AtomicLoad { order, .. }] => *order,
                other => panic!("{}: {other:?}", function.name),
            })
            .collect();
        orders.sort();
        assert_eq!(orders, vec![Order::Relaxed, Order::Sequential]);
    });
}

/// `start` for the roots of the atomic instructions: a cell of the frame
/// that holds 40 goes through each of them, and the status is the sum of
/// what they gave, 133, or 1 when the exchange that should have happened did
/// not.
const ATOMIC_START: &str = "symbol exit(int)

function start() -> () {
b0():
    v0 = slot i64
    v1 = const 40
    store v0, v1
    v2 = call hand_dget(v0)
    v3 = const 2
    v4 = call hand_dadd(v0, v3)
    v5 = const 1
    v6 = call hand_dsub(v0, v5)
    call hand_dput(v0, v3)
    v7 = const 9
    v8, v9 = call hand_dswap(v0, v3, v7)
    v10 = call hand_dclaimed(v0, v3, v7)
    call hand_dsettle()
    v11 = call hand_dacquired(v0)
    v12 = int add i64 v2, v4
    v13 = int add i64 v12, v6
    v14 = int add i64 v13, v8
    v15 = int add i64 v14, v10
    v16 = int add i64 v15, v11
    switch v9 { Yes => b1, No => b2 }
b1():
    callsymbol exit(v16)
    unreachable
b2():
    callsymbol exit(v5)
    unreachable
}
";

/// The roots `ATOMIC_START` calls.
fn atomic_program() -> Program {
    let mut hand = Hand::new();
    let atomic = Atomic::new(&mut hand);
    let roots = [
        hand.get(&atomic, "get", "Relaxed"),
        hand.get(&atomic, "acquired", "Acquire"),
        hand.put(&atomic, "put", "Release"),
        hand.swap(&atomic, "swap", "AcquireRelease", "Relaxed"),
        hand.claimed(&atomic, "claimed"),
        hand.step(&atomic, "add", false, "Relaxed"),
        hand.step(&atomic, "sub", true, "Release"),
        hand.settle(&atomic, "settle", "Sequential"),
    ];
    let program = hand.lower(&roots);
    with_start(&program, ATOMIC_START)
}

#[test]
fn the_atomic_instructions_give_the_same_interpreted_and_built() {
    with_big_stack(|| {
        let program = atomic_program();
        // 40, then 40 and 42 from the add and the subtract, 2 from the
        // exchange that happened, 0 from the one that did not, and 9.
        assert_eq!(ran_both_ways(&program, "atomic"), "exit 133\n");
    });
}

#[test]
fn a_match_on_what_a_compare_and_exchange_gives_is_a_jump_on_its_tag() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        let atomic = Atomic::new(&mut hand);
        let claimed = hand.claimed(&atomic, "claimed");
        let program = hand.lower(&[claimed]);
        let found = function(&program, "claimed");
        let block = &found.blocks[0];
        let [inst] = block.insts.as_slice() else {
            panic!("{:?}", block.insts);
        };
        assert!(matches!(inst.op, Op::AtomicExchange { .. }));
        // The value found is not asked for; the tag is what the jump reads.
        assert_eq!(
            block.end,
            End::Switch {
                on: inst.results[1],
                arms: vec![(0, BlockId::new(1)), (1, BlockId::new(2))],
            }
        );
    });
}

#[test]
fn each_atomic_instruction_is_the_instruction_of_llvm_at_its_order() {
    with_big_stack(|| {
        let program = atomic_program();
        let module = llvm(&program, Target::X8664Linux);
        let line = |name: &str| llvm_lines(&module, name).join("\n");
        assert_eq!(
            line("hand_dget"),
            "b0:\n%v1 = load atomic i64, ptr %v0 monotonic, align 8\nret i64 %v1"
        );
        assert_eq!(
            line("hand_dacquired"),
            "b0:\n%v1 = load atomic i64, ptr %v0 acquire, align 8\nret i64 %v1"
        );
        assert_eq!(
            line("hand_dput"),
            "b0:\nstore atomic i64 %v1, ptr %v0 release, align 8\nret void"
        );
        assert_eq!(
            line("hand_dadd"),
            "b0:\n%v2 = atomicrmw add ptr %v0, i64 %v1 monotonic, align 8\nret i64 %v2"
        );
        assert_eq!(
            line("hand_dsub"),
            "b0:\n%v2 = atomicrmw sub ptr %v0, i64 %v1 release, align 8\nret i64 %v2"
        );
        assert_eq!(line("hand_dsettle"), "b0:\nfence seq_cst\nret void");
        let swap = llvm_lines(&module, "hand_dswap");
        assert_eq!(
            swap[1],
            "%t.0 = cmpxchg ptr %v0, i64 %v1, i64 %v2 acq_rel monotonic, align 8"
        );
        assert_eq!(swap[2], "%v3 = extractvalue { i64, i1 } %t.0, 0");
        // On x86 no load passes a later store, and nothing is put after one.
        assert!(!module.contains("asm"), "{module}");
    });
}

// ---- a load never passes a later store ----------------------------------------------------

/// The line of LLVM that branches on a value read, on Arm.
fn branch_on(value: &str) -> String {
    format!(
        "call void asm sideeffect \"cbnz ${{0:x}}, 1f\\0A1:\", \"r,~{{memory}}\"(i64 {value}) nounwind"
    )
}

#[test]
fn on_arm_a_read_that_does_not_acquire_is_followed_by_a_branch_on_its_value() {
    with_big_stack(|| {
        let program = atomic_program();
        let module = llvm(&program, Target::Arm64Apple);
        let after = |name: &str, read: &str| {
            let lines = llvm_lines(&module, name);
            let at = lines
                .iter()
                .position(|line| line.contains(read))
                .unwrap_or_else(|| panic!("no {read} in {lines:?}"));
            lines[at + 1..].to_vec()
        };
        // A `.Relaxed` load, and the read of an instruction that reads and
        // writes at an order that does not acquire (`lang.md` 5).
        assert_eq!(after("hand_dget", "load atomic")[0], branch_on("%v1"));
        assert_eq!(after("hand_dadd", "atomicrmw")[0], branch_on("%v2"));
        assert_eq!(after("hand_dsub", "atomicrmw")[0], branch_on("%v2"));
        // The value a compare and exchange found was read at its order of
        // failure when it is not the one expected.
        assert!(after("hand_dswap", "cmpxchg").contains(&branch_on("%v3")));
        // A read that acquires has none.
        assert_eq!(after("hand_dacquired", "load atomic")[0], "ret i64 %v1");
        assert!(
            !llvm_lines(&module, "hand_dclaimed")
                .join("\n")
                .contains("asm")
        );
    });
}

/// A `.Relaxed` load and then a store to another cell, which the machine
/// would be free to do first.
const LOAD_THEN_STORE: &str = "function relaxed(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = atomicload relaxed v0
    v3 = const 1
    atomicstore relaxed v1, v3
    return v2
}

function acquire(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = atomicload acquire v0
    v3 = const 1
    atomicstore relaxed v1, v3
    return v2
}

function start() -> () {
b0():
    v0 = slot i64
    v1 = slot i64
    v2 = call relaxed(v0, v1)
    v3 = call acquire(v0, v1)
    return
}

main = start
";

/// The functions of `LOAD_THEN_STORE` with the linkage of C, so that the
/// optimizer keeps each as it is written and the assembly names it.
fn load_then_store(target: Target) -> String {
    let program = parse_program(LOAD_THEN_STORE).expect("the program reads");
    verify(&program).expect("the program verifies");
    llvm(&program, target).replace("define internal fastcc", "define")
}

#[test]
fn the_arm_assembly_at_o2_has_the_branch_right_after_the_load() {
    let text = assembly(
        &load_then_store(Target::Arm64Apple),
        Target::Arm64Apple,
        "arm",
    );
    let relaxed = assembly_of(&text, "_f.relaxed");
    let load = relaxed
        .iter()
        .position(|line| line.starts_with("ldr"))
        .unwrap_or_else(|| panic!("no load in {relaxed:?}"));
    let store = relaxed
        .iter()
        .position(|line| line.starts_with("str"))
        .unwrap_or_else(|| panic!("no store in {relaxed:?}"));
    // The load, the branch on the register it loaded into, then the store.
    let register = relaxed[load]
        .trim_start_matches("ldr")
        .trim()
        .split(',')
        .next()
        .unwrap_or("")
        .to_string();
    assert!(
        relaxed[load + 1].starts_with("cbnz") && relaxed[load + 1].contains(&register),
        "{relaxed:?}"
    );
    assert!(load + 1 < store, "{relaxed:?}");
    // A load that acquires is the instruction of Arm for it, with no branch.
    let acquire = assembly_of(&text, "_f.acquire");
    assert!(
        acquire.iter().any(|line| line.starts_with("lda")),
        "{acquire:?}"
    );
    assert!(
        !acquire.iter().any(|line| line.starts_with("cb")),
        "{acquire:?}"
    );
}

#[test]
fn the_x86_assembly_has_no_branch_after_a_load() {
    let text = assembly(
        &load_then_store(Target::X8664Linux),
        Target::X8664Linux,
        "x86",
    );
    let relaxed = assembly_of(&text, "f.relaxed");
    assert!(
        relaxed
            .iter()
            .all(|line| line.starts_with("mov") || line.starts_with("ret")),
        "{relaxed:?}"
    );
}

// ---- no store passes a write of a sequential cell before it --------------------------------

/// Each instruction that writes a sequential cell, and each at `.Sequential`
/// and at a weaker order over a `Cell`, then a plain store to another cell,
/// which Arm would be free to do first.
const STORE_THEN_STORE: &str = "variant Decision { Yes; No; }

function put(v0: ptr, v1: ptr) -> () {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    atomicstore seqcell v0, v2
    store v1, v2
    return
}

function released(v0: ptr, v1: ptr) -> () {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    atomicstore release v0, v2
    store v1, v2
    return
}

function add(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    v3 = atomicadd seqcell v0, v2
    store v1, v2
    return v3
}

function sub(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    v3 = atomicsub seqcell v0, v2
    store v1, v2
    return v3
}

function added(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    v3 = atomicadd acqrel v0, v2
    store v1, v2
    return v3
}

function swap(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    v3 = const 2
    v4, v5 = atomicexchange seqcell seqcell v0, v2, v3 : Decision
    store v1, v2
    return v4
}

function swapped(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    v3 = const 2
    v4, v5 = atomicexchange acqrel seqcst v0, v2, v3 : Decision
    store v1, v2
    return v4
}

function cellput(v0: ptr, v1: ptr) -> () {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    atomicstore seqcst v0, v2
    store v1, v2
    return
}

function celladd(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    v3 = atomicadd seqcst v0, v2
    store v1, v2
    return v3
}

function cellswap(v0: ptr, v1: ptr) -> (i64) {
b0(v0: ptr, v1: ptr):
    v2 = const 1
    v3 = const 2
    v4, v5 = atomicexchange seqcst seqcst v0, v2, v3 : Decision
    store v1, v2
    return v4
}

function start() -> () {
b0():
    v0 = slot i64
    v1 = slot i64
    call put(v0, v1)
    call released(v0, v1)
    v2 = call add(v0, v1)
    v3 = call sub(v0, v1)
    v4 = call added(v0, v1)
    v5 = call swap(v0, v1)
    v6 = call swapped(v0, v1)
    call cellput(v0, v1)
    v7 = call celladd(v0, v1)
    v8 = call cellswap(v0, v1)
    return
}

main = start
";

/// The functions of `STORE_THEN_STORE` with the linkage of C.
fn store_then_store(target: Target) -> String {
    let program = parse_program(STORE_THEN_STORE).expect("the program reads");
    verify(&program).expect("the program verifies");
    llvm(&program, target).replace("define internal fastcc", "define")
}

#[test]
fn on_arm_a_write_of_a_sequential_cell_is_followed_by_a_fence_and_on_x86_by_nothing() {
    let module = store_then_store(Target::Arm64Apple);
    // What is between the instruction that stores and the plain store.
    let between = |name: &str, stores: &str| {
        let lines = llvm_lines(&module, name);
        let at = lines
            .iter()
            .position(|line| line.contains(stores))
            .unwrap_or_else(|| panic!("no {stores} in {lines:?}"));
        let plain = lines
            .iter()
            .position(|line| line.starts_with("store i64"))
            .unwrap_or_else(|| panic!("no plain store in {lines:?}"));
        lines[at + 1..plain].to_vec()
    };
    assert_eq!(between("put", "store atomic"), ["fence seq_cst"]);
    assert_eq!(between("add", "atomicrmw add"), ["fence seq_cst"]);
    assert_eq!(between("sub", "atomicrmw sub"), ["fence seq_cst"]);
    // The store of a compare and exchange is at its order of success.
    assert_eq!(
        between("swap", "cmpxchg").last().map(String::as_str),
        Some("fence seq_cst")
    );
    for (name, stores) in [
        ("released", "store atomic"),
        ("added", "atomicrmw"),
        ("swapped", "cmpxchg"),
        ("cellput", "store atomic"),
        ("celladd", "atomicrmw"),
        ("cellswap", "cmpxchg"),
    ] {
        let found = between(name, stores);
        assert!(
            !found.iter().any(|line| line.contains("fence")),
            "{found:?}"
        );
    }
    let module = store_then_store(Target::X8664Linux);
    assert!(!module.contains("fence"), "{module}");
}

#[test]
fn the_arm_assembly_at_o2_has_the_barrier_right_after_the_store() {
    let text = assembly(
        &store_then_store(Target::Arm64Apple),
        Target::Arm64Apple,
        "arm_barrier",
    );
    // The instruction that stores, the barrier, then the plain store.
    let after = |name: &str, stores: &[&str]| {
        let lines = assembly_of(&text, &format!("_f.{name}"));
        let at = lines
            .iter()
            .position(|line| stores.iter().any(|store| line.starts_with(store)))
            .unwrap_or_else(|| panic!("none of {stores:?} in {lines:?}"));
        let plain = lines
            .iter()
            .position(|line| line.starts_with("str"))
            .unwrap_or_else(|| panic!("no plain store in {lines:?}"));
        assert!(at < plain, "{lines:?}");
        (lines[at + 1].clone(), lines)
    };
    let is_barrier = |line: &str| line.starts_with("dmb") && line.ends_with("ish");
    // An add in place and a compare and exchange are one instruction where
    // the processor has it, and a loop that ends with a store where not.
    for (name, stores) in [
        ("put", &["stlr"][..]),
        ("add", &["ldaddal", "stlxr"][..]),
        ("sub", &["ldaddal", "stlxr"][..]),
        ("swap", &["casal", "stlxr"][..]),
    ] {
        let (next, lines) = after(name, stores);
        assert!(is_barrier(&next), "{name}: {lines:?}");
    }
    for name in [
        "released", "added", "swapped", "cellput", "celladd", "cellswap",
    ] {
        let lines = assembly_of(&text, &format!("_f.{name}"));
        assert!(
            !lines.iter().any(|line| line.starts_with("dmb")),
            "{lines:?}"
        );
    }
}

#[test]
fn the_x86_assembly_has_an_exchange_for_a_store_at_sequential_and_no_barrier() {
    let text = assembly(
        &store_then_store(Target::X8664Linux),
        Target::X8664Linux,
        "x86_barrier",
    );
    let put = assembly_of(&text, "f.put");
    assert!(put.iter().any(|line| line.starts_with("xchg")), "{put:?}");
    assert!(!text.contains("mfence"), "{text}");
}

// ---- no load passes a read of a sequential cell after it ----------------------------------

/// A plain load, then each instruction that reads a sequential cell, and a
/// load at `.Sequential` of a `Cell`, which Arm would be free to do before
/// the plain load. A read of a sequential cell needs a barrier there, and
/// the load of a `Cell` none.
const LOAD_THEN_READ: &str = "variant Decision { Yes; No; }

function get(v0: ptr, v1: ptr) -> (i64, i64) {
b0(v0: ptr, v1: ptr):
    v2 = load v1 : i64
    v3 = atomicload seqcell v0
    return v2, v3
}

function swap(v0: ptr, v1: ptr) -> (i64, i64) {
b0(v0: ptr, v1: ptr):
    v2 = load v1 : i64
    v3 = const 1
    v4, v5 = atomicexchange seqcell seqcell v0, v2, v3 : Decision
    return v2, v4
}

function add(v0: ptr, v1: ptr) -> (i64, i64) {
b0(v0: ptr, v1: ptr):
    v2 = load v1 : i64
    v3 = atomicadd seqcell v0, v2
    return v2, v3
}

function sub(v0: ptr, v1: ptr) -> (i64, i64) {
b0(v0: ptr, v1: ptr):
    v2 = load v1 : i64
    v3 = atomicsub seqcell v0, v2
    return v2, v3
}

function cell(v0: ptr, v1: ptr) -> (i64, i64) {
b0(v0: ptr, v1: ptr):
    v2 = load v1 : i64
    v3 = atomicload seqcst v0
    return v2, v3
}

function start() -> () {
b0():
    v0 = slot i64
    v1 = slot i64
    v2 = const 0
    store v0, v2
    store v1, v2
    v3, v4 = call get(v0, v1)
    v5, v6 = call swap(v0, v1)
    v7, v8 = call add(v0, v1)
    v9, v10 = call sub(v0, v1)
    v11, v12 = call cell(v0, v1)
    return
}

main = start
";

/// The functions of `LOAD_THEN_READ` with the linkage of C.
fn load_then_read(target: Target) -> String {
    let program = parse_program(LOAD_THEN_READ).expect("the program reads");
    verify(&program).expect("the program verifies");
    llvm(&program, target).replace("define internal fastcc", "define")
}

#[test]
fn on_arm_a_read_of_a_sequential_cell_is_preceded_by_an_acquire_fence_and_on_x86_by_nothing() {
    let module = load_then_read(Target::Arm64Apple);
    // What is between the plain load and the instruction that reads.
    let between = |name: &str, reads: &str| {
        let lines = llvm_lines(&module, name);
        let plain = lines
            .iter()
            .position(|line| line.contains("= load i64"))
            .unwrap_or_else(|| panic!("no plain load in {lines:?}"));
        let at = lines
            .iter()
            .position(|line| line.contains(reads))
            .unwrap_or_else(|| panic!("no {reads} in {lines:?}"));
        lines[plain + 1..at].to_vec()
    };
    assert_eq!(between("get", "load atomic"), ["fence acquire"]);
    assert_eq!(between("add", "atomicrmw add"), ["fence acquire"]);
    assert_eq!(between("sub", "atomicrmw sub"), ["fence acquire"]);
    assert_eq!(
        between("swap", "cmpxchg").last().map(String::as_str),
        Some("fence acquire")
    );
    let found = between("cell", "load atomic");
    assert!(
        !found.iter().any(|line| line.contains("fence")),
        "{found:?}"
    );
    let module = load_then_read(Target::X8664Linux);
    assert!(!module.contains("fence acquire"), "{module}");
}

#[test]
fn the_arm_assembly_at_o2_has_the_barrier_between_a_load_and_the_read_of_a_sequential_cell() {
    let text = assembly(
        &load_then_read(Target::Arm64Apple),
        Target::Arm64Apple,
        "arm_read_barrier",
    );
    // The plain load, the barrier, then the instruction that reads.
    let before = |name: &str, reads: &[&str]| {
        let lines = assembly_of(&text, &format!("_f.{name}"));
        let plain = lines
            .iter()
            .position(|line| line.starts_with("ldr"))
            .unwrap_or_else(|| panic!("no plain load in {lines:?}"));
        let at = lines
            .iter()
            .position(|line| reads.iter().any(|read| line.starts_with(read)))
            .unwrap_or_else(|| panic!("none of {reads:?} in {lines:?}"));
        assert!(plain < at, "{lines:?}");
        (lines[plain + 1..at].to_vec(), lines)
    };
    let is_barrier = |line: &String| line.starts_with("dmb") && line.ends_with("ishld");
    // An add in place and a compare and exchange are one instruction where
    // the processor has it, and a loop that starts with a load where not.
    for (name, reads) in [
        ("get", &["ldar"][..]),
        ("add", &["ldaddal", "ldaxr"][..]),
        ("sub", &["ldaddal", "ldaxr"][..]),
        ("swap", &["casal", "ldaxr"][..]),
    ] {
        let (found, lines) = before(name, reads);
        assert!(found.iter().any(is_barrier), "{name}: {lines:?}");
    }
    let lines = assembly_of(&text, "_f.cell");
    assert!(
        !lines.iter().any(|line| line.starts_with("dmb")),
        "{lines:?}"
    );
}

// ---- threads ------------------------------------------------------------------------------

/// `Thread`, `spawn` and `join` of `threads.lus`, with the binders the file
/// gives them (`lang.md` 4.2).
struct Threads {
    /// `extern Thread: function (R: Type) -> linear Type`.
    thread: GlobalId,
    spawn: GlobalId,
    join: GlobalId,
}

impl Threads {
    fn new(hand: &mut Hand) -> Threads {
        // extern Thread: function (R: Type) -> linear Type;
        let sort = hand.b.sort();
        let param = hand.b.written(Written::None, "R", sort);
        let one = hand.b.sort_of(SortClass::One);
        let ty = hand.b.pi(&[param], one);
        let thread = hand.b.declare("Thread", ty);
        hand.names.insert(thread, "threads.Thread".to_string());
        // The checker reads the size of a declared type off the names it
        // knows (`lang.md` 3.3): `Thread` is one word, so a field of that
        // type is in the program.
        hand.b
            .signature
            .builtins_mut()
            .set(Known::ThreadsThread, Found::Global(thread));

        // spawn: function (
        //     S: Type,
        //     R: function (state: S) -> Type,
        //     state: S,
        //     run: function (state: S, thread: ThreadId, host: Host(.Nil), root: Mask(thread, .Top))
        //         -> (host: Host(.Nil), root, result: R(state)),
        // ) -> Result(Thread(R(state)), S)
        let mut scope = Scope::new();
        let mut binders = Vec::new();
        let sort = hand.b.sort();
        binders.push(hand.b.written(Written::None, "S", sort));
        scope.push("S");
        let state_ty = scope.var(&mut hand.b, "S");
        let state = hand.b.written(Written::None, "state", state_ty);
        let sort = hand.b.sort();
        let family = hand.b.pi(&[state], sort);
        binders.push(hand.b.written(Written::None, "R", family));
        scope.push("R");
        let state_ty = scope.var(&mut hand.b, "S");
        binders.push(hand.b.written(Written::None, "state", state_ty));
        scope.push("state");
        let run = {
            let mut scope = scope.clone();
            let state_ty = scope.var(&mut hand.b, "S");
            let mut taken = vec![hand.b.written(Written::None, "state", state_ty)];
            scope.push("state");
            taken.push(hand.binder("thread", Is::Erased));
            scope.push("thread");
            taken.push(hand.binder("host", Is::Token));
            scope.push("host");
            taken.push(hand.binder("root", Is::Token));
            scope.push("root");
            let mut given = vec![hand.binder("host", Is::Token)];
            scope.push("host");
            given.push(hand.binder("root", Is::Token));
            scope.push("root");
            let (family, state) = (scope.var(&mut hand.b, "R"), scope.var(&mut hand.b, "state"));
            let result = hand.b.app(family, &[state]);
            given.push(hand.b.written(Written::None, "result", result));
            let result = hand.b.tuple_ty(&given);
            hand.b.pi(&taken, result)
        };
        binders.push(hand.b.written(Written::None, "run", run));
        scope.push("run");
        let (family, state) = (scope.var(&mut hand.b, "R"), scope.var(&mut hand.b, "state"));
        let given = hand.b.app(family, &[state]);
        let head = hand.b.global(thread);
        let handle = hand.b.app(head, &[given]);
        let state_ty = scope.var(&mut hand.b, "S");
        let result = hand.result_of(handle, state_ty);
        let spawn = hand.declare_of("threads.spawn", &binders, result);

        // join: function (R: Type, thread: Thread(R)) -> R
        let sort = hand.b.sort();
        let result_ty = hand.b.written(Written::None, "R", sort);
        let (head, given) = (hand.b.global(thread), hand.b.var(0));
        let handle = hand.b.app(head, &[given]);
        let handle = hand.b.written(Written::None, "thread", handle);
        let result = hand.b.var(1);
        let join = hand.declare_of("threads.join", &[result_ty, handle], result);
        Threads {
            thread,
            spawn,
            join,
        }
    }
}

/// The fields of what a thread gives, and their values.
type Given = (Vec<(&'static str, Is)>, Vec<TermId>);

/// The definitions of the tests of threads.
struct Forks {
    roots: Vec<GlobalId>,
}

impl Hand {
    /// `Thread(result)`.
    fn thread_of(&mut self, threads: &Threads, result: TermId) -> TermId {
        let head = self.b.global(threads.thread);
        self.b.app(head, &[result])
    }

    /// A function a thread runs, and the functions that make the thread and
    /// wait for it:
    ///
    /// ```text
    /// work = function (state: State, thread: ThreadId, held: Host, root: Mask(thread, .Top))
    ///     -> (host: Host(.Nil), root, result: Given) {
    ///     did = atomic.rmw(state.at, by, .Add, .Relaxed);
    ///     (host = held, root = root, result = given)
    /// }
    /// fork = function (params) -> Result(Thread(Given), State) {
    ///     threads.spawn(State, function (state: State) { Given }, state, work)
    /// }
    /// wait = function (thread: Thread(Given)) -> Given { threads.join(Given, thread) }
    /// ```
    ///
    /// `state` is the fields of `State`; `by` gives what the thread adds,
    /// from the body that holds `state`; `given` gives the fields of `Given`
    /// and their values, from the body that holds `state` and `did`; and
    /// `params` are the parameters of `fork`, which are the fields of the
    /// state by their names.
    fn fork(
        &mut self,
        atomic: &Atomic,
        threads: &Threads,
        names: [&str; 3],
        state: &[(&str, Is)],
        by: &dyn Fn(&mut Hand, &Body) -> TermId,
        given: &dyn Fn(&mut Hand, &Body) -> Given,
    ) -> Vec<GlobalId> {
        let state_ty = self.tuple_ty(state);
        let mut body = Body::default();
        self.param(&mut body, "state", Is::Of(state_ty));
        self.param(&mut body, "thread", Is::Erased);
        self.param(&mut body, "held", Is::Token);
        self.param(&mut body, "root", Is::Token);
        let (at, by) = (self.field(&body, "state", 0), by(self, &body));
        let op = self.rmw_of(false);
        let args = self.atomic_args(&body, &[at, by, op], &["Relaxed"], &[16, 17, 20], 21);
        let call = self.call(atomic.rmw, &args);
        self.bind(&mut body, "did", atomic.fetched, call);
        let (fields, values) = given(self, &body);
        let given_ty = self.tuple_ty(&fields);
        let result = self.b.tuple(given_ty, &values);
        let whole = self.tuple_ty(&[
            ("host", Is::Token),
            ("root", Is::Token),
            ("result", Is::Of(given_ty)),
        ]);
        let values = [self.v(&body, "held"), self.v(&body, "root"), result];
        let value = self.b.tuple(whole, &values);
        let work = self.define(names[0], body, whole, value);

        let mut body = Body::default();
        for (name, is) in state {
            self.param(&mut body, name, *is);
        }
        let values: Vec<TermId> = state.iter().map(|(name, _)| self.v(&body, name)).collect();
        let whole = self.b.tuple(state_ty, &values);
        let binder = self.b.written(Written::None, "state", state_ty);
        let family = self.b.lam(&[binder], given_ty);
        let run = self.b.global(work);
        let value = self.call(threads.spawn, &[state_ty, family, whole, run]);
        let handle = self.thread_of(threads, given_ty);
        let result = self.result_of(handle, state_ty);
        let fork = self.define(names[1], body, result, value);

        let mut body = Body::default();
        self.param(&mut body, "thread", Is::Of(handle));
        let thread = self.v(&body, "thread");
        let value = self.call(threads.join, &[given_ty, thread]);
        let wait = self.define(names[2], body, given_ty, value);
        vec![work, fork, wait]
    }
}

impl Forks {
    /// Two shapes of thread. The first has a state of two words and gives
    /// two words: it adds `by` to the cell at `at`, and gives `by` and the
    /// value that was there. The second has a state of one word and gives a
    /// token: it adds 1 to the cell.
    fn new(hand: &mut Hand) -> Forks {
        let atomic = Atomic::new(hand);
        let threads = Threads::new(hand);
        let mut roots = hand.fork(
            &atomic,
            &threads,
            ["work", "fork", "wait"],
            &[("at", Is::Cell), ("by", Is::Word), ("held", Is::Token)],
            &|hand, body| hand.field(body, "state", 1),
            &|hand, body| {
                (
                    vec![("by", Is::Word), ("old", Is::Word), ("held", Is::Token)],
                    vec![
                        hand.field(body, "state", 1),
                        hand.field(body, "did", 0),
                        hand.v(body, "held"),
                    ],
                )
            },
        );
        roots.extend(hand.fork(
            &atomic,
            &threads,
            ["bump", "forkbare", "waitbare"],
            &[("at", Is::Cell), ("held", Is::Token)],
            &|hand, _| hand.b.u64_lit(1),
            &|hand, body| (vec![("held", Is::Token)], vec![hand.v(body, "held")]),
        ));
        Forks { roots }
    }
}

/// The name of the variant a function gives back.
fn variant_given(program: &Program, name: &str) -> String {
    let [Ty::Variant(id)] = function(program, name).results[..] else {
        panic!("`{name}` gives back no variant");
    };
    program.variant(id).expect("the variant").name.clone()
}

/// `start` for the roots of the threads: a cell of the frame that holds 5
/// is handed to three threads, which add 3, 4 and 1 to it. Once they are
/// joined the status is what the cell holds and what the first two gave of
/// their state, 20, or 1 when a thread could not be made.
fn threads_start(program: &Program) -> String {
    let (full, bare) = (
        variant_given(program, "fork"),
        variant_given(program, "forkbare"),
    );
    assert_ne!(full, bare);
    "symbol exit(int)

function start() -> () {
b0():
    v0 = slot i64
    v1 = const 5
    store v0, v1
    v2 = const 3
    v3 = call hand_dfork(v0, v2)
    switch v3 { Ok => b1, Error => b5 }
b1(v4: ptr):
    v5 = const 4
    v6 = call hand_dfork(v0, v5)
    switch v6 { Ok => b2, Error => b6 }
b2(v7: ptr):
    v8 = call hand_dforkbare(v0)
    switch v8 { Ok => b3, Error => b7 }
b3(v9: ptr):
    v10, v11 = call hand_dwait(v4)
    v12, v13 = call hand_dwait(v7)
    call hand_dwaitbare(v9)
    v14 = load v0 : i64
    v15 = int add i64 v14, v10
    v16 = int add i64 v15, v12
    callsymbol exit(v16)
    unreachable
b4():
    v17 = const 1
    callsymbol exit(v17)
    unreachable
b5(v18: ptr, v19: i64):
    jump b4()
b6(v20: ptr, v21: i64):
    jump b4()
b7(v22: ptr):
    jump b4()
}
"
    .to_string()
}

/// The program of the threads, with its `start`.
fn threads_program() -> Program {
    let mut hand = Hand::new();
    let forks = Forks::new(&mut hand);
    let program = hand.lower(&forks.roots);
    let start = threads_start(&program);
    with_start(&program, &start)
}

#[test]
fn three_threads_add_to_one_cell_and_give_their_results_interpreted_and_built() {
    with_big_stack(|| {
        let program = threads_program();
        // 5 and 3, 4 and 1 in the cell, and the 3 and the 4 the threads gave.
        assert_eq!(ran_both_ways(&program, "threads"), "exit 20\n");
    });
}

#[test]
fn spawn_is_a_block_from_malloc_and_a_thread_on_an_entry_of_its_shape() {
    with_big_stack(|| {
        let program = threads_program();
        // `Thread(R)` is one word, and the state comes back with the error.
        let fork = function(&program, "fork");
        assert_eq!(param_types(fork), vec![Ty::Ptr, Ty::I64]);
        let [Ty::Variant(given)] = fork.results[..] else {
            panic!("{:?}", fork.results);
        };
        let ctors: Vec<(&str, &[Ty])> = program
            .variant(given)
            .expect("the variant")
            .ctors
            .iter()
            .map(|ctor| (ctor.name.as_str(), ctor.fields.as_slice()))
            .collect();
        assert_eq!(
            ctors,
            vec![("Ok", &[Ty::Ptr][..]), ("Error", &[Ty::Ptr, Ty::I64][..])]
        );
        let called = |function: &Function| -> Vec<String> {
            ops_of(function)
                .iter()
                .filter_map(|op| match op {
                    Op::CallSymbol { symbol, .. } => {
                        Some(program.symbol(*symbol).expect("the symbol").name.clone())
                    }
                    Op::ThreadCreate { entry, .. } => Some(format!(
                        "threadcreate {}",
                        program.function(*entry).expect("the entry").name
                    )),
                    Op::ThreadJoin { .. } => Some("threadjoin".to_string()),
                    _ => None,
                })
                .collect()
        };
        // One block for the state and the result, freed where no thread was
        // made.
        assert_eq!(
            called(fork),
            vec!["malloc", "threadcreate thread_entry", "free"]
        );
        assert_eq!(
            called(function(&program, "forkbare")),
            vec!["malloc", "threadcreate thread_entry_1", "free"]
        );
        // `join` waits, loads the result and frees the block.
        let wait = function(&program, "wait");
        assert_eq!(param_types(wait), vec![Ty::Ptr]);
        assert_eq!(wait.results, vec![Ty::I64, Ty::I64]);
        assert_eq!(called(wait), vec!["threadjoin", "free"]);
        let loads = |function: &Function| {
            ops_of(function)
                .iter()
                .filter(|op| matches!(op, Op::Load { .. }))
                .count()
        };
        assert_eq!(loads(wait), 3);
        // A result of no size is not loaded: the handle alone is.
        let wait = function(&program, "waitbare");
        assert_eq!(wait.results, vec![]);
        assert_eq!(called(wait), vec!["threadjoin", "free"]);
        assert_eq!(loads(wait), 1);
        // The entry takes the block, and calls the code address it holds on
        // the state it holds: the thread, its `Host` and its `Mask` are
        // not in the program.
        let entry = program
            .functions
            .iter()
            .find(|function| function.name == "thread_entry")
            .expect("the entry");
        assert_eq!(param_types(entry), vec![Ty::Ptr]);
        assert_eq!(entry.results, vec![]);
        let calls: Vec<Op> = ops_of(entry)
            .into_iter()
            .filter(|op| matches!(op, Op::CallCode { .. }))
            .collect();
        let [
            Op::CallCode {
                params, results, ..
            },
        ] = calls.as_slice()
        else {
            panic!("{calls:?}");
        };
        assert_eq!(params, &vec![Ty::Ptr, Ty::I64]);
        assert_eq!(results, &vec![Ty::I64, Ty::I64]);
        let work = function(&program, "work");
        assert_eq!(&param_types(work), params);
        assert_eq!(&work.results, results);
        // Two shapes, two entries, however many calls of `spawn` there are.
        let entries = program
            .functions
            .iter()
            .filter(|function| function.name.starts_with("thread_entry"))
            .count();
        assert_eq!(entries, 2);
    });
}

#[test]
fn a_thread_is_made_by_pthread_create_on_an_entry_c_calls() {
    with_big_stack(|| {
        let program = threads_program();
        let module = llvm(&program, Target::X8664Linux);
        assert!(
            module.contains("declare i32 @pthread_create(ptr, ptr, ptr, ptr)"),
            "{module}"
        );
        assert!(
            module.contains("declare i32 @pthread_join(i64, ptr)"),
            "{module}"
        );
        let fork = llvm_lines(&module, "hand_dfork").join("\n");
        // The handle is the first word of the block the thread is handed.
        assert!(
            fork.contains(
                "call i32 @pthread_create(ptr %v5, ptr null, ptr @t.thread_entry, ptr %v5)"
            ),
            "{fork}"
        );
        // C calls the entry with its own convention, and the entry calls the
        // function of the program with the plain one.
        let entry: Vec<&str> = module
            .lines()
            .skip_while(|line| !line.starts_with("define internal ptr @t.thread_entry("))
            .take_while(|line| *line != "}")
            .collect();
        assert_eq!(
            entry,
            vec![
                "define internal ptr @t.thread_entry(ptr noundef %arg) nounwind {",
                "b0:",
                "  call fastcc void @f.thread_entry(ptr noundef %arg)",
                "  ret ptr null",
            ]
        );
    });
}

/// A thread made and joined twice, in the text form.
const JOINED_TWICE: &str = "function worker(v0: ptr) -> () {
b0(v0: ptr):
    v1 = const 7
    store v0, v1
    return
}

function start() -> () {
b0():
    v0 = slot i64
    v1 = slot i64
    v2 = threadcreate v0, worker, v1
    v3 = load v0 : i64
    threadjoin v3
    threadjoin v3
    return
}

main = start
";

#[test]
fn the_interpreter_refuses_a_second_join_of_one_thread() {
    let program = parse_program(JOINED_TWICE).expect("the program reads");
    let found = run_with(&program, target(), Steps::DEFAULT, Strict::Yes);
    assert_eq!(found, Err(InterpError::NoThread { handle: 1 }));
}

/// Threads made and never joined until one is not made: the status is how
/// many were.
const UNTIL_NONE: &str = "variant Decision { yes; no; }
symbol exit(int)

function worker(v0: ptr) -> () {
b0(v0: ptr):
    return
}

function start() -> () {
b0():
    v0 = slot i64
    v1 = const 0
    jump b1(v1)
b1(v2: i64):
    v3 = threadcreate v0, worker, v0
    v4 = const 0
    v5 = compare eq i64 v3, v4 : Decision
    switch v5 { yes => b2, no => b3 }
b2():
    v6 = const 1
    v7 = int add i64 v2, v6
    jump b1(v7)
b3():
    callsymbol exit(v2)
    unreachable
}

main = start
";

#[test]
fn the_interpreter_makes_no_thread_past_its_budget() {
    // So the path of `spawn` where no thread was made runs in the
    // interpreter, as it does where the system has no room for a thread.
    let program = parse_program(UNTIL_NONE).expect("the program reads");
    let found = run_with(&program, target(), Steps::DEFAULT, Strict::No).expect("the program runs");
    assert_eq!(
        found.exit,
        i32::try_from(lus_backend::rir::interp::MOST_THREADS).unwrap_or(0)
    );
}

/// `memset` of four words with the byte 2, and the last word read back.
const SET_BYTES: &str = "symbol memset(ptr, int, i64) -> ptr
symbol exit(int)

function start() -> () {
b0():
    v0 = slot [i64; 4]
    v1 = const 2
    v2 = const 32
    v3 = callsymbol memset(v0, v1, v2)
    v4 = const 3
    v5 = elemaddr v0, i64, v4
    v6 = load v5 : i64
    v7 = const 56
    v8 = int lshr i64 v6, v7
    callsymbol exit(v8)
    unreachable
}

main = start
";

#[test]
fn the_interpreter_runs_memset_as_c_does() {
    let program = parse_program(SET_BYTES).expect("the program reads");
    let found =
        run_with(&program, target(), Steps::DEFAULT, Strict::Yes).expect("the program runs");
    // The top byte of the last word is the byte written.
    assert_eq!(found.exit, 2);
}

// ---- the registers of the hardware, and a prophecy --------------------------------------------

/// `read` and `write` of `device.lus` (`lang.md` 4.2) and `resolve` of
/// `prophecy.lus` (`lang.md` 4.9), with the binders each file gives them.
struct Registers {
    read: GlobalId,
    write: GlobalId,
    resolve: GlobalId,
    /// `(device)`, what `write` gives.
    written: TermId,
    /// `(rest, same, prophecy)`, what `resolve` gives.
    resolved: TermId,
    /// `(low: u64, high: u64)`, a block of two registers.
    pair: TermId,
}

impl Registers {
    fn new(hand: &mut Hand) -> Registers {
        use Is::{Erased, Token, Word};
        // `T: Type, at: Pointer(T), part: Part, device: Device(at, part)`.
        let head = |hand: &mut Hand| {
            let sort = hand.b.sort();
            let param = hand.b.written(Written::None, "T", sort);
            let under = hand.b.var(0);
            let at = hand.ref_of(under);
            vec![
                param,
                hand.b.written(Written::None, "at", at),
                hand.binder("part", Erased),
                hand.binder("device", Token),
            ]
        };
        // pub extern read: function (T: free Type, at: Pointer(T), part: Part,
        //     device: Device(at, part), plain: Plain(T)) -> (got: T, device);
        let mut binders = head(hand);
        binders.push(hand.binder("plain", Erased));
        let under = hand.b.var(4);
        let got = hand.b.written(Written::None, "got", under);
        let device = hand.binder("device", Token);
        let result = hand.b.tuple_ty(&[got, device]);
        let read = hand.declare_of("device.read", &binders, result);

        // pub extern write: function (T: free Type, at: Pointer(T), part: Part,
        //     device: Device(at, part), value: T) -> (device);
        let mut binders = head(hand);
        let under = hand.b.var(3);
        binders.push(hand.b.written(Written::None, "value", under));
        let written = hand.tuple_ty(&[("device", Token)]);
        let write = hand.declare_of("device.write", &binders, written);

        // pub extern resolve: function (V: free Type, name: Name, values: List(V),
        //     value: V, prophecy: Prophecy(name, values))
        //     -> (rest: List(V), same: Eq(values, .Prepend(value, rest)),
        //         prophecy: Prophecy(name, rest));
        let sort = hand.b.sort();
        let mut binders = vec![hand.b.written(Written::None, "V", sort)];
        binders.extend(hand.binders(&[("name", Erased), ("values", Erased)]));
        let under = hand.b.var(2);
        binders.push(hand.b.written(Written::None, "value", under));
        binders.push(hand.binder("prophecy", Token));
        let resolved = hand.tuple_ty(&[("rest", Erased), ("same", Erased), ("prophecy", Token)]);
        let resolve = hand.declare_of("prophecy.resolve", &binders, resolved);
        let pair = hand.tuple_ty(&[("low", Word), ("high", Word)]);
        Registers {
            read,
            write,
            resolve,
            written,
            resolved,
            pair,
        }
    }
}

impl Hand {
    /// `(got: of, device: Token)`, what `read` gives at `of`.
    fn got_ty(&mut self, of: TermId) -> TermId {
        self.tuple_ty(&[("got", Is::Of(of)), ("device", Is::Token)])
    }

    /// `name = device.read(of, at, held);`, of the address `at` in scope.
    fn read_register(&mut self, registers: &Registers, body: &mut Body, name: &str, of: TermId) {
        let args = [
            of,
            self.v(body, "at"),
            self.erased(),
            self.v(body, "held"),
            self.erased(),
        ];
        let call = self.call(registers.read, &args);
        let ty = self.got_ty(of);
        self.bind(body, name, ty, call);
    }

    /// `peek = function (at: Pointer(of), held: Token) -> of {
    ///     device.read(of, at, held).got
    /// }`
    fn peek(&mut self, registers: &Registers, name: &str, of: TermId) -> GlobalId {
        let mut body = Body::default();
        let cell = self.ref_of(of);
        self.param(&mut body, "at", Is::Of(cell));
        self.param(&mut body, "held", Is::Token);
        self.read_register(registers, &mut body, "read", of);
        let got = self.field(&body, "read", 0);
        self.define(name, body, of, got)
    }

    /// `poke = function (at: Pointer(of), value: of, held: Token) -> Token {
    ///     device.write(of, at, held, value).device
    /// }`
    fn poke(&mut self, registers: &Registers, name: &str, of: TermId) -> GlobalId {
        let mut body = Body::default();
        let cell = self.ref_of(of);
        self.param(&mut body, "at", Is::Of(cell));
        self.param(&mut body, "value", Is::Of(of));
        self.param(&mut body, "held", Is::Token);
        let args = [
            of,
            self.v(&body, "at"),
            self.erased(),
            self.v(&body, "held"),
            self.v(&body, "value"),
        ];
        let call = self.call(registers.write, &args);
        self.bind(&mut body, "wrote", registers.written, call);
        let device = self.field(&body, "wrote", 0);
        self.define(name, body, self.token, device)
    }

    /// `twice = function (at: Pointer(u64), held: Token) -> (first: u64, second: u64) {
    ///     first = device.read(u64, at, held);
    ///     second = device.read(u64, at, held);
    ///     (first = first.got, second = second.got)
    /// }`
    fn twice(&mut self, registers: &Registers) -> GlobalId {
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "held", Is::Token);
        self.read_register(registers, &mut body, "first", self.word);
        self.read_register(registers, &mut body, "second", self.word);
        let fields = [
            self.field(&body, "first", 0),
            self.field(&body, "second", 0),
        ];
        let value = self.b.tuple(registers.pair, &fields);
        self.define("twice", body, registers.pair, value)
    }

    /// `told = function (at: Pointer(u64), held: Token) -> Token {
    ///     read = device.read(u64, at, held);
    ///     prophecy.resolve(u64, value = read.got, held).prophecy
    /// }`
    fn told(&mut self, registers: &Registers) -> GlobalId {
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "held", Is::Token);
        self.read_register(registers, &mut body, "read", self.word);
        let args = [
            self.word,
            self.erased(),
            self.erased(),
            self.field(&body, "read", 0),
            self.v(&body, "held"),
        ];
        let call = self.call(registers.resolve, &args);
        self.bind(&mut body, "did", registers.resolved, call);
        let prophecy = self.field(&body, "did", 2);
        self.define("told", body, self.token, prophecy)
    }

    /// `known = function (value: u64, held: Token) -> Token {
    ///     prophecy.resolve(u64, value = value, held).prophecy
    /// }`
    fn known(&mut self, registers: &Registers) -> GlobalId {
        let mut body = Body::default();
        self.param(&mut body, "value", Is::Word);
        self.param(&mut body, "held", Is::Token);
        let args = [
            self.word,
            self.erased(),
            self.erased(),
            self.v(&body, "value"),
            self.v(&body, "held"),
        ];
        let call = self.call(registers.resolve, &args);
        self.bind(&mut body, "did", registers.resolved, call);
        let prophecy = self.field(&body, "did", 2);
        self.define("known", body, self.token, prophecy)
    }
}

/// The roots of the registers and of the prophecy, lowered.
fn registers_roots() -> Program {
    let mut hand = Hand::new();
    let registers = Registers::new(&mut hand);
    let (word, pair) = (hand.word, registers.pair);
    let roots = [
        hand.peek(&registers, "peek", word),
        hand.poke(&registers, "poke", word),
        hand.peek(&registers, "peeks", pair),
        hand.poke(&registers, "pokes", pair),
        hand.twice(&registers),
        hand.told(&registers),
        hand.known(&registers),
    ];
    hand.lower(&roots)
}

/// `start` for the roots of the registers: a cell of the frame stands for a
/// register, since the interpreter has no hardware. It holds 40, is read,
/// written 7 and read twice, and a block of two is written 3 and 5 and read.
/// The status is the sum, 62.
const REGISTERS_START: &str = "symbol exit(int)

function start() -> () {
b0():
    v0 = slot i64
    v1 = const 40
    store v0, v1
    v2 = call hand_dpeek(v0)
    v3 = const 7
    call hand_dpoke(v0, v3)
    v4, v5 = call hand_dtwice(v0)
    call hand_dtold(v0)
    call hand_dknown(v3)
    v6 = slot [i64; 2]
    v7 = const 3
    v8 = const 5
    call hand_dpokes(v6, v7, v8)
    v9, v10 = call hand_dpeeks(v6)
    v11 = int add i64 v2, v4
    v12 = int add i64 v11, v5
    v13 = int add i64 v12, v9
    v14 = int add i64 v13, v10
    callsymbol exit(v14)
    unreachable
}
";

#[test]
fn a_register_is_read_and_written_by_volatile_loads_and_stores_of_its_leaves() {
    with_big_stack(|| {
        let program = registers_roots();
        // The part is erased and the `Device` is a token: the address and
        // the value are all that is passed.
        let peek = function(&program, "peek");
        assert_eq!(param_types(peek), vec![Ty::Ptr]);
        assert_eq!(peek.results, vec![Ty::I64]);
        assert_eq!(
            ops_of(peek),
            vec![Op::Load {
                from: peek.params()[0].0,
                ty: Ty::I64,
                volatile: true,
                unaligned: false,
            }]
        );
        let poke = function(&program, "poke");
        assert_eq!(param_types(poke), vec![Ty::Ptr, Ty::I64]);
        assert_eq!(poke.results, vec![]);
        assert_eq!(
            ops_of(poke),
            vec![Op::Store {
                to: poke.params()[0].0,
                value: poke.params()[1].0,
                volatile: true,
                unaligned: false,
            }]
        );
        // A block of registers is one record: each leaf is one access.
        let volatile = |name: &str| {
            let ops = ops_of(function(&program, name));
            let loads = ops
                .iter()
                .filter(|op| matches!(op, Op::Load { volatile: true, .. }))
                .count();
            let stores = ops
                .iter()
                .filter(|op| matches!(op, Op::Store { volatile: true, .. }))
                .count();
            let plain = ops.iter().any(|op| {
                matches!(
                    op,
                    Op::Load {
                        volatile: false,
                        ..
                    } | Op::Store {
                        volatile: false,
                        ..
                    }
                )
            });
            assert!(!plain, "{name}: {ops:?}");
            (loads, stores)
        };
        assert_eq!(volatile("peeks"), (2, 0));
        assert_eq!(volatile("pokes"), (0, 2));
        assert_eq!(volatile("twice"), (2, 0));
        assert!(program.symbols.is_empty(), "{:?}", program.symbols);
    });
}

#[test]
fn resolve_is_no_instruction_and_its_value_is_computed() {
    with_big_stack(|| {
        let program = registers_roots();
        // The name, the list and the fact are erased and the `Prophecy` is
        // a token: the value is passed, and nothing is done with it.
        let known = function(&program, "known");
        assert_eq!(param_types(known), vec![Ty::I64]);
        assert_eq!(known.results, vec![]);
        assert_eq!(ops_of(known), vec![]);
        // The read that computes the value stays where it is written.
        let told = function(&program, "told");
        assert_eq!(
            ops_of(told),
            vec![Op::Load {
                from: told.params()[0].0,
                ty: Ty::I64,
                volatile: true,
                unaligned: false,
            }]
        );
        assert!(program.symbols.is_empty(), "{:?}", program.symbols);
    });
}

#[test]
fn the_registers_and_the_prophecy_give_the_same_interpreted_and_built() {
    with_big_stack(|| {
        let program = with_start(&registers_roots(), REGISTERS_START);
        assert_eq!(ran_both_ways(&program, "registers"), "exit 62\n");
    });
}

#[test]
fn each_access_of_a_register_is_kept_by_llvm_at_o2() {
    with_big_stack(|| {
        let program = with_start(&registers_roots(), REGISTERS_START);
        let module = llvm(&program, Target::Arm64Apple);
        let count = |name: &str, access: &str| {
            llvm_lines(&module, name)
                .iter()
                .filter(|line| line.contains(access))
                .count()
        };
        assert_eq!(count("hand_dpeek", "load volatile i64"), 1);
        assert_eq!(count("hand_dpoke", "store volatile i64"), 1);
        assert_eq!(count("hand_dtwice", "load volatile i64"), 2);
        assert_eq!(count("hand_dtold", "load volatile i64"), 1);
        // Two reads of one register may differ, and a read whose value
        // nothing uses is a read all the same.
        let module = module.replace("define internal fastcc", "define");
        let text = assembly(&module, Target::Arm64Apple, "arm_registers");
        let loads = |name: &str| {
            assembly_of(&text, &format!("_f.hand_d{name}"))
                .iter()
                .filter(|line| line.starts_with("ldr") || line.starts_with("ldp"))
                .count()
        };
        assert_eq!(loads("twice"), 2);
        assert_eq!(loads("told"), 1);
    });
}

// ---- the numbers of addresses -------------------------------------------------------------

/// The functions of `memory.lus` that go between an address and its number
/// (`lang.md` 2.10), `decide_address_equal`, and the two operators of `fixed_integers.lus` the
/// tests compute a number with.
struct Numbers {
    address: GlobalId,
    with_address: GlobalId,
    expose: GlobalId,
    /// `(number: u64, same, exposed, access)`.
    exposed: TermId,
    from_exposed: GlobalId,
    /// `(back: Pointer(u64), is, access)`, what `from_exposed` gives at `u64`.
    back: TermId,
    eq_ref: GlobalId,
    /// `.Unsigned` and `.Bits64`, the keys of `u64`.
    unsigned: CtorId,
    w64: CtorId,
    /// `fixed_integer_sum` and `fixed_integer_difference` of `fixed_integers.lus`.
    add: GlobalId,
    sub: GlobalId,
    /// `(sum: u64, eq)`, what both give.
    sum: TermId,
}

impl Numbers {
    fn new(hand: &mut Hand) -> Numbers {
        use Is::{Erased, Token, Word};
        // `T: Type`, then `name: Pointer(T)`.
        let with_cell = |hand: &mut Hand, name: &str, erased: bool| {
            let sort = hand.b.sort();
            let param = hand.b.written(Written::None, "T", sort);
            let under = hand.b.var(0);
            let at = hand.ref_of(under);
            let written = if erased {
                Written::Ghost
            } else {
                Written::None
            };
            vec![param, hand.b.written(written, name, at)]
        };
        // pub extern address: function (T: Type, at: Pointer(T)) -> u64;
        let binders = with_cell(hand, "at", false);
        let word = hand.word;
        let address = hand.function_of("memory.address", &binders, word);

        // pub extern with_address: function (T: Type, at: Pointer(T), a: u64,
        //     not_null: natural(a) != 0, fits: NaturalLess(add(natural(a), size(T)), pow2(64)))
        //     -> (to: Pointer(T), same: Eq(address(to), a));
        let mut binders = with_cell(hand, "at", false);
        binders.push(hand.binder("a", Word));
        binders.push(hand.binder("not_null", Erased));
        binders.push(hand.binder("fits", Erased));
        // Under `T`, `at`, `a`, `not_null` and `fits`.
        let under = hand.b.var(4);
        let to = hand.ref_of(under);
        let to = hand.b.written(Written::None, "to", to);
        let same = hand.binder("same", Erased);
        let result = hand.b.tuple_ty(&[to, same]);
        let with_address = hand.function_of("memory.with_address", &binders, result);
        let cell = hand.ref_of(hand.word);

        // pub extern expose: function (T: Type, at: Pointer(T), content: Content(T),
        //     part: Part, sized: NaturalLess(0, size(T)), access: Access(at, content, part))
        //     -> (number: u64, same: Eq(number, address(at)), exposed: Exposed(at), access);
        let mut binders = with_cell(hand, "at", false);
        binders.push(hand.binder("content", Erased));
        binders.push(hand.binder("part", Erased));
        binders.push(hand.binder("sized", Erased));
        binders.push(hand.binder("access", Token));
        let exposed = hand.tuple_ty(&[
            ("number", Word),
            ("same", Erased),
            ("exposed", Erased),
            ("access", Token),
        ]);
        let expose = hand.declare_of("memory.expose", &binders, exposed);

        // pub extern from_exposed: function (T: Type, a: u64, at: ghost Pointer(T),
        //     content: Content(T), part: Part, exposed: Exposed(at),
        //     same: Eq(natural(a), nat(address(at))), access: Access(at, content, part))
        //     -> (back: Pointer(T), is: Eq(back, at), access);
        let sort = hand.b.sort();
        let mut binders = vec![hand.b.written(Written::None, "T", sort)];
        binders.push(hand.binder("a", Word));
        let under = hand.b.var(1);
        let at = hand.ref_of(under);
        binders.push(hand.b.written(Written::Ghost, "at", at));
        binders.push(hand.binder("content", Erased));
        binders.push(hand.binder("part", Erased));
        binders.push(hand.binder("exposed", Erased));
        binders.push(hand.binder("same", Erased));
        binders.push(hand.binder("access", Token));
        // Under `T`, `a`, `at`, `content`, `part`, `exposed`, `same` and
        // `access`.
        let under = hand.b.var(7);
        let back = hand.ref_of(under);
        let back = hand.b.written(Written::None, "back", back);
        let is = hand.binder("is", Erased);
        let access = hand.binder("access", Token);
        let result = hand.b.tuple_ty(&[back, is, access]);
        let from_exposed = hand.declare_of("memory.from_exposed", &binders, result);
        let back = hand.tuple_ty(&[("back", Is::Of(cell)), ("is", Erased), ("access", Token)]);

        // decide_address_equal: function (T: Type, a: Pointer(T), b: Pointer(T))
        //     -> Dec(Eq(address(a), address(b)));
        let mut binders = with_cell(hand, "a", false);
        let under = hand.b.var(1);
        let other = hand.ref_of(under);
        binders.push(hand.b.written(Written::None, "b", other));
        let dec = hand.dec_ty();
        let eq_ref = hand.function_of("memory.decide_address_equal", &binders, dec);

        // `fixed_integer_sum` and `fixed_integer_difference` of `fixed_integers.lus`, at their two keys:
        // `Sign = ghost type { Unsigned, Signed }` and `Width = ghost type { Bits64 }`.
        let sign = hand.b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let unsigned = hand.b.declare_ctor(sign, "Unsigned", &[], &[]);
        hand.b.declare_ctor(sign, "Signed", &[], &[]);
        let width = hand.b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let w64 = hand.b.declare_ctor(width, "Bits64", &[], &[]);
        let sum = hand.tuple_ty(&[("sum", Word), ("eq", Erased)]);
        let (sign_ty, width_ty) = (hand.b.type_con(sign), hand.b.type_con(width));
        let mut operands = vec![
            hand.b.written(Written::None, "sign", sign_ty),
            hand.b.written(Written::None, "width", width_ty),
        ];
        for key in &mut operands {
            key.key = true;
        }
        operands.extend(hand.binders(&[("a", Word), ("b", Word), ("fits", Erased)]));
        let add = hand.function_of("fixed_integers.fixed_integer_sum", &operands, sum);
        let sub = hand.function_of("fixed_integers.fixed_integer_difference", &operands, sum);
        Numbers {
            address,
            with_address,
            expose,
            exposed,
            from_exposed,
            back,
            eq_ref,
            unsigned,
            w64,
            add,
            sub,
            sum,
        }
    }

    /// The arguments of `fixed_integer_sum` or `fixed_integer_difference` on two words: the keys
    /// of `u64`, the operands, and the proof.
    fn operands(&self, hand: &mut Hand, a: TermId, b: TermId) -> [TermId; 5] {
        let (sign, width) = (hand.b.ctor(self.unsigned), hand.b.ctor(self.w64));
        [sign, width, a, b, hand.erased()]
    }
}

impl Hand {
    /// `name = address(u64, at)`, of the address in scope under `at`.
    fn number_of(&mut self, numbers: &Numbers, body: &mut Body, name: &str, at: &str) {
        let args = [self.word, self.v(body, at)];
        let call = self.call(numbers.address, &args);
        self.bind(body, name, self.word, call);
    }

    /// `name = with_address(u64, at, a).to`, of the address and the number
    /// in scope under those names.
    fn at_number(&mut self, numbers: &Numbers, body: &mut Body, name: &str, at: &str, a: &str) {
        let args = [
            self.word,
            self.v(body, at),
            self.v(body, a),
            self.erased(),
            self.erased(),
        ];
        let call = self.call(numbers.with_address, &args);
        let to = self.b.proj(call, 0, "to");
        let cell = self.ref_of(self.word);
        self.bind(body, name, cell, to);
    }

    /// `name = atomic.load(at, .Sequential).got`, of the address in scope
    /// under `at`.
    fn load_from(&mut self, atomic: &Atomic, body: &mut Body, name: &str, at: &str) {
        let at = self.v(body, at);
        let args = self.atomic_args(body, &[at], &["Sequential"], &[10, 11, 13], 14);
        let call = self.call(atomic.load, &args);
        let read = format!("{name}_read");
        self.bind(body, &read, atomic.loaded, call);
        let got = self.field(body, &read, 0);
        self.bind(body, name, self.word, got);
    }

    /// The roots of the tests of the numbers of addresses.
    fn number_roots(&mut self) -> Vec<GlobalId> {
        let atomic = Atomic::new(self);
        let numbers = Numbers::new(self);
        let one = self.b.u64_lit(1);
        // tagged = function (at: Pointer(u64), held: Token) -> (tag: u64, got: u64) {
        //     n = address(at);
        //     marked = with_address(at, n + 1).to;    // a tag in the low bit
        //     m = address(marked);
        //     clean = with_address(marked, m - 1).to; // and taken out again
        //     (tag = m - n, got = atomic.load(clean).got)
        // }
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "held", Is::Token);
        self.number_of(&numbers, &mut body, "n", "at");
        let n = self.v(&body, "n");
        let args = numbers.operands(self, n, one);
        let call = self.call(numbers.add, &args);
        self.bind(&mut body, "up", numbers.sum, call);
        let sum = self.field(&body, "up", 0);
        self.bind(&mut body, "odd", self.word, sum);
        self.at_number(&numbers, &mut body, "marked", "at", "odd");
        self.number_of(&numbers, &mut body, "m", "marked");
        let m = self.v(&body, "m");
        let args = numbers.operands(self, m, one);
        let call = self.call(numbers.sub, &args);
        self.bind(&mut body, "down", numbers.sum, call);
        let difference = self.field(&body, "down", 0);
        self.bind(&mut body, "even", self.word, difference);
        self.at_number(&numbers, &mut body, "clean", "marked", "even");
        self.load_from(&atomic, &mut body, "got", "clean");
        let (m, n) = (self.v(&body, "m"), self.v(&body, "n"));
        let args = numbers.operands(self, m, n);
        let call = self.call(numbers.sub, &args);
        self.bind(&mut body, "apart", numbers.sum, call);
        let result = self.tuple_ty(&[("tag", Is::Word), ("got", Is::Word)]);
        let values = [self.field(&body, "apart", 0), self.v(&body, "got")];
        let value = self.b.tuple(result, &values);
        let tagged = self.define("tagged", body, result, value);

        // there = function (at: Pointer(u64), held: Token) -> u64 {
        //     seen = expose(at, held);
        //     back = from_exposed(seen.number, at, seen.access).back;
        //     atomic.load(back).got
        // }
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "held", Is::Token);
        let args = [
            self.word,
            self.v(&body, "at"),
            self.erased(),
            self.erased(),
            self.erased(),
            self.v(&body, "held"),
        ];
        let call = self.call(numbers.expose, &args);
        self.bind(&mut body, "seen", numbers.exposed, call);
        let args = [
            self.word,
            self.field(&body, "seen", 0),
            self.v(&body, "at"),
            self.erased(),
            self.erased(),
            self.erased(),
            self.erased(),
            self.field(&body, "seen", 3),
        ];
        let call = self.call(numbers.from_exposed, &args);
        self.bind(&mut body, "found", numbers.back, call);
        let cell = self.ref_of(self.word);
        let back = self.field(&body, "found", 0);
        self.bind(&mut body, "back", cell, back);
        self.load_from(&atomic, &mut body, "got", "back");
        let got = self.v(&body, "got");
        let there = self.define("there", body, self.word, got);

        // same = function (a: Pointer(u64), b: Pointer(u64)) -> u64 {
        //     match decide_address_equal(a, b) { .Yes { 1 } .No { 0 } }
        // }
        let mut body = Body::default();
        self.param(&mut body, "a", Is::Cell);
        self.param(&mut body, "b", Is::Cell);
        let args = [self.word, self.v(&body, "a"), self.v(&body, "b")];
        let test = self.call(numbers.eq_ref, &args);
        let none = self.b.u64_lit(0);
        let (dec, yes, no, motive) = (self.dec, self.yes, self.no, self.word);
        let value = self
            .b
            .match_on(test, dec, motive, &[(yes, one), (no, none)]);
        let same = self.define("same", body, self.word, value);
        vec![tagged, there, same]
    }
}

/// `start` for the roots of the numbers of addresses: a cell that holds 40
/// is read through an address that went through a tag, 1 and 40, and
/// through one that went through its exposed number, 40; it is at its own
/// address, 1, and not at another cell's, 0. The status is the sum, 82.
const NUMBERS_START: &str = "symbol exit(int)

function start() -> () {
b0():
    v0 = slot i64
    v1 = slot i64
    v2 = const 40
    store v0, v2
    v3, v4 = call hand_dtagged(v0)
    v5 = call hand_dthere(v0)
    v6 = call hand_dsame(v0, v0)
    v7 = call hand_dsame(v0, v1)
    v8 = int add i64 v3, v4
    v9 = int add i64 v8, v5
    v10 = int add i64 v9, v6
    v11 = int add i64 v10, v7
    callsymbol exit(v11)
    unreachable
}
";

/// The program of the numbers of addresses, with its `start`.
fn numbers_program() -> Program {
    let mut hand = Hand::new();
    let roots = hand.number_roots();
    let program = hand.lower(&roots);
    with_start(&program, NUMBERS_START)
}

#[test]
fn a_tag_in_the_low_bit_of_an_address_is_put_and_taken_out_interpreted_and_built() {
    with_big_stack(|| {
        let program = numbers_program();
        assert_eq!(ran_both_ways(&program, "numbers"), "exit 82\n");
    });
}

#[test]
fn the_number_of_an_address_exposes_nothing_and_with_address_is_an_offset() {
    with_big_stack(|| {
        let program = numbers_program();
        let tagged = function(&program, "tagged");
        let at = tagged.params()[0].0;
        let ops = ops_of(tagged);
        // `n = address(at)`.
        assert_eq!(ops[0], Op::Address { of: at });
        let moves: Vec<&Op> = ops
            .iter()
            .filter(|op| matches!(op, Op::Offset { .. }))
            .collect();
        // `with_address` moves the address it is given, so what it gives is
        // of the same allocation.
        let [Op::Offset { base, .. }, Op::Offset { base: marked, .. }] = moves.as_slice() else {
            panic!("{ops:?}");
        };
        assert_eq!(*base, at);
        assert_ne!(*marked, at);
        assert!(
            !ops.iter()
                .any(|op| matches!(op, Op::Expose { .. } | Op::FromExposed { .. })),
            "{ops:?}"
        );
        // `expose` and `from_exposed` are the only two that go through a
        // number: the erased address is not passed.
        let there = function(&program, "there");
        let at = there.params()[0].0;
        let ops = ops_of(there);
        let [
            Op::Expose { of },
            Op::FromExposed { number },
            Op::AtomicLoad { from, .. },
        ] = ops.as_slice()
        else {
            panic!("{ops:?}");
        };
        assert_eq!(*of, at);
        assert_ne!(number, from);
        // `==` on two addresses is one comparison.
        let same = function(&program, "same");
        let ops = ops_of(same);
        assert!(
            matches!(ops.first(), Some(Op::Equal { a, b, .. }) if a != b),
            "{ops:?}"
        );
    });
}

#[test]
fn address_is_ptrtoaddr_where_llvm_has_it_and_ptrtoint_where_it_has_not() {
    with_big_stack(|| {
        let program = numbers_program();
        let tagged = |module: &str| llvm_lines(module, "hand_dtagged");
        // The oldest LLVM this compiler writes for has no `ptrtoaddr`.
        let module = llvm(&program, target());
        let lines = tagged(&module);
        assert_eq!(lines[1], "%v1 = ptrtoint ptr %v0 to i64");
        assert!(
            lines
                .iter()
                .any(|line| line.contains("= getelementptr i8, ptr %v0, i64 ")),
            "{lines:?}"
        );
        let there = llvm_lines(&module, "hand_dthere");
        assert_eq!(there[1], "%v1 = ptrtoint ptr %v0 to i64");
        assert_eq!(there[2], "%v2 = inttoptr i64 %v1 to ptr");
        // LLVM 22 has it, and only `address` is written with it: `expose`
        // is the cast that exposes.
        assert_eq!(Dialect::of_llvm(21), Dialect::default());
        let newer = Dialect::of_llvm(22);
        let module = match emit_for(&program, target(), EmitOptions { facts: true }, newer) {
            Ok(module) => module,
            Err(error) => panic!("the program has no LLVM IR: {error:?}"),
        };
        assert_eq!(tagged(&module)[1], "%v1 = ptrtoaddr ptr %v0 to i64");
        let there = llvm_lines(&module, "hand_dthere");
        assert_eq!(there[1], "%v1 = ptrtoint ptr %v0 to i64");
    });
}

// ---- one byte: a number of eight bits, and a byte of memory ---------------------------------

/// A number of eight bits is narrowed from a word, stored, loaded, held in
/// a variant and widened again; a byte of the cell of a word is read at its
/// index, and one is written over its first. The status is 44 and 44, the
/// third byte, 3, and the first byte once it is written, 9: 100.
const ONE_BYTE: &str = "variant OptionI8 { some(i8); none; }
symbol exit(int)

function low(v0: i64) -> (i8) {
b0(v0: i64):
    v1 = convert i64 to i8 v0
    return v1
}

function keep(v0: ptr, v1: i8) -> (i64) {
b0(v0: ptr, v1: i8):
    store v0, v1
    v2 = load v0 : i8
    v3 = convert i8 to i64 v2
    return v3
}

function pick(v0: ptr) -> (i8) {
b0(v0: ptr):
    v1 = load v0 : OptionI8
    switch v1 { some => b1, none => b2 }
b1(v2: i8):
    return v2
b2():
    v3 = const 0
    v4 = convert i64 to i8 v3
    return v4
}

function piece(v0: ptr, v1: i64) -> (byte) {
b0(v0: ptr, v1: i64):
    v2 = elemaddr inbounds v0, byte, v1
    v3 = load v2 : byte
    return v3
}

function put(v0: ptr, v1: byte) -> () {
b0(v0: ptr, v1: byte):
    v2 = freeze v1
    store v0, v2
    return
}

function start() -> () {
b0():
    v0 = slot i64
    v1 = const 578437695752307201
    store v0, v1
    v2 = const 300
    v3 = call low(v2)
    v4 = slot i8
    v5 = call keep(v4, v3)
    v6 = slot OptionI8
    v7 = make OptionI8.some(v3)
    store v6, v7
    v8 = call pick(v6)
    v9 = convert i8 to i64 v8
    v10 = const 2
    v11 = call piece(v0, v10)
    v12 = numberof v11
    v13 = convert i8 to i64 v12
    v14 = const 9
    v15 = convert i64 to i8 v14
    v16 = byteof v15
    call put(v0, v16)
    v17 = load v0 : i64
    v18 = convert i64 to i8 v17
    v19 = convert i8 to i64 v18
    v20 = int add i64 v5, v9
    v21 = int add i64 v20, v13
    v22 = int add i64 v21, v19
    callsymbol exit(v22)
    unreachable
}

main = start
";

/// A text program, read and verified.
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
        panic!("{}\ndoes not verify:\n{text}", lines.join("\n"));
    }
    program
}

#[test]
fn a_number_of_eight_bits_and_a_byte_are_moved_interpreted_and_built() {
    let program = read(ONE_BYTE);
    assert_eq!(ran_both_ways(&program, "one_byte"), "exit 100\n");
}

#[test]
fn a_byte_is_one_byte_in_memory_and_a_variant_holds_it_right_after_its_tag() {
    let program = read(ONE_BYTE);
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let layouts = lus_backend::layout::Layouts::new(&program, target).expect("the layouts");
        for ty in [Ty::I8, Ty::Byte] {
            let found = layouts.of_ty(ty).expect("a scalar");
            assert_eq!((found.size, found.align), (1, 1), "{ty:?}");
            let array = layouts
                .of_lay(Lay::array(Lay::Leaf(ty), 5))
                .expect("an array");
            assert_eq!((array.size, array.align), (5, 1), "{ty:?}");
        }
        // A tag of one byte, and the byte right after it (`lang.md` 5).
        let option = layouts.of_variant(VariantId::new(0)).expect("the variant");
        assert_eq!((option.size, option.align), (2, 1));
        assert_eq!((option.tag_size, option.payload_offset), (1, 1));
    }
}

#[test]
fn a_byte_is_an_i8_that_is_not_said_to_be_defined_where_llvm_has_no_byte_type() {
    let program = read(ONE_BYTE);
    let module = llvm(&program, target());
    let head = |name: &str| -> String {
        let start = format!("@f.{name}(");
        module
            .lines()
            .find(|line| line.starts_with("define") && line.contains(&start))
            .unwrap_or_else(|| panic!("no {name} in:\n{module}"))
            .to_string()
    };
    // A number is said to be defined, as every other value is.
    assert_eq!(
        head("low"),
        "define internal fastcc noundef i8 @f.low(i64 noundef %v0) nounwind {"
    );
    assert_eq!(
        head("keep"),
        "define internal fastcc noundef i64 @f.keep(ptr noundef %v0, i8 noundef %v1) nounwind {"
    );
    // A byte is not, where it is given back and where it is taken.
    assert_eq!(
        head("piece"),
        "define internal fastcc i8 @f.piece(ptr noundef %v0, i64 noundef %v1) nounwind {"
    );
    assert_eq!(
        head("put"),
        "define internal fastcc void @f.put(ptr noundef %v0, i8 %v1) nounwind {"
    );
    assert_eq!(
        llvm_lines(&module, "piece"),
        vec![
            "b0:",
            "%v2 = getelementptr inbounds [1 x i8], ptr %v0, i64 %v1",
            "%v3 = load i8, ptr %v2, align 1",
            "ret i8 %v3",
        ]
    );
    assert_eq!(
        llvm_lines(&module, "put"),
        vec![
            "b0:",
            "%v2 = freeze i8 %v1",
            "store i8 %v2, ptr %v0, align 1",
            "ret void",
        ]
    );
    let start = llvm_lines(&module, "start").join("\n");
    assert!(
        start.contains("%v3 = call fastcc noundef i8 @f.low("),
        "{start}"
    );
    assert!(start.contains("%v11 = call fastcc i8 @f.piece("), "{start}");
    // The number of a byte is frozen, and the byte of a number is the number.
    assert!(start.contains("%v12 = freeze i8 %v11"), "{start}");
    assert!(start.contains("%v16 = bitcast i8 %v15 to i8"), "{start}");
    assert!(
        start.contains("call fastcc void @f.put(ptr noundef %v0, i8 %v16)"),
        "{start}"
    );
}

#[test]
fn a_byte_is_a_b8_where_llvm_has_the_byte_type() {
    let program = read(ONE_BYTE);
    assert!(!Dialect::of_llvm(22).byte_type);
    let newer = Dialect::of_llvm(23);
    assert!(newer.byte_type && newer.ptrtoaddr);
    let module = match emit_for(&program, target(), EmitOptions { facts: true }, newer) {
        Ok(module) => module,
        Err(error) => panic!("the program has no LLVM IR: {error:?}"),
    };
    assert_eq!(
        llvm_lines(&module, "piece"),
        vec![
            "b0:",
            "%v2 = getelementptr inbounds [1 x i8], ptr %v0, i64 %v1",
            "%v3 = load b8, ptr %v2, align 1",
            "ret b8 %v3",
        ]
    );
    assert_eq!(
        llvm_lines(&module, "put"),
        vec![
            "b0:",
            "%v2 = freeze b8 %v1",
            "store b8 %v2, ptr %v0, align 1",
            "ret void",
        ]
    );
    let start = llvm_lines(&module, "start").join("\n");
    assert!(start.contains("= bytecast b8 %v11 to i8"), "{start}");
    assert!(start.contains("%v16 = bitcast i8 %v15 to b8"), "{start}");
    // A number of eight bits is an `i8` on every LLVM.
    assert!(
        start.contains("%v3 = call fastcc noundef i8 @f.low("),
        "{start}"
    );
}

// ---- the rows of bytes.lus --------------------------------------------------------------------

/// The table of externs and the table of leaves over a core that declares
/// `Integer`, whose `u64` and `u8` the tests ask, `Byte` and `Pointer`, and the
/// externs of `bytes.lus` and of `memory.lus` the tests call, each under its
/// qualified name, which says which name of the table of the library it is.
/// The table reads that name and the types of a call, so each extern is
/// declared at a type of no interest.
struct Rows<'r> {
    b: Builder,
    cx: Cx<'r>,
    levels: LevelGraph,
    table: Leaves<'r>,
    externs: Externs,
    ids: BTreeMap<&'static str, GlobalId>,
    types: BTreeMap<&'static str, Value<'r>>,
}

impl<'r> Rows<'r> {
    fn new(region: &'r Region) -> Rows<'r> {
        let mut b = Builder::new();
        let mut qualified = BTreeMap::new();
        let mut terms = Vec::new();
        let mut scalar = |b: &mut Builder, name: &'static str, module: &str| {
            let many = b.sort_of(SortClass::Many);
            let short = name.rsplit('.').next().unwrap_or(name);
            let id = b.declare(short, many);
            qualified.insert(id, format!("{module}.{short}"));
            (id, b.global(id))
        };
        let (byte_id, byte) = scalar(&mut b, "Byte", "prelude");
        // extern Integer: function (sign: Sign, width: Width) -> free Type; and
        // `u64` and `u8` as `fixed_integers.lus` defines them.
        let sign = b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let unsigned = b.declare_ctor(sign, "Unsigned", &[], &[]);
        let width = b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let w8 = b.declare_ctor(width, "Bits8", &[], &[]);
        let w64 = b.declare_ctor(width, "Bits64", &[], &[]);
        let (sign_ty, width_ty) = (b.type_con(sign), b.type_con(width));
        let params = [
            b.written(Written::None, "sign", sign_ty),
            b.written(Written::None, "width", width_ty),
        ];
        let many = b.sort_of(SortClass::Many);
        let former_ty = b.pi(&params, many);
        let integer = b.declare("FixedInteger", former_ty);
        qualified.insert(integer, "fixed_integers.FixedInteger".to_string());
        let integer_of = |b: &mut Builder, width: CtorId| {
            let head = b.global(integer);
            let keys = [b.ctor(unsigned), b.ctor(width)];
            b.app(head, &keys)
        };
        let word = integer_of(&mut b, w64);
        let number = integer_of(&mut b, w8);
        let sort = b.sort();
        let param = b.written(Written::None, "T", sort);
        let many = b.sort_of(SortClass::Many);
        let ty = b.pi(&[param], many);
        let reference = b.declare("Pointer", ty);
        qualified.insert(reference, "memory.Pointer".to_string());
        terms.extend([("u64", word), ("u8", number), ("Byte", byte)]);
        for (name, of) in [("Ref(u64)", word), ("Ref(Byte)", byte)] {
            let head = b.global(reference);
            terms.push((name, b.app(head, &[of])));
        }
        let mut ids = BTreeMap::new();
        for name in [
            "bytes.number",
            "bytes.value",
            "memory.retype",
            "bytes.copy_bytes",
            "bytes.freeze_bytes",
            "memory.read_at",
            "memory.write_at",
            // An extern of a program, which is a C symbol.
            "hand.putc",
        ] {
            let short = name.rsplit('.').next().unwrap_or(name);
            let id = b.declare(short, word);
            qualified.insert(id, name.to_string());
            ids.insert(name, id);
        }
        // The keys it declares, and the types of the backend's table.
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersFixedInteger, Found::Global(integer));
        builtins.set(Known::FixedIntegersSign, Found::Type(sign));
        builtins.set(Known::FixedIntegersSignUnsigned, Found::Ctor(unsigned));
        builtins.set(Known::FixedIntegersWidth, Found::Type(width));
        builtins.set(Known::FixedIntegersWidthBits8, Found::Ctor(w8));
        builtins.set(Known::FixedIntegersWidthBits64, Found::Ctor(w64));
        builtins.set(Known::PreludeByte, Found::Global(byte_id));
        builtins.set(Known::MemoryPointer, Found::Global(reference));
        for (id, name) in &qualified {
            b.note_known(*id, name);
        }
        let levels = b.level_graph();
        let cx = b.take_cx(region);
        let types = terms
            .into_iter()
            .map(|(name, term)| {
                let value = eval(&cx, &Env::empty(), term).expect("a type evaluates");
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
            types,
        }
    }

    fn ty(&self, name: &str) -> Value<'r> {
        self.types
            .get(name)
            .cloned()
            .unwrap_or_else(|| panic!("no type {name}"))
    }

    /// An argument that holds nothing at runtime.
    fn erased(&self) -> ExternArg<'r> {
        ExternArg {
            presence: Presence::Erased,
            ty: self.ty("u64"),
            value: None,
        }
    }

    /// A `Type` argument.
    fn of_type(&self, name: &str) -> ExternArg<'r> {
        ExternArg {
            presence: Presence::Erased,
            ty: self.ty("u64"),
            value: Some(self.ty(name)),
        }
    }

    /// An argument of that type, in the program.
    fn runtime(&self, name: &str) -> ExternArg<'r> {
        ExternArg {
            presence: Presence::Leaves,
            ty: self.ty(name),
            value: None,
        }
    }

    /// Plans a call of an extern of the library with these arguments.
    fn plan(&mut self, qualified: &str, args: &[ExternArg<'r>]) -> Plan {
        self.try_plan(qualified, args)
            .unwrap_or_else(|error| panic!("{qualified} is planned: {error:?}"))
    }

    /// The same, or why the table refuses the call.
    fn try_plan(&mut self, qualified: &str, args: &[ExternArg<'r>]) -> Result<Plan, LowerError> {
        let id = *self.ids.get(qualified).expect("the extern is declared");
        let result = self.ty("u64");
        let call = ExternCall {
            extern_id: id,
            origin: Origin(1),
            depth: Lvl(0),
            scope: &[],
            args,
            result: &result,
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

    /// The leaves of a type.
    fn leaves(&mut self, name: &str) -> Vec<Ty> {
        let ty = self.ty(name);
        let b = &self.b;
        let names = |name: Name| b.text(name);
        self.table
            .leaves_of(&mut self.cx, &mut self.levels, &names, Lvl(0), &ty)
            .expect("the type has leaves")
    }
}

/// The plans of the calls `bytes_main` writes.
struct BytePlans {
    bytes_of: Plan,
    value_at: Plan,
    number: Plan,
    value: Plan,
    read_at: Plan,
    write_at: Plan,
    copy_bytes: Plan,
    freeze_bytes: Plan,
}

impl BytePlans {
    fn new(rows: &mut Rows<'_>) -> BytePlans {
        let (erased, cell, raw) = (
            rows.erased(),
            rows.runtime("Ref(u64)"),
            rows.runtime("Ref(Byte)"),
        );
        let (word, byte) = (rows.runtime("u64"), rows.runtime("Byte"));
        // retype(T, U, at): the bytes of a cell, and the cell over bytes.
        let bytes_of = rows.plan(
            "memory.retype",
            &[rows.of_type("u64"), rows.of_type("Byte"), cell],
        );
        let value_at = rows.plan(
            "memory.retype",
            &[rows.of_type("Byte"), rows.of_type("u64"), raw.clone()],
        );
        let number = rows.plan("bytes.number", &[rows.runtime("u8")]);
        let value = rows.plan("bytes.value", std::slice::from_ref(&byte));
        // read_at(T, n, at, cells, part, i, inside, full, access)
        let args = [
            rows.of_type("Byte"),
            erased.clone(),
            raw.clone(),
            erased.clone(),
            erased.clone(),
            word.clone(),
            erased.clone(),
            erased.clone(),
            erased.clone(),
        ];
        let read_at = rows.plan("memory.read_at", &args);
        // write_at(T, n, at, cells, i, inside, empty, access, value)
        let args = [
            rows.of_type("Byte"),
            erased.clone(),
            raw.clone(),
            erased.clone(),
            word.clone(),
            erased.clone(),
            erased.clone(),
            erased.clone(),
            byte,
        ];
        let write_at = rows.plan("memory.write_at", &args);
        // copy_bytes(n, count, same, cells, old, part, source, target, from, to)
        let args = [
            erased.clone(),
            word.clone(),
            erased.clone(),
            erased.clone(),
            erased.clone(),
            erased.clone(),
            raw.clone(),
            raw.clone(),
            erased.clone(),
            erased.clone(),
        ];
        let copy_bytes = rows.plan("bytes.copy_bytes", &args);
        // freeze_bytes(n, count, same, cells, at, access)
        let args = [
            erased.clone(),
            word,
            erased.clone(),
            erased.clone(),
            raw,
            erased,
        ];
        let freeze_bytes = rows.plan("bytes.freeze_bytes", &args);
        BytePlans {
            bytes_of,
            value_at,
            number,
            value,
            read_at,
            write_at,
            copy_bytes,
            freeze_bytes,
        }
    }
}

/// Writes one planned call where the function has got to, and gives its
/// leaves and the block that is open after it.
fn call(
    plan: &Plan,
    function: &mut FunctionBuilder<'_>,
    at: BlockId,
    args: &[Vec<ValueId>],
) -> (Vec<ValueId>, BlockId) {
    let (program, body) = function.parts();
    let done = plan
        .emit(program, body, at, args)
        .unwrap_or_else(|error| panic!("the call is written: {error:?}"));
    assert!(!done.ended);
    (done.leaves, done.block)
}

/// One instruction that defines one value.
fn one(function: &mut FunctionBuilder<'_>, op: Op) -> ValueId {
    function.op(op).expect("an instruction")[0]
}

/// A program whose `main` goes through the rows of `bytes.lus`:
///
/// ```text
/// cell: u64 = 0x0807060504030201;
/// raw = bytes_of(cell.pointer);
/// second = value(raw[1]);                    // 2
/// mut raw[0] = number(171);
/// held = read(value_at(raw));                // 0x08070605040302AB
/// copy_bytes(count = 8, source = raw, target = bytes_of(other.pointer));
/// freeze_bytes(count = 8, at = bytes_of(other.pointer));
/// there: Pointer(u64) = cell.pointer;                // an address in a cell,
/// for i in 0..8 { back_raw[i] = there_raw[i] }   // copied byte by byte
/// through = read(read(back.pointer));            // and read through
/// ```
///
/// The status is `second` and the low byte of what `other` holds, 173, or 1
/// when the address that was copied byte by byte does not read what `cell`
/// holds.
fn bytes_program() -> Program {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let plans = BytePlans::new(&mut rows);
    let builder = rows.table.builder_mut();
    let exit = builder
        .symbol("exit", vec![CType::Int], None)
        .expect("exit is declared");
    let ctor = |name: &str| CtorDef {
        name: name.to_string(),
        fields: Vec::new(),
        memory: None,
    };
    let same = builder
        .variant("Same", vec![ctor("yes"), ctor("no")])
        .expect("a variant");
    let main = builder
        .declare_function("main", Vec::new())
        .expect("main is declared");
    let mut function = builder.function(main).expect("main opens");
    let f = &mut function;
    let (mut at, _) = f.block(&[]).expect("an entry");
    let word = Lay::Leaf(Ty::I64);
    let load = |f: &mut FunctionBuilder<'_>, from: ValueId, ty: Ty| {
        one(
            f,
            Op::Load {
                from,
                ty,
                volatile: false,
                unaligned: false,
            },
        )
    };
    let store = |f: &mut FunctionBuilder<'_>, to: ValueId, value: ValueId| {
        f.op(Op::Store {
            to,
            value,
            volatile: false,
            unaligned: false,
        })
        .expect("a store");
    };
    let cell = one(f, Op::Slot(word.clone()));
    let other = one(f, Op::Slot(word.clone()));
    let start = one(f, Op::ConstI64(0x0807_0605_0403_0201));
    store(f, cell, start);
    let none = Vec::new();
    // raw = bytes_of(cell.pointer): the same address.
    let (raw, _) = call(
        &plans.bytes_of,
        f,
        at,
        &[none.clone(), none.clone(), vec![cell]],
    );
    assert_eq!(raw, vec![cell]);
    // second = value(raw[1]).
    let index = one(f, Op::ConstI64(1));
    let args = [
        none.clone(),
        none.clone(),
        raw.clone(),
        none.clone(),
        none.clone(),
        vec![index],
        none.clone(),
        none.clone(),
        none.clone(),
    ];
    let (byte, _) = call(&plans.read_at, f, at, &args);
    let (second, _) = call(&plans.value, f, at, &[byte]);
    let second = one(
        f,
        Op::Convert {
            from: Ty::I8,
            signed: false,
            to: Ty::I64,
            a: second[0],
        },
    );
    // mut raw[0] = number(171).
    let wide = one(f, Op::ConstI64(171));
    let narrow = one(
        f,
        Op::Convert {
            from: Ty::I64,
            signed: false,
            to: Ty::I8,
            a: wide,
        },
    );
    let (byte, _) = call(&plans.number, f, at, &[vec![narrow]]);
    let first = one(f, Op::ConstI64(0));
    let write = |index: ValueId, raw: &[ValueId], byte: &[ValueId]| {
        [
            Vec::new(),
            Vec::new(),
            raw.to_vec(),
            Vec::new(),
            vec![index],
            Vec::new(),
            Vec::new(),
            Vec::new(),
            byte.to_vec(),
        ]
    };
    call(&plans.write_at, f, at, &write(first, &raw, &byte));
    // held = read(value_at(raw)).
    let (back, _) = call(
        &plans.value_at,
        f,
        at,
        &[none.clone(), none.clone(), raw.clone()],
    );
    assert_eq!(back, vec![cell]);
    let held = load(f, back[0], Ty::I64);
    // copy_bytes(count = 8, source = raw, target = bytes_of(other.pointer)).
    let (other_raw, _) = call(
        &plans.bytes_of,
        f,
        at,
        &[none.clone(), none.clone(), vec![other]],
    );
    let count = one(f, Op::ConstI64(8));
    let args = [
        none.clone(),
        vec![count],
        none.clone(),
        none.clone(),
        none.clone(),
        none.clone(),
        raw.clone(),
        other_raw.clone(),
        none.clone(),
        none.clone(),
    ];
    call(&plans.copy_bytes, f, at, &args);
    // freeze_bytes(count = 8, at = bytes_of(other.pointer)): a loop.
    let args = [
        none.clone(),
        vec![count],
        none.clone(),
        none.clone(),
        other_raw,
        none.clone(),
    ];
    let (_, after) = call(&plans.freeze_bytes, f, at, &args);
    assert_ne!(after, at);
    at = after;
    let copied = load(f, other, Ty::I64);
    // An address in a cell, copied byte by byte into another cell.
    let there = one(f, Op::Slot(Lay::Leaf(Ty::Ptr)));
    let landed = one(f, Op::Slot(Lay::Leaf(Ty::Ptr)));
    store(f, there, cell);
    for number in 0..8 {
        let index = one(f, Op::ConstI64(number));
        let args = [
            none.clone(),
            none.clone(),
            vec![there],
            none.clone(),
            none.clone(),
            vec![index],
            none.clone(),
            none.clone(),
            none.clone(),
        ];
        let (byte, _) = call(&plans.read_at, f, at, &args);
        call(&plans.write_at, f, at, &write(index, &[landed], &byte));
    }
    let address = load(f, landed, Ty::Ptr);
    let through = load(f, address, Ty::I64);
    // The status.
    let low = one(
        f,
        Op::Convert {
            from: Ty::I64,
            signed: false,
            to: Ty::I8,
            a: copied,
        },
    );
    let low = one(
        f,
        Op::Convert {
            from: Ty::I8,
            signed: false,
            to: Ty::I64,
            a: low,
        },
    );
    let status = one(
        f,
        Op::Int {
            op: IntOp::Add(Wrap::May),
            ty: Ty::I64,
            a: second,
            b: low,
        },
    );
    let agree = one(
        f,
        Op::IntCompare {
            op: Compare::Equal,
            ty: Ty::I64,
            a: through,
            b: held,
            dec: same,
        },
    );
    let (yes, _) = f.block(&[]).expect("a block");
    let (no, _) = f.block(&[]).expect("a block");
    f.at(at).expect("the block is open");
    f.end(End::Switch {
        on: agree,
        arms: vec![(0, yes), (1, no)],
    })
    .expect("a switch");
    for (block, status) in [(yes, Some(status)), (no, None)] {
        f.at(block).expect("the block");
        let status = match status {
            Some(status) => status,
            None => one(f, Op::ConstI64(1)),
        };
        f.op(Op::CallSymbol {
            symbol: exit,
            args: vec![CArg::Leaf(status)],
        })
        .expect("a call of exit");
        f.end(End::Unreachable).expect("an end");
    }
    function.finish().expect("main is whole");
    let mut table = rows.table;
    table.builder_mut().set_main(main).expect("main is set");
    let (_, builder) = table.into_parts();
    let program = builder.finish().expect("the program is whole");
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(|error| error.describe(&program)).collect();
        panic!("the program does not verify:\n{}", lines.join("\n"));
    }
    program
}

#[test]
fn u8_and_byte_are_one_leaf_each_of_the_table_of_declared_types() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    assert_eq!(rows.leaves("u8"), vec![Ty::I8]);
    assert_eq!(rows.leaves("Byte"), vec![Ty::Byte]);
    assert_eq!(rows.leaves("Ref(Byte)"), vec![Ty::Ptr]);
}

#[test]
fn the_rows_of_bytes_give_the_same_interpreted_and_built() {
    let program = bytes_program();
    assert_eq!(ran_both_ways(&program, "bytes"), "exit 173\n");
}

#[test]
fn each_row_of_bytes_is_what_the_table_says_of_it() {
    let program = bytes_program();
    let main = &program.functions[0];
    let ops = ops_of(main);
    let count = |is: &dyn Fn(&Op) -> bool| ops.iter().filter(|op| is(op)).count();
    // `number` and `value` are one conversion each: once for the byte that
    // is read and once for the one that is written.
    assert_eq!(count(&|op| matches!(op, Op::NumberOf { .. })), 1);
    assert_eq!(count(&|op| matches!(op, Op::ByteOf { .. })), 1);
    // `copy_bytes` is one call of `memcpy`, with the target first.
    let copies: Vec<&Op> = ops
        .iter()
        .filter(|op| {
            matches!(op, Op::CallSymbol { symbol, .. }
                if program.symbol(*symbol).is_some_and(|found| found.name == "memcpy"))
        })
        .collect();
    assert_eq!(copies.len(), 1);
    // `freeze_bytes` is a load, a `freeze` and a store, in a loop.
    let turn = main
        .blocks
        .iter()
        .find(|block| {
            block
                .insts
                .iter()
                .any(|inst| matches!(inst.op, Op::Freeze { .. }))
        })
        .expect("the turn of the loop");
    let kinds: Vec<&str> = turn
        .insts
        .iter()
        .map(|inst| match &inst.op {
            Op::ElemAddr {
                of: Lay::Leaf(Ty::Byte),
                in_bounds: true,
                ..
            } => "address",
            Op::Load { ty: Ty::Byte, .. } => "load",
            Op::Freeze { .. } => "freeze",
            Op::Store { .. } => "store",
            Op::ConstI64(1) => "one",
            Op::Int {
                op: IntOp::Add(Wrap::NotUnsigned),
                ..
            } => "next",
            other => panic!("{other:?}"),
        })
        .collect();
    assert_eq!(
        kinds,
        vec!["address", "load", "freeze", "store", "one", "next"]
    );
    assert!(matches!(turn.end, End::Jump { .. }));
    // A byte of the cell of an address is read and written as a byte: the
    // loads and stores of the copy are of that type.
    let byte_loads = count(&|op| matches!(op, Op::Load { ty: Ty::Byte, .. }));
    assert_eq!(byte_loads, 1 + 1 + 8);
}

/// A `memcpy` whose target starts inside its source.
const COPY_OVER_ITSELF: &str = "symbol memcpy(ptr, const ptr, i64) -> ptr

function start() -> () {
b0():
    v0 = slot [i64; 2]
    v1 = const 1
    v2 = elemaddr v0, byte, v1
    v3 = const 8
    v4 = callsymbol memcpy(v2, v0, v3)
    return
}

main = start
";

#[test]
fn the_interpreter_refuses_a_memcpy_between_two_ranges_that_overlap() {
    let program = read(COPY_OVER_ITSELF);
    let found = run_with(&program, target(), Steps::DEFAULT, Strict::Yes);
    assert!(
        matches!(found, Err(InterpError::Overlap { size: 8, .. })),
        "{found:?}"
    );
}

#[test]
fn a_c_symbol_takes_a_u8_as_a_number_of_eight_bits_and_a_byte_as_a_byte() {
    let region = Region::new();
    let mut rows = Rows::new(&region);
    let found = rows.try_plan("hand.putc", &[rows.runtime("u8")]);
    assert!(found.is_ok(), "{found:?}");
    let params = |rows: &Rows| {
        let program = rows.table.builder().program();
        let symbol = program
            .symbols
            .iter()
            .find(|symbol| symbol.name == "putc")
            .expect("the symbol is declared");
        symbol.params.clone()
    };
    assert_eq!(params(&rows), vec![CType::Leaf(Ty::I8)]);
    // A `Byte` is another C type, and C has one prototype for a name.
    let found = rows.try_plan("hand.putc", &[rows.runtime("Byte")]);
    assert!(
        matches!(&found, Err(LowerError::SymbolHasTwoTypes { second, .. })
            if second.0 == [CType::Leaf(Ty::Byte)]),
        "{found:?}"
    );
    assert_eq!(params(&rows), vec![CType::Leaf(Ty::I8)]);
}

// ---- the integers of fixed_integers.lus, generic in their sign and width -----------------------------

/// The integers as `fixed_integers.lus` declares them (`lang.md` 2.11): `Sign` and
/// `Width`, `FixedInteger(sign, width)`, which the hand declares, and four of its
/// externs with the binders the file gives each, generic in their keys.
struct Machine {
    /// `Integer`, the former.
    integer: GlobalId,
    sign: TypeConId,
    width: TypeConId,
    keys: BTreeMap<&'static str, CtorId>,
    add_exact: GlobalId,
    lt: GlobalId,
    div_checked: GlobalId,
    convert_wrap: GlobalId,
}

impl Machine {
    fn new(hand: &mut Hand) -> Machine {
        let integer = hand.integer;
        let mut machine = Machine {
            integer,
            sign: hand.sign,
            width: hand.width,
            keys: hand.keys.clone(),
            add_exact: integer,
            lt: integer,
            div_checked: integer,
            convert_wrap: integer,
        };
        let fact = hand.fact_ty;
        // fixed_integer_sum(sign: const Sign, width: const Width, a: FixedInteger(sign,
        // width), b: FixedInteger(sign, width), fits: ghost Fact, under: ghost Fact)
        //     -> (sum: FixedInteger(sign, width), same: ghost Fact)
        let mut binders = machine.keyed(hand, &["sign", "width"]);
        binders.push(machine.operand(hand, "a", 1, 0));
        binders.push(machine.operand(hand, "b", 2, 1));
        binders.push(hand.b.erased("fits", fact));
        binders.push(hand.b.erased("under", fact));
        let sum = machine.operand(hand, "sum", 5, 4);
        let same = hand.b.erased("same", fact);
        let result = hand.b.tuple_ty(&[sum, same]);
        machine.add_exact = hand.function_of("fixed_integers.fixed_integer_sum", &binders, result);
        // lt(sign, width, a, b) -> Dec
        let dec = hand.dec_ty();
        machine.lt = hand.function_of(
            "fixed_integers.decide_fixed_integer_less",
            &binders[..4],
            dec,
        );
        // div_checked(sign, width, a, b) -> Result(FixedInteger(sign, width), Fact)
        let quotient = machine.of(hand, 3, 2);
        let result = hand.result_of(quotient, fact);
        machine.div_checked =
            hand.function_of("fixed_integers.checked_quotient", &binders[..4], result);
        // convert_wrap(from_sign, from_width, to_sign, to_width, x:
        // Integer(from_sign, from_width))
        //     -> (bits: Integer(to_sign, to_width), same: ghost Fact)
        let mut binders = machine.keyed(hand, &["from_sign", "from_width", "to_sign", "to_width"]);
        binders.push(machine.operand(hand, "x", 3, 2));
        let bits = machine.operand(hand, "bits", 2, 1);
        let same = hand.b.erased("same", fact);
        let result = hand.b.tuple_ty(&[bits, same]);
        machine.convert_wrap =
            hand.function_of("fixed_integers.wrapping_convert", &binders, result);
        machine
    }

    /// The keys of a declaration: a `const Sign` and a `const Width` by
    /// turns.
    fn keyed(&self, hand: &mut Hand, names: &[&str]) -> Vec<Binder> {
        let mut binders = Vec::new();
        for (index, name) in names.iter().enumerate() {
            let ty = match index % 2 {
                0 => hand.b.type_con(self.sign),
                _ => hand.b.type_con(self.width),
            };
            let mut binder = hand.b.written(Written::None, name, ty);
            binder.key = true;
            binders.push(binder);
        }
        binders
    }

    /// `FixedInteger(sign, width)` of two variables in scope, by their indices.
    fn of(&self, hand: &mut Hand, sign: u32, width: u32) -> TermId {
        let head = hand.b.global(self.integer);
        let args = [hand.b.var(sign), hand.b.var(width)];
        hand.b.app(head, &args)
    }

    /// A binder of the type `FixedInteger(sign, width)` of two variables.
    fn operand(&self, hand: &mut Hand, name: &str, sign: u32, width: u32) -> Binder {
        let ty = self.of(hand, sign, width);
        hand.b.written(Written::None, name, ty)
    }

    /// A key, a value: `.Signed`, `.Bits16`.
    fn key(&self, hand: &mut Hand, name: &str) -> TermId {
        hand.b.ctor(*self.keys.get(name).expect("a key"))
    }

    /// `FixedInteger(sign, width)` of two closed keys.
    fn ty(&self, hand: &mut Hand, sign: &str, width: &str) -> TermId {
        let head = hand.b.global(self.integer);
        let args = [self.key(hand, sign), self.key(hand, width)];
        hand.b.app(head, &args)
    }
}

/// The roots `INTEGERS_START` calls, each one call of an extern of
/// `fixed_integers.lus` at closed keys:
///
/// ```text
/// sum = function (a: i16, b: i16) -> i16 {
///     fixed_integer_sum(a, b, sign = .Signed, width = .Bits16).sum
/// }
/// below = function (a: i16, b: i16) -> Dec { lt(a, b, sign = .Signed, width = .Bits16) }
/// over = function (a: u8, b: u8) -> Result(u8, Fact) {
///     div_checked(a, b, sign = .Unsigned, width = .Bits8)
/// }
/// bits = function (x: i8) -> u32 {
///     convert_wrap(x, from_sign = .Signed, from_width = .Bits8, to_sign =
///     .Unsigned, to_width = .Bits32).bits
/// }
/// ```
fn integers_roots() -> Program {
    let mut hand = Hand::new();
    let machine = Machine::new(&mut hand);
    let i16_ty = machine.ty(&mut hand, "Signed", "Bits16");
    let u8_ty = machine.ty(&mut hand, "Unsigned", "Bits8");
    let i8_ty = machine.ty(&mut hand, "Signed", "Bits8");
    let u32_ty = machine.ty(&mut hand, "Unsigned", "Bits32");
    let fact = hand.fact_ty;
    let keys = |hand: &mut Hand, names: &[&str]| -> Vec<TermId> {
        names.iter().map(|name| machine.key(hand, name)).collect()
    };
    let mut roots = Vec::new();
    // sum
    let mut body = Body::default();
    hand.param(&mut body, "a", Is::Of(i16_ty));
    hand.param(&mut body, "b", Is::Of(i16_ty));
    let mut args = keys(&mut hand, &["Signed", "Bits16"]);
    args.extend([hand.v(&body, "a"), hand.v(&body, "b")]);
    args.extend([hand.erased(), hand.erased()]);
    let call = hand.call(machine.add_exact, &args);
    let summed = hand.tuple_ty(&[("sum", Is::Of(i16_ty)), ("same", Is::Erased)]);
    hand.bind(&mut body, "added", summed, call);
    let sum = hand.field(&body, "added", 0);
    roots.push(hand.define("sum", body, i16_ty, sum));
    // below
    let mut body = Body::default();
    hand.param(&mut body, "a", Is::Of(i16_ty));
    hand.param(&mut body, "b", Is::Of(i16_ty));
    let mut args = keys(&mut hand, &["Signed", "Bits16"]);
    args.extend([hand.v(&body, "a"), hand.v(&body, "b")]);
    let call = hand.call(machine.lt, &args);
    let dec = hand.dec_ty();
    roots.push(hand.define("below", body, dec, call));
    // over
    let mut body = Body::default();
    hand.param(&mut body, "a", Is::Of(u8_ty));
    hand.param(&mut body, "b", Is::Of(u8_ty));
    let mut args = keys(&mut hand, &["Unsigned", "Bits8"]);
    args.extend([hand.v(&body, "a"), hand.v(&body, "b")]);
    let call = hand.call(machine.div_checked, &args);
    let result = hand.result_of(u8_ty, fact);
    roots.push(hand.define("over", body, result, call));
    // bits
    let mut body = Body::default();
    hand.param(&mut body, "x", Is::Of(i8_ty));
    let mut args = keys(&mut hand, &["Signed", "Bits8", "Unsigned", "Bits32"]);
    args.push(hand.v(&body, "x"));
    let call = hand.call(machine.convert_wrap, &args);
    let cut = hand.tuple_ty(&[("bits", Is::Of(u32_ty)), ("same", Is::Erased)]);
    hand.bind(&mut body, "converted", cut, call);
    let bits = hand.field(&body, "converted", 0);
    roots.push(hand.define("bits", body, u32_ty, bits));
    hand.lower(&roots)
}

/// Calls the four roots: -7 + 4 is -3; -3 is below 4; 200 / 7 is 28 and
/// 200 / 0 is refused; -3 as a `u32` is 4294967293. The status is 3 + 28,
/// and 1 where an answer is another.
const INTEGERS_START: &str = "symbol exit(int)
variant Same { yes; no; }

function start() -> () {
b0():
    v0 = const i16 65529
    v1 = const i16 4
    v2 = call hand_dsum(v0, v1)
    v3 = const i16 65533
    v4 = compare eq i16 v2, v3 : Same
    switch v4 { yes => b1, no => b9 }
b1():
    v5 = call hand_dbelow(v2, v1)
    switch v5 { Yes => b2, No => b9 }
b2():
    v6 = const i8 200
    v7 = const i8 7
    v8 = call hand_dover(v6, v7)
    switch v8 { Ok => b3, Error => b9 }
b3(v9: i8):
    v10 = const i8 0
    v11 = call hand_dover(v6, v10)
    switch v11 { Ok => b4, Error => b5 }
b4(v12: i8):
    jump b9()
b5():
    v13 = convert signed i16 to i8 v2
    v14 = call hand_dbits(v13)
    v15 = const i32 4294967293
    v16 = compare eq i32 v14, v15 : Same
    switch v16 { yes => b6, no => b9 }
b6():
    v17 = convert i8 to i64 v9
    v18 = const 3
    v19 = int add i64 v17, v18
    callsymbol exit(v19)
    unreachable
b9():
    v20 = const 1
    callsymbol exit(v20)
    unreachable
}
";

/// The text of `INTEGERS_START` with its last block numbered after the
/// others, as the text form wants them.
fn integers_start() -> String {
    INTEGERS_START.replace("b9", "b7")
}

#[test]
fn a_call_of_an_extern_of_the_integers_is_the_instruction_of_its_keys() {
    with_big_stack(|| {
        let program = integers_roots();
        let sum = function(&program, "sum");
        assert_eq!(param_types(sum), vec![Ty::I16, Ty::I16]);
        assert_eq!(sum.results, vec![Ty::I16]);
        let (a, b) = (sum.params()[0].0, sum.params()[1].0);
        // The keys are nothing at the call, and the facts are erased.
        assert_eq!(
            ops_of(sum),
            vec![Op::Int {
                op: IntOp::Add(Wrap::NotSigned),
                ty: Ty::I16,
                a,
                b
            }]
        );
        let below = function(&program, "below");
        assert!(matches!(
            ops_of(below).as_slice(),
            [Op::IntCompare {
                op: Compare::LessSigned,
                ty: Ty::I16,
                ..
            }]
        ));
        let over = function(&program, "over");
        assert_eq!(param_types(over), vec![Ty::I8, Ty::I8]);
        assert!(matches!(
            ops_of(over).first(),
            Some(Op::IntChecked {
                op: CheckedOp::Div,
                signed: false,
                ty: Ty::I8,
                ..
            })
        ));
        let bits = function(&program, "bits");
        let x = bits.params()[0].0;
        assert_eq!(bits.results, vec![Ty::I32]);
        assert_eq!(
            ops_of(bits),
            vec![Op::Convert {
                from: Ty::I8,
                signed: true,
                to: Ty::I32,
                a: x
            }]
        );
    });
}

#[test]
fn the_externs_of_the_integers_give_the_same_interpreted_and_built() {
    with_big_stack(|| {
        let program = with_start(&integers_roots(), &integers_start());
        assert_eq!(ran_both_ways(&program, "integers"), "exit 31\n");
    });
}

#[test]
fn each_extern_of_the_integers_is_one_instruction_of_llvm() {
    with_big_stack(|| {
        let program = integers_roots();
        let module = llvm(&program, Target::X8664Linux);
        let line = |name: &str| llvm_lines(&module, name).join("\n");
        assert_eq!(
            line("hand_dsum"),
            "b0:\n%v2 = add nsw i16 %v0, %v1\nret i16 %v2"
        );
        assert_eq!(
            line("hand_dbelow"),
            "b0:\n%v2 = icmp sge i16 %v0, %v1\nret i1 %v2"
        );
        assert_eq!(
            line("hand_dbits"),
            "b0:\n%v1 = sext i8 %v0 to i32\nret i32 %v1"
        );
        let over = llvm_lines(&module, "hand_dover");
        // The tag is a word beside the slot: the bit that refuses the
        // divisor, widened.
        assert_eq!(
            over[1..6],
            [
                "%t.1 = icmp eq i8 %v1, 0",
                "%t.0 = or i1 %t.1, false",
                "%t.2 = select i1 %t.0, i8 1, i8 %v1",
                "%v2.1 = udiv i8 %v0, %t.2",
                "%v2.0 = zext i1 %t.0 to i64",
            ]
        );
        // Without the facts of the proofs the sum carries none.
        let plain = match emit(&program, Target::X8664Linux, EmitOptions { facts: false }) {
            Ok(module) => module,
            Err(error) => panic!("the program has no LLVM IR: {error:?}"),
        };
        assert!(plain.contains("%v2 = add i16 %v0, %v1"), "{plain}");
    });
}
