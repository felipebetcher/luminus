//! The instructions of the library that the backend has in its table
//! (`lang.md` 5), on core terms made by hand with `lus_core::testing`: the
//! atomic instructions of `atomic.lus` (`lang.md` 4.10).
//!
//! The programs are written in the core with no library under them. `u64`,
//! `Ref`, a token, a fact and `Dec` are declared here, and each extern of the
//! library is declared under its qualified name with the binders its file
//! gives it, in order, since the table reads an argument by its place. The
//! type of a binder that is not in the program is the simplest there is: a
//! token is a `Token`, and what is erased is a `Fact`.
//!
//! Each root is lowered at its one instance. A `start` written in the text
//! form of the runtime IR calls the roots and ends with a status, and that
//! program is run both ways: by the interpreter of the runtime IR, and built
//! by `clang` at `-O0` and at `-O2`, with the facts of the proofs and without
//! them. The two have to agree.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, OptLevel, run as run_built};
use lus_backend::layout::Target;
use lus_backend::llvm::{EmitOptions, emit};
use lus_backend::lower::{Entries, lower_entries};
use lus_backend::rir::interp::{Steps, Strict, run_with};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{Function, Op, Order, Program, Ty};
use lus_core::check::CheckInfo;
use lus_core::ids::{Class, CtorId, GlobalId, Name, TermId, TypeConId};
use lus_core::term::{Binder, SortClass, Written};
use lus_core::testing::{Builder, Scope};
use lus_testkit::with_big_stack;

// ---- the fixture ------------------------------------------------------------------

/// What a binder of a declaration is.
#[derive(Clone, Copy)]
enum Is {
    /// `u64`.
    Word,
    /// `Ref(u64)`.
    Cell,
    /// `const Order`, a key.
    Order,
    /// `0 Fact`: erased.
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
    /// `u64`.
    word: TermId,
    /// `Ref`, the former.
    reference: GlobalId,
    /// `Token`.
    token: TermId,
    /// `Fact`, and `fact`, the one value of it a test names.
    fact_ty: TermId,
    fact: GlobalId,
    /// `Dec = type { Yes, No }`.
    dec: TypeConId,
    yes: CtorId,
    no: CtorId,
    /// `Order` of `atomic.lus`, and its constructors by name.
    order: TypeConId,
    orders: BTreeMap<&'static str, CtorId>,
}

impl Hand {
    fn new() -> Hand {
        let mut b = Builder::new();
        let mut names = BTreeMap::new();
        let many = b.sort_of(SortClass::Many);
        let word_id = b.declare("u64", many);
        names.insert(word_id, "machine.u64".to_string());
        let word = b.global(word_id);
        // extern Ref: function (T: Type) -> * Type;
        let sort = b.sort();
        let param = b.written(Written::None, "T", sort);
        let many = b.sort_of(SortClass::Many);
        let ty = b.pi(&[param], many);
        let reference = b.declare("Ref", ty);
        names.insert(reference, "memory.Ref".to_string());
        let tracked = b.sort_of(SortClass::Tracked);
        let token_id = b.declare("Token", tracked);
        let token = b.global(token_id);
        let zero = b.sort_of(SortClass::Zero);
        let fact_id = b.declare("Fact", zero);
        let fact_ty = b.global(fact_id);
        let fact = b.declare("fact", fact_ty);
        let dec = b.declare_type_of("Dec", &[], &[], Some(Class::Many));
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
        let builtins = b.signature.builtins_mut();
        builtins.u64_type = Some(word_id);
        builtins.ref_type = Some(reference);
        Hand {
            b,
            names,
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
        }
    }

    /// `Ref(ty)`.
    fn ref_of(&mut self, ty: TermId) -> TermId {
        let head = self.b.global(self.reference);
        self.b.app(head, &[ty])
    }

    /// `Dec`.
    fn dec_ty(&mut self) -> TermId {
        self.b.type_con(self.dec)
    }

    /// The order of this name, a value.
    fn order_of(&mut self, name: &str) -> TermId {
        let ctor = *self.orders.get(name).expect("an order");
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
        let ty = self.b.pi(&binders, result);
        let name = qualified.rsplit('.').next().unwrap_or(qualified);
        let id = self.b.declare(name, ty);
        self.names.insert(id, qualified.to_string());
        self.b
            .signature
            .set_action(id)
            .expect("the global is declared");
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
        let mut levels = self.b.level_graph();
        let mut cx = self.b.take_cx();
        let info = CheckInfo::default();
        let b = &self.b;
        let names = |name: Name| b.text(name);
        let qualified = self.names.clone();
        let global_name = move |id: GlobalId| qualified.get(&id).cloned().unwrap_or_default();
        let entries = Entries {
            roots,
            ..Entries::default()
        };
        match lower_entries(
            &mut cx,
            &mut levels,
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
                extra_c: &[],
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
    /// `(found: u64, ok: Dec, ..)`.
    exchanged: TermId,
    fetch_add: GlobalId,
    fetch_sub: GlobalId,
    /// `(old: u64, ..)`.
    fetched: TermId,
    fence: GlobalId,
    /// What `fence` gives: tokens.
    fenced: TermId,
}

impl Atomic {
    fn new(hand: &mut Hand) -> Atomic {
        use Is::{Cell, Erased, Order, Token, Word};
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
            ("fits", Erased),
            ("cell", Token),
            ("seen", Token),
            ("saw", Erased),
            ("did", Erased),
            ("mask", Token),
        ];
        let fetch_add = hand.declare("atomic.fetch_add", &fetch, fetched);
        let fetch_sub = hand.declare("atomic.fetch_sub", &fetch, fetched);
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
            fetch_add,
            fetch_sub,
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

    /// `get = function (at: Ref(u64), held: Token) -> u64 {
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

    /// `put = function (at: Ref(u64), value: u64, held: Token) -> Token {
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

    /// `swap = function (at: Ref(u64), expected: u64, desired: u64, held:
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

    /// `claimed = function (at: Ref(u64), expected: u64, desired: u64, held:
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

    /// `step = function (at: Ref(u64), by: u64, held: Token) -> u64 {
    ///     atomic.fetch_add(at, by, order).old
    /// }`, or with `fetch_sub`.
    fn step(&mut self, atomic: &Atomic, name: &str, sub: bool, order: &str) -> GlobalId {
        let mut body = Body::default();
        self.param(&mut body, "at", Is::Cell);
        self.param(&mut body, "by", Is::Word);
        self.param(&mut body, "held", Is::Token);
        let (at, by) = (self.v(&body, "at"), self.v(&body, "by"));
        let args = self.atomic_args(&body, &[at, by], &[order], &[14, 15, 18], 19);
        let callee = if sub {
            atomic.fetch_sub
        } else {
            atomic.fetch_add
        };
        let call = self.call(callee, &args);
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

/// The `Dec` of a lowered program.
fn dec_of(program: &Program) -> lus_backend::rir::VariantId {
    let index = program
        .variants
        .iter()
        .position(|variant| variant.name == "Dec")
        .expect("the program has a Dec");
    lus_backend::rir::VariantId::new(index as u32)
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
            vec![Op::AtomicAdd {
                at,
                by,
                order: Order::Relaxed
            }]
        );
        let sub = function(&program, "sub");
        let (at, by) = (sub.params()[0].0, sub.params()[1].0);
        assert_eq!(
            ops_of(sub),
            vec![Op::AtomicSub {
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
        // ordered = function (order: const Order, at: Ref(u64), held: Token) -> u64 {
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
        // both = function (at: Ref(u64), held: Token) -> (a: u64, b: u64) {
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
    v12 = add v2, v4
    v13 = add v12, v6
    v14 = add v13, v8
    v15 = add v14, v10
    v16 = add v15, v11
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
            lus_backend::rir::End::Switch {
                on: inst.results[1],
                arms: vec![
                    (0, lus_backend::rir::BlockId::new(1)),
                    (1, lus_backend::rir::BlockId::new(2))
                ],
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
