//! A literal of an integer type, an operation of `fixed_integers.lus` at the keys
//! of a call, and the `Mask` of the first thread around the body of
//! `main` (`lang.md` 2.11, 2.12, 4.2, 4.8 and 5), on core terms made by hand
//! with `lus_core::testing`.
//!
//! The fixture declares the integers as `fixed_integers.lus` does: `Sign` and
//! `Width`, `FixedInteger(sign, width)`, and each operation with its two keys
//! first, its two operands of the type `FixedInteger(sign, width)`, and what it
//! owes after them, of a type of class `ghost`. Each definition is counted by
//! the checker, which has to accept it, then lowered. A function is run by
//! the interpreter of the runtime IR; a program is run by the interpreter
//! and built by `clang` at `-O0` and at `-O2`, with the facts of the proofs
//! and without them, and the two have to agree.

use lus_kernel::Checked;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Duration;

use lus_backend::driver::{BuildJob, Clang, OptLevel, run as run_built};
use lus_backend::layout::Target;
use lus_backend::llvm::{EmitOptions, emit};
use lus_backend::lower::{Entries, LowerError, lower_entries};
use lus_backend::rir::interp::{Steps, Strict, Value as RunValue, run_function, run_with};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{
    Compare, DataId, Datum, End, FuncId, Function, IntOp, Op, Program, Ty, Wrap,
};
use lus_core::check::CheckError;
use lus_core::check::action::fill_actions;
use lus_core::check::erased::check_group;
use lus_core::check::nosize::SizeReason;
use lus_core::eval::Cx;
use lus_core::level::LevelGraph;
use lus_core::region::Region;
use lus_core::testing::{Arm, Builder as Core};
use lus_core::value::Value;
use lus_term::check::CheckInfo;
use lus_term::error::CoreError;
use lus_term::ids::{Class, CtorId, GlobalId, Lvl, Name, TermId, TypeConId};
use lus_term::integer::{IntegerType, Sign, Width};
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, SortClass, Term, Unfold, Written};
use lus_testkit::with_big_stack;

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

const U8: IntegerType = IntegerType {
    sign: Sign::Unsigned,
    width: Width::W8,
};
const I32: IntegerType = IntegerType {
    sign: Sign::Signed,
    width: Width::W32,
};
const I64: IntegerType = IntegerType {
    sign: Sign::Signed,
    width: Width::W64,
};

// ---- the fixture ------------------------------------------------------------------

/// The library: the integers of `fixed_integers.lus`, `exit` of `effects.lus`, and
/// the `Mask` of `invariant.lus` with the token of the first thread.
struct Lib {
    b: Core,
    unsigned: CtorId,
    signed: CtorId,
    widths: [CtorId; 4],
    /// `Integer` of `fixed_integers.lus`.
    integer: GlobalId,
    /// `Decision = type { Yes, No }`, what a comparison gives. The proofs its
    /// constructors hold in `prelude.lus` are erased, and left out here.
    dec: TypeConId,
    yes: CtorId,
    no: CtorId,
    /// `.Owed` of `Owed = ghost type { Owed }`, which stands for what an
    /// operation owes: a value of a type of class `ghost`.
    owed: CtorId,
    /// `Host(.Nil)`, the `Host` `main` takes.
    host_ty: TermId,
    /// `(done: List(Event), host: Host(done))`, what `exit` and `main`
    /// give back.
    back_ty: TermId,
    /// `exit` of `effects.lus`.
    exit: GlobalId,
    /// `fixed_integer_sum`, `fixed_integer_quotient` and `lt` of `fixed_integers.lus`.
    add: GlobalId,
    div: GlobalId,
    lt: GlobalId,
    /// `Mask(invariant.first, .Top)`, the type of the token of the first
    /// thread, and the declared value that is that token.
    root_ty: TermId,
    first_root: GlobalId,
    /// The qualified name of each global the lowering reads by its name of
    /// the table of the library.
    named: BTreeMap<GlobalId, String>,
}

/// `FixedInteger(sign, width)` under `under` binders after the two keys.
fn operand(b: &mut Core, integer: GlobalId, under: u32) -> TermId {
    let (sign, width, head) = (b.var(under + 1), b.var(under), b.global(integer));
    b.app(head, &[sign, width])
}

impl Lib {
    fn new() -> Lib {
        let mut b = Core::new();
        let mut named = BTreeMap::new();
        // Sign = ghost type { Unsigned, Signed } and Width = ghost type { Bits8, Bits16,
        // Bits32, Bits64 }: the keys of an integer type (`lang.md` 2.11).
        let sign = b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let unsigned = b.declare_ctor(sign, "Unsigned", &[], &[]);
        let signed = b.declare_ctor(sign, "Signed", &[], &[]);
        let width = b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let widths = ["Bits8", "Bits16", "Bits32", "Bits64"]
            .map(|name| b.declare_ctor(width, name, &[], &[]));
        let (sign_ty, width_ty) = (b.type_con(sign), b.type_con(width));
        // extern Integer: function (sign: Sign, width: Width) -> free Type;
        let params = [
            b.written(Written::None, "sign", sign_ty),
            b.written(Written::None, "width", width_ty),
        ];
        let many = b.sort_of(SortClass::Many);
        let ty = b.pi(&params, many);
        let integer = b.declare("FixedInteger", ty);
        named.insert(integer, "fixed_integers.FixedInteger".to_string());

        let dec = b.declare_type_of("Decision", &[], &[], Some(Class::Many));
        let yes = b.declare_ctor(dec, "Yes", &[], &[]);
        let no = b.declare_ctor(dec, "No", &[], &[]);
        let dec_ty = b.type_con(dec);
        let owed_ty = b.declare_type_of("Owed", &[], &[], Some(Class::Zero));
        let owed = b.declare_ctor(owed_ty, "Owed", &[], &[]);
        let owed_ty = b.type_con(owed_ty);

        // An operation on two integers: `function (sign: const Sign, width:
        // const Width, a: FixedInteger(sign, width), b: FixedInteger(sign, width),
        // ..owes) -> result`.
        let mut operation = |b: &mut Core, name: &str, owes: &[&str], result: Option<TermId>| {
            let mut binders = vec![
                b.written(Written::None, "sign", sign_ty),
                b.written(Written::None, "width", width_ty),
            ];
            for key in &mut binders {
                key.key = true;
            }
            for (place, name) in ["a", "b"].into_iter().enumerate() {
                let ty = operand(b, integer, place as u32);
                binders.push(b.written(Written::None, name, ty));
            }
            for name in owes {
                binders.push(b.written(Written::None, name, owed_ty));
            }
            let result = match result {
                Some(result) => result,
                None => operand(b, integer, 2 + owes.len() as u32),
            };
            let ty = b.pi(&binders, result);
            let id = b.declare(name, ty);
            named.insert(id, format!("fixed_integers.{name}"));
            id
        };
        let add = operation(&mut b, "fixed_integer_sum", &["fits", "under"], None);
        let div = operation(
            &mut b,
            "fixed_integer_quotient",
            &["not_zero", "divides"],
            None,
        );
        let lt = operation(&mut b, "decide_fixed_integer_less", &[], Some(dec_ty));

        // extern Host: function (done: List(Event)) -> tracked Type; and exit:
        // function (host: Host(.Nil), status: u64) -> (done: List(Event),
        // host: Host(done)), the result `main` gives back.
        let (host, events, _, host_ty) = b.declare_host();
        named.insert(host, "effects.Host".to_string());
        let (unsigned_key, w64) = (b.ctor(unsigned), b.ctor(widths[3]));
        let head = b.global(integer);
        let word = b.app(head, &[unsigned_key, w64]);
        let params = [
            b.written(Written::None, "host", host_ty),
            b.written(Written::None, "status", word),
        ];
        let done = b.written(Written::None, "done", events);
        let (head, under) = (b.global(host), b.var(0));
        let at_done = b.app(head, &[under]);
        let back = b.written(Written::None, "host", at_done);
        let back_ty = b.tuple_ty(&[done, back]);
        let ty = b.pi(&params, back_ty);
        let exit = b.declare("exit", ty);
        named.insert(exit, "effects.exit".to_string());

        // extern first: ThreadId; Bound = ghost type { Top }; extern Mask:
        // function (thread: ThreadId, bound: Bound) -> tracked Type; and the
        // token of the first thread, a declared value of the type
        // `Mask(first, .Top)` (`lang.md` 4.8).
        let thread = b.declare_type_of("ThreadId", &[], &[], Some(Class::Zero));
        let thread_ty = b.type_con(thread);
        let first = b.declare("first", thread_ty);
        named.insert(first, "invariant.first".to_string());
        let bound = b.declare_type_of("Bound", &[], &[], Some(Class::Zero));
        let top = b.declare_ctor(bound, "Top", &[], &[]);
        let param = b.written(Written::None, "thread", thread_ty);
        let bound_ty = b.type_con(bound);
        let bound_param = b.written(Written::None, "bound", bound_ty);
        let tracked = b.sort_of(SortClass::Tracked);
        let ty = b.pi(&[param, bound_param], tracked);
        let mask = b.declare("Mask", ty);
        named.insert(mask, "invariant.Mask".to_string());
        let (head, thread, at_top) = (b.global(mask), b.global(first), b.ctor(top));
        let root_ty = b.app(head, &[thread, at_top]);
        let first_root = b.declare("Mask(invariant.first, .Top)", root_ty);

        let builtins = b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersSign, Found::Type(sign));
        builtins.set(Known::FixedIntegersSignUnsigned, Found::Ctor(unsigned));
        builtins.set(Known::FixedIntegersSignSigned, Found::Ctor(signed));
        builtins.set(Known::FixedIntegersWidth, Found::Type(width));
        builtins.set_all(Known::WIDTHS, widths.map(Found::Ctor));
        builtins.set(Known::FixedIntegersFixedInteger, Found::Global(integer));
        builtins.set(Known::EffectsHost, Found::Global(host));
        builtins.set(Known::InvariantFirst, Found::Global(first));
        builtins.set(Known::InvariantMask, Found::Global(mask));
        builtins.set(Known::InvariantBound, Found::Type(bound));
        builtins.set(Known::InvariantBoundTop, Found::Ctor(top));
        builtins.set_first_root(Some(first_root));

        Lib {
            b,
            unsigned,
            signed,
            widths,
            integer,
            dec,
            yes,
            no,
            owed,
            host_ty,
            back_ty,
            exit,
            add,
            div,
            lt,
            root_ty,
            first_root,
            named,
        }
    }

    /// The two keys of an integer type: its sign and its width.
    fn keys(&mut self, ty: IntegerType) -> [TermId; 2] {
        let sign = match ty.sign {
            Sign::Unsigned => self.unsigned,
            Sign::Signed => self.signed,
        };
        let width = match ty.width {
            Width::W8 => self.widths[0],
            Width::W16 => self.widths[1],
            Width::W32 => self.widths[2],
            Width::W64 => self.widths[3],
        };
        [self.b.ctor(sign), self.b.ctor(width)]
    }

    /// The type itself: `FixedInteger(sign, width)` at its keys.
    fn ty(&mut self, ty: IntegerType) -> TermId {
        let keys = self.keys(ty);
        let head = self.b.global(self.integer);
        self.b.app(head, &keys)
    }

    /// A literal of the type, by its bits.
    fn lit(&mut self, ty: IntegerType, bits: u64) -> TermId {
        self.b.add(Term::Integer(ty, bits))
    }

    /// A call of an operation at the keys of `ty`, with `owes` proofs after
    /// its two operands.
    fn call(&mut self, op: GlobalId, ty: IntegerType, a: TermId, b: TermId, owes: usize) -> TermId {
        let [sign, width] = self.keys(ty);
        let mut args = vec![sign, width, a, b];
        for _ in 0..owes {
            args.push(self.b.ctor(self.owed));
        }
        let head = self.b.global(op);
        self.b.app(head, &args)
    }

    /// `a + b`, with the two proofs `fixed_integer_sum` is owed.
    fn sum(&mut self, ty: IntegerType, a: TermId, b: TermId) -> TermId {
        self.call(self.add, ty, a, b, 2)
    }

    /// `a / b`, with the two proofs `fixed_integer_quotient` is owed.
    fn quotient(&mut self, ty: IntegerType, a: TermId, b: TermId) -> TermId {
        self.call(self.div, ty, a, b, 2)
    }

    /// `a < b`.
    fn less(&mut self, ty: IntegerType, a: TermId, b: TermId) -> TermId {
        self.call(self.lt, ty, a, b, 0)
    }

    /// `test = ..; match test { .Yes { yes } .No { no } }` of the closed type
    /// `result`: a `match` reads a name, so the two branches stand under
    /// one more binder than the test does.
    fn decide(&mut self, test: TermId, result: TermId, yes: TermId, no: TermId) -> TermId {
        let arms = [
            Arm {
                ctor: Some(self.yes),
                names: &[],
                body: yes,
            },
            Arm {
                ctor: Some(self.no),
                names: &[],
                body: no,
            },
        ];
        let (dec, bound) = (self.dec, self.b.var(0));
        let found = self
            .b
            .match_full(bound, Some(dec), "test", result, &arms, None);
        let dec_ty = self.b.type_con(dec);
        self.b.let_in("test", dec_ty, test, found)
    }

    /// `name = function (params) -> result { value }`.
    fn define(&mut self, name: &str, params: &[Binder], result: TermId, value: TermId) -> GlobalId {
        let ty = self.b.pi(params, result);
        let lam = self.b.lam(params, value);
        let id = self
            .b
            .declare_global(name, ty, Some(lam), Unfold::Transparent, GlobalKind::Def);
        self.named.insert(id, format!("hand.{name}"));
        id
    }

    /// `name = value;` at the top level: a constant (`lang.md` 2.15).
    fn constant(&mut self, name: &str, ty: TermId, value: TermId) -> GlobalId {
        let id = self.b.define(name, ty, value);
        self.named.insert(id, format!("hand.{name}"));
        id
    }

    /// `function (a: ty, b: ty) -> result { value }`, the value under `a`
    /// and `b`.
    fn binary(&mut self, name: &str, ty: IntegerType, result: TermId, value: TermId) -> GlobalId {
        let (left, right) = (self.ty(ty), self.ty(ty));
        let params = [
            self.b.written(Written::None, "a", left),
            self.b.written(Written::None, "b", right),
        ];
        self.define(name, &params, result, value)
    }

    /// `main = function (host: Host(.Nil)) -> (host: Host(_)) { body }`, the body under
    /// `host`, which stands for `exit(host, status)` of the status it gives.
    /// With `rooted`, the token of the first thread is bound around the
    /// body, as it is where the library declares `Mask` (`lang.md` 4.8).
    fn main(&mut self, rooted: bool, body: impl FnOnce(&mut Lib, TermId) -> TermId) -> GlobalId {
        let host_ty = self.host_ty;
        let result = self.back_ty;
        let mut value = body(self, result);
        if rooted {
            let token = self.b.global(self.first_root);
            let root_ty = self.root_ty;
            value = self.b.let_in("root", root_ty, token, value);
        }
        let param = self.b.written(Written::None, "host", host_ty);
        self.define("main", &[param], result, value)
    }

    /// `exit(host, status)`, where `host` is the variable `host` under
    /// `under` binders.
    fn exit_with(&mut self, under: u32, status: u64) -> TermId {
        let (host, status) = (self.b.var(under), self.lit(IntegerType::U64, status));
        let head = self.b.global(self.exit);
        self.b.app(head, &[host, status])
    }

    /// Counts every global as the checker does, which has to accept each,
    /// then lowers what the entries name, for the target of this machine.
    fn lowered(mut self, entries: Entries<'_>) -> Result<(Program, Vec<DataId>), Vec<LowerError>> {
        let region = Region::new();
        for (id, name) in &self.named {
            self.b.note_known(*id, name);
        }
        let mut levels = self.b.level_graph();
        let mut cx = self.b.take_cx(&region);
        let mut info = CheckInfo::default();
        let mut errors: Vec<(GlobalId, Vec<CheckError>)> = Vec::new();
        let no_size =
            |_: &mut Cx, _: &mut LevelGraph, _: Lvl, _: &Value, _: &[Value]| Ok(None::<SizeReason>);
        for id in (0..cx.signature().global_count()).map(GlobalId::new) {
            ok(fill_actions(&mut cx, &mut info, &[id]));
            errors.extend(ok(check_group(
                &mut cx,
                &mut levels,
                &mut info,
                &[id],
                &no_size,
            )));
        }
        for (id, found) in &errors {
            assert!(found.is_empty(), "{:?}: {found:#?}", self.named.get(id));
        }
        let b = &self.b;
        let names = |name: Name| b.text(name);
        let named = self.named.clone();
        let global_name = move |id: GlobalId| named.get(&id).cloned().unwrap_or_default();
        let checked = Checked::assumed(cx.signature());
        lower_entries(
            cx.store(),
            cx.signature(),
            &checked,
            &info,
            &names,
            &global_name,
            entries,
            target(),
        )
    }

    /// The program of these roots.
    fn lower(self, roots: &[GlobalId]) -> Program {
        let entries = Entries {
            roots,
            ..Entries::default()
        };
        match self.lowered(entries) {
            Ok((program, _)) => program,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        }
    }

    /// The program `main` stands at the root of.
    fn lower_main(self, main: GlobalId) -> Program {
        let entries = Entries {
            main: Some(main),
            ..Entries::default()
        };
        match self.lowered(entries) {
            Ok((program, _)) => program,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        }
    }
}

// ---- what a program is, and what it does ----------------------------------------

/// The target a program is lowered for: this machine's, so that `clang`
/// builds what the interpreter ran.
fn target() -> Target {
    Target::host().unwrap_or(Target::Arm64Apple)
}

fn function_id(program: &Program, name: &str) -> FuncId {
    let name = format!("hand_d{name}");
    let index = program
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap_or_else(|| panic!("no function {name}"));
    FuncId::new(index as u32)
}

/// The function of a definition a test wrote.
fn function<'p>(program: &'p Program, name: &str) -> &'p Function {
    &program.functions[function_id(program, name).index() as usize]
}

/// Every instruction of one function, without its values.
fn ops_of(function: &Function) -> Vec<Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.insts.iter())
        .map(|inst| inst.op.clone())
        .collect()
}

/// What a function gives for these arguments, run by the interpreter, which
/// checks every fact a proof gave.
fn ran(program: &Program, name: &str, args: &[RunValue]) -> Vec<RunValue> {
    let (results, _) = run_function(
        program,
        target(),
        function_id(program, name),
        args,
        Steps::DEFAULT,
        Strict::Yes,
    )
    .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
    results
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

/// What a run printed and the status it ended with, as one text.
fn transcript(output: &[u8], status: Option<i32>) -> String {
    let mut text = String::from_utf8_lossy(output).into_owned();
    match status {
        Some(status) => text.push_str(&format!("exit {status}\n")),
        None => text.push_str("killed by a signal\n"),
    }
    text
}

/// What a program prints and ends with, by the interpreter and by the
/// program `clang` builds at `-O0` and at `-O2`, with the facts of the
/// proofs and without them, which all have to agree. A machine with no
/// `clang` fails here with the driver's message.
fn ran_both_ways(program: &Program, name: &str) -> String {
    checked_text(program);
    let outcome = run_with(program, target(), Steps::DEFAULT, Strict::Yes)
        .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
    let text = transcript(&outcome.output, Some(outcome.exit));
    let clang = match Clang::find() {
        Ok(found) => found,
        Err(error) => panic!("{error}"),
    };
    for facts in [true, false] {
        let ir = match emit(program, target(), EmitOptions { facts }) {
            Ok(ir) => ir,
            Err(error) => panic!("`{name}` has no LLVM IR: {error:?}"),
        };
        for opt in [OptLevel::O0, OptLevel::O2] {
            let marks = if facts { "facts" } else { "no_facts" };
            let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
                .join("widths")
                .join(name)
                .join(marks)
                .join(opt.name());
            // A stale file of an earlier run would be read as this run's.
            let _ = std::fs::remove_dir_all(&dir);
            if let Err(error) = std::fs::create_dir_all(&dir) {
                panic!("cannot make {}: {error}", dir.display());
            }
            let out = dir.join(name);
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
            let built = transcript(&result.stdout, result.status);
            assert_eq!(built, text, "`{name}` at {} with {marks}", opt.name());
        }
    }
    text
}

// ---- a literal of an integer type ---------------------------------------------------

#[test]
fn a_literal_of_an_integer_type_is_the_constant_of_its_width() {
    with_big_stack(|| {
        let mut l = Lib::new();
        // byte = function (a: u8, b: u8) -> u8 { 200 }, and the same at
        // `i32` with `-5` and at `i64` with `-1`.
        let cases = [
            ("byte", U8, 200u64),
            ("word", I32, 0xFFFF_FFFB),
            ("long", I64, u64::MAX),
        ];
        let mut roots = Vec::new();
        for (name, ty, bits) in cases {
            let (result, value) = (l.ty(ty), l.lit(ty, bits));
            roots.push(l.binary(name, ty, result, value));
        }
        let program = l.lower(&roots);
        checked_text(&program);

        assert_eq!(
            ops_of(function(&program, "byte")),
            vec![Op::Const {
                ty: Ty::I8,
                bits: 200
            }]
        );
        assert_eq!(
            ops_of(function(&program, "word")),
            vec![Op::Const {
                ty: Ty::I32,
                bits: 0xFFFF_FFFB
            }]
        );
        assert_eq!(
            ops_of(function(&program, "long")),
            vec![Op::ConstI64(u64::MAX)]
        );
        let bytes = [RunValue::I8(1), RunValue::I8(2)];
        assert_eq!(ran(&program, "byte", &bytes), vec![RunValue::I8(200)]);
        let words = [RunValue::I32(1), RunValue::I32(2)];
        assert_eq!(
            ran(&program, "word", &words),
            vec![RunValue::I32(0xFFFF_FFFB)]
        );
        let longs = [RunValue::I64(1), RunValue::I64(2)];
        assert_eq!(ran(&program, "long", &longs), vec![RunValue::I64(u64::MAX)]);
    });
}

#[test]
fn a_constant_that_is_a_literal_has_the_bytes_of_its_width_in_static_data() {
    with_big_stack(|| {
        let mut l = Lib::new();
        let cases = [
            ("byte", U8, 200u64),
            ("word", I32, 0xFFFF_FFFB),
            ("long", I64, 7),
        ];
        let mut constants = Vec::new();
        for (name, ty, bits) in cases {
            let (of, value) = (l.ty(ty), l.lit(ty, bits));
            constants.push(l.constant(name, of, value));
        }
        let entries = Entries {
            constants: &constants,
            ..Entries::default()
        };
        let (program, data) = match l.lowered(entries) {
            Ok(lowered) => lowered,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        };
        checked_text(&program);
        let leaves: Vec<Vec<Datum>> = data
            .iter()
            .map(|id| program.data(*id).expect("the constant").leaves.clone())
            .collect();
        assert_eq!(
            leaves,
            vec![
                vec![Datum::Int {
                    ty: Ty::I8,
                    bits: 200
                }],
                vec![Datum::Int {
                    ty: Ty::I32,
                    bits: 0xFFFF_FFFB
                }],
                vec![Datum::I64(7)],
            ]
        );
        let module = match emit(&program, target(), EmitOptions { facts: true }) {
            Ok(module) => module,
            Err(error) => panic!("the program has no LLVM IR: {error:?}"),
        };
        let line = |id: DataId| {
            let head = format!("@d.{} = ", id.index());
            module
                .lines()
                .find(|line| line.starts_with(&head))
                .unwrap_or_else(|| panic!("no constant {head} in:\n{module}"))
                .to_string()
        };
        assert!(line(data[0]).contains("i8 200"), "{}", line(data[0]));
        assert!(
            line(data[1]).contains("i32 4294967291"),
            "{}",
            line(data[1])
        );
        assert!(line(data[2]).contains("i64 7"), "{}", line(data[2]));
    });
}

// ---- an operation at the keys of its call ------------------------------------------

/// The one instruction of a function that is no constant.
fn instruction(program: &Program, name: &str) -> Op {
    let found: Vec<Op> = ops_of(function(program, name))
        .into_iter()
        .filter(|op| !matches!(op, Op::Const { .. } | Op::ConstI64(_)))
        .collect();
    match found.as_slice() {
        [op] => op.clone(),
        _ => panic!("`{name}` is not one instruction: {found:?}"),
    }
}

#[test]
fn an_operation_is_the_instruction_of_the_sign_and_the_width_of_its_keys() {
    with_big_stack(|| {
        let mut l = Lib::new();
        let mut roots = Vec::new();
        for (tag, ty) in [("8", U8), ("32", I32)] {
            // sum = function (a, b) -> T { a + b }, quotient the same with
            // `/`, and below = function (a, b) -> T { match a < b { .Yes { 1 }
            // .No { 0 } } }.
            let (a, b, result) = (l.b.var(1), l.b.var(0), l.ty(ty));
            let value = l.sum(ty, a, b);
            roots.push(l.binary(&format!("sum{tag}"), ty, result, value));
            let (a, b, result) = (l.b.var(1), l.b.var(0), l.ty(ty));
            let value = l.quotient(ty, a, b);
            roots.push(l.binary(&format!("quotient{tag}"), ty, result, value));
            let (a, b, result) = (l.b.var(1), l.b.var(0), l.ty(ty));
            let test = l.less(ty, a, b);
            let (yes, no) = (l.lit(ty, 1), l.lit(ty, 0));
            let value = l.decide(test, result, yes, no);
            roots.push(l.binary(&format!("below{tag}"), ty, result, value));
        }
        let program = l.lower(&roots);
        checked_text(&program);

        // What an operation owes is erased: a function takes its two
        // operands, and the instruction reads them and nothing else.
        for (tag, ty) in [("8", Ty::I8), ("32", Ty::I32)] {
            for name in ["sum", "quotient", "below"] {
                let found = function(&program, &format!("{name}{tag}"));
                let params: Vec<Ty> = found.blocks[0].params.iter().map(|param| param.1).collect();
                assert_eq!(params, vec![ty, ty], "{name}{tag}");
            }
        }
        let int = |name: &str| match instruction(&program, name) {
            Op::Int { op, ty, .. } => (op, ty),
            other => panic!("`{name}` is {other:?}"),
        };
        assert_eq!(int("sum8"), (IntOp::Add(Wrap::NotUnsigned), Ty::I8));
        assert_eq!(int("sum32"), (IntOp::Add(Wrap::NotSigned), Ty::I32));
        assert_eq!(int("quotient8"), (IntOp::DivUnsigned, Ty::I8));
        assert_eq!(int("quotient32"), (IntOp::DivSigned, Ty::I32));
        let compare = |name: &str| {
            let found: Vec<(Compare, Ty)> = ops_of(function(&program, name))
                .into_iter()
                .filter_map(|op| match op {
                    Op::IntCompare { op, ty, .. } => Some((op, ty)),
                    _ => None,
                })
                .collect();
            found
        };
        assert_eq!(compare("below8"), vec![(Compare::LessUnsigned, Ty::I8)]);
        assert_eq!(compare("below32"), vec![(Compare::LessSigned, Ty::I32)]);

        let bytes = |a: u8, b: u8| [RunValue::I8(a), RunValue::I8(b)];
        let words = |a: i32, b: i32| [RunValue::I32(a as u32), RunValue::I32(b as u32)];
        let word = |number: i32| vec![RunValue::I32(number as u32)];
        assert_eq!(
            ran(&program, "sum8", &bytes(200, 55)),
            vec![RunValue::I8(255)]
        );
        assert_eq!(
            ran(&program, "quotient8", &bytes(200, 3)),
            vec![RunValue::I8(66)]
        );
        // `200 < 3` is no at `u8`, where no bit is a sign.
        assert_eq!(
            ran(&program, "below8", &bytes(200, 3)),
            vec![RunValue::I8(0)]
        );
        assert_eq!(
            ran(&program, "below8", &bytes(3, 200)),
            vec![RunValue::I8(1)]
        );
        assert_eq!(ran(&program, "sum32", &words(-5, 3)), word(-2));
        assert_eq!(ran(&program, "quotient32", &words(-7, 2)), word(-3));
        assert_eq!(ran(&program, "below32", &words(-2, 1)), word(1));
        assert_eq!(ran(&program, "below32", &words(1, -2)), word(0));
    });
}

// ---- `main` and the token of the first thread ------------------------------------

/// The body of a `main` that ends with the status 7 when `-5 + 3 < 0` at
/// `i32` and `200 / 3 < 67` at `u8`, with 2 when the first is no and with 1
/// when the second is: literals and operations of two widths, in a program.
/// `host` stands under `under` binders.
fn sevens(l: &mut Lib, result: TermId, under: u32) -> TermId {
    let (a, b, bound) = (l.lit(U8, 200), l.lit(U8, 3), l.lit(U8, 67));
    let small = l.quotient(U8, a, b);
    let test = l.less(U8, small, bound);
    // Each `match` binds its test, so `host` is one binder further in the
    // branches of the first and two in those of the second.
    let (yes, no) = (l.exit_with(under + 2, 7), l.exit_with(under + 2, 1));
    let inner = l.decide(test, result, yes, no);
    let (a, b, zero) = (l.lit(I32, 0xFFFF_FFFB), l.lit(I32, 3), l.lit(I32, 0));
    let sum = l.sum(I32, a, b);
    let test = l.less(I32, sum, zero);
    let no = l.exit_with(under + 1, 2);
    l.decide(test, result, inner, no)
}

#[test]
fn a_program_of_literals_and_operations_of_two_widths_runs_the_same_built_and_interpreted() {
    with_big_stack(|| {
        let mut l = Lib::new();
        let main = l.main(false, |l, result| sevens(l, result, 0));
        let program = l.lower_main(main);
        assert_eq!(ran_both_ways(&program, "sevens"), "exit 7\n");
    });
}

#[test]
fn the_root_mask_of_the_first_thread_around_the_body_of_main_is_nothing() {
    with_big_stack(|| {
        let mut l = Lib::new();
        let bare = l.main(false, |l, result| sevens(l, result, 0));
        let bare = l.lower_main(bare);

        let mut l = Lib::new();
        let main = l.main(true, |l, result| sevens(l, result, 1));
        let program = l.lower_main(main);
        // The token and its binding are not in the program: `main` takes
        // nothing, no symbol and no data stand for the token, and the
        // function is the one of a `main` with no such binding.
        let found = function(&program, "main");
        assert_eq!(program.main, Some(function_id(&program, "main")));
        assert!(found.blocks[0].params.is_empty());
        assert!(program.data.is_empty());
        assert_eq!(program.symbols.len(), bare.symbols.len());
        assert_eq!(found.blocks, function(&bare, "main").blocks);
        assert_eq!(ran_both_ways(&program, "rooted"), "exit 7\n");
    });
}

#[test]
fn a_mention_of_the_token_of_the_first_thread_where_a_value_goes_is_nothing() {
    with_big_stack(|| {
        // given = function (a: u8, b: u8) -> Mask(first, .Top) { the token }: a
        // declared value of class `tracked` is no data symbol (`lang.md` 2.2
        // and 1.1), so the function gives no leaf and reads no symbol.
        let mut l = Lib::new();
        let (root_ty, token) = (l.root_ty, l.b.global(l.first_root));
        let given = l.binary("given", U8, root_ty, token);
        let program = l.lower(&[given]);
        checked_text(&program);
        let found = function(&program, "given");
        assert!(found.results.is_empty());
        assert!(ops_of(found).is_empty());
        assert_eq!(found.blocks[0].end, End::Return(vec![]));
        assert!(program.symbols.is_empty() && program.data.is_empty());
        let bytes = [RunValue::I8(1), RunValue::I8(2)];
        assert_eq!(ran(&program, "given", &bytes), vec![]);
    });
}
