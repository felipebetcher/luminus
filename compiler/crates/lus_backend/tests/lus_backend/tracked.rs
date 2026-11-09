//! The class `tracked` in the lowering (`lang.md` 1.1 and 5): a token is
//! counted by the checker and is nothing in the program. A binder, a field,
//! an argument and a result held `tracked` are erased as one held at `ghost` is,
//! a tracked function has no symbol and no body, a type that needs a tag
//! keeps it in the program and has none held `tracked`, and a binding of a
//! call that is no term is one call. A type that needs no tag has none in
//! the program either: a value of it is held whole, as its bytes.
//!
//! The programs are written in the core with no library under them: `u64`,
//! as `fixed_integers.lus` defines it, a token and `Option` are declared here, so
//! each test reads the lowering alone. Each root is lowered at its one instance and run by the
//! interpreter of the runtime IR.

use lus_kernel::Checked;
use std::collections::BTreeMap;

use lus_backend::layout::{Layouts, Target};
use lus_backend::lower::judge::{Context, Env as KernelEnv};
use lus_backend::lower::leaves::{LeafError, Leaves};
use lus_backend::lower::{Entries, LowerError, NoLayout, lower_entries};
use lus_backend::rir::interp::{Steps, Strict, Value as RunValue, run_function};
use lus_backend::rir::{End, FuncId, Function, Op, Program, Ty};
use lus_core::region::Region;
use lus_core::testing::{Arm, Builder};
use lus_term::check::{CheckInfo, Kind};
use lus_term::ids::{Class, CtorId, GlobalId, Name, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::term::{Binder, SortClass, Written};
use lus_testkit::with_big_stack;

/// A program written from nothing: the builder, the qualified name of each
/// definition, and what the checker would have said of each.
struct Hand {
    b: Builder,
    names: BTreeMap<GlobalId, String>,
    info: CheckInfo,
    /// `Integer` of `fixed_integers.lus`, and the keys of `u64`: `.Unsigned` and
    /// `.Bits64`.
    integer: GlobalId,
    unsigned: CtorId,
    w64: CtorId,
    token: GlobalId,
    option: TypeConId,
    none: CtorId,
    some: CtorId,
}

impl Hand {
    /// `Integer: function (sign: Sign, width: Width) -> free Type`, whose
    /// `FixedInteger(.Unsigned, .Bits64)` is `u64`, `Token: tracked Type` and
    /// `Option = type (T: Type) { None, Some(value: T) }`.
    fn new() -> Hand {
        let mut b = Builder::new();
        let sign = b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let unsigned = b.declare_ctor(sign, "Unsigned", &[], &[]);
        let width = b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let w64 = b.declare_ctor(width, "Bits64", &[], &[]);
        let (sign_ty, width_ty) = (b.type_con(sign), b.type_con(width));
        let params = [
            b.written(Written::None, "sign", sign_ty),
            b.written(Written::None, "width", width_ty),
        ];
        let many = b.sort_of(SortClass::Many);
        let former_ty = b.pi(&params, many);
        let integer = b.declare("FixedInteger", former_ty);
        let tracked = b.sort_of(SortClass::Tracked);
        let token = b.declare("Token", tracked);
        let sort = b.sort();
        let t = b.erased("T", sort);
        let option = b.declare_type("Option", &[t], &[]);
        let none = b.declare_ctor(option, "None", &[], &[]);
        let t_var = b.var(0);
        let value = b.written(Written::None, "value", t_var);
        let some = b.declare_ctor(option, "Some", &[value], &[]);
        // The checker gives a declared type a size when it knows it by name
        // (`lang.md` 3.3), and the backend's table knows `Integer` by its
        // qualified name (`lang.md` 5).
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersFixedInteger, Found::Global(integer));
        builtins.set(Known::FixedIntegersSign, Found::Type(sign));
        builtins.set(Known::FixedIntegersSignUnsigned, Found::Ctor(unsigned));
        builtins.set(Known::FixedIntegersWidth, Found::Type(width));
        builtins.set(Known::FixedIntegersWidthBits64, Found::Ctor(w64));
        let names = BTreeMap::from([(integer, "fixed_integers.FixedInteger".to_string())]);
        Hand {
            b,
            names,
            info: CheckInfo::default(),
            integer,
            unsigned,
            w64,
            token,
            option,
            none,
            some,
        }
    }

    /// `u64`, which is `FixedInteger(.Unsigned, .Bits64)`.
    fn word(&mut self) -> TermId {
        let head = self.b.global(self.integer);
        let keys = [self.b.ctor(self.unsigned), self.b.ctor(self.w64)];
        self.b.app(head, &keys)
    }

    fn token(&mut self) -> TermId {
        self.b.global(self.token)
    }

    /// `name: T`, held at the class of `T`.
    fn binder(&mut self, name: &str, ty: TermId) -> Binder {
        self.b.written(Written::None, name, ty)
    }

    /// `name: u64`.
    fn of_word(&mut self, name: &str) -> Binder {
        let word = self.word();
        self.binder(name, word)
    }

    /// `name: Token`.
    fn of_token(&mut self, name: &str) -> Binder {
        let token = self.token();
        self.binder(name, token)
    }

    /// `Option(Token)`.
    fn option_of_token(&mut self) -> TermId {
        let head = self.b.type_con(self.option);
        let token = self.token();
        self.b.app(head, &[token])
    }

    /// `name = function (binders) -> result { body }`, the body under the
    /// binders.
    fn function(
        &mut self,
        name: &str,
        binders: &[Binder],
        result: TermId,
        body: TermId,
    ) -> GlobalId {
        let ty = self.b.pi(binders, result);
        let lam = self.b.lam(binders, body);
        self.define(name, ty, lam)
    }

    fn define(&mut self, name: &str, ty: TermId, body: TermId) -> GlobalId {
        let id = self.b.define(name, ty, body);
        self.names.insert(id, format!("hand.{name}"));
        id
    }

    /// `name: tracked function (binders) -> result`, with no body.
    fn tracked_extern(&mut self, name: &str, binders: &[Binder], result: TermId) -> GlobalId {
        let ty = self.b.tracked_pi(binders, result);
        let id = self.b.declare(name, ty);
        self.names.insert(id, format!("hand.{name}"));
        id
    }

    /// Says of a definition what the checker finds of it (`lang.md` 1.2).
    fn kind(&mut self, id: GlobalId, kind: Kind) {
        let at = id.index() as usize;
        if self.info.erased.len() <= at {
            self.info.erased.resize(at + 1, Kind::Runs);
        }
        self.info.erased[at] = kind;
    }

    /// Makes a definition an action, as the checker does of one that takes
    /// or gives a value used once (rule 6 of `lang.md` 1.3).
    fn action(&mut self, id: GlobalId) {
        self.b
            .signature
            .set_action(id)
            .expect("the global is declared");
    }

    fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        let head = self.b.global(global);
        self.b.app(head, args)
    }

    fn lower(mut self, roots: &[GlobalId]) -> Program {
        let region = Region::new();
        let cx = self.b.take_cx(&region);
        // A definition no test marked runs, as the checker would find.
        let count = cx.signature().global_count() as usize;
        if self.info.erased.len() < count {
            self.info.erased.resize(count, Kind::Runs);
        }
        let b = &self.b;
        let names = |name: Name| b.text(name);
        let qualified = self.names.clone();
        let global_name = move |id: GlobalId| qualified.get(&id).cloned().unwrap_or_default();
        let entries = Entries {
            roots,
            ..Entries::default()
        };
        let checked = Checked::assumed(cx.signature());
        let lowered: Result<(Program, _), Vec<LowerError>> = lower_entries(
            cx.store(),
            cx.signature(),
            &checked,
            &self.info,
            &names,
            &global_name,
            entries,
            Target::Arm64Apple,
        );
        match lowered {
            Ok((program, _)) => program,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        }
    }
}

/// The function of this name.
fn function<'p>(program: &'p Program, name: &str) -> &'p Function {
    program
        .functions
        .iter()
        .find(|function| function.name == name)
        .unwrap_or_else(|| {
            let names: Vec<&str> = program.functions.iter().map(|f| f.name.as_str()).collect();
            panic!("no function {name} among {names:?}")
        })
}

/// The number of the function of this name.
fn function_id(program: &Program, name: &str) -> FuncId {
    let index = program
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap_or_else(|| panic!("no function {name}"));
    FuncId::new(index as u32)
}

/// The types of the parameters of a function.
fn param_types(function: &Function) -> Vec<Ty> {
    function.blocks[0]
        .params
        .iter()
        .map(|(_, ty)| *ty)
        .collect()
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

/// What a root gives for these arguments, run by the interpreter.
fn ran_with(program: &Program, name: &str, args: &[RunValue]) -> Vec<RunValue> {
    let (results, _) = run_function(
        program,
        Target::Arm64Apple,
        function_id(program, name),
        args,
        Steps::DEFAULT,
        Strict::No,
    )
    .unwrap_or_else(|error| panic!("the interpreter stopped: {error}"));
    results
}

/// The same, on words.
fn ran(program: &Program, name: &str, args: &[u64]) -> Vec<RunValue> {
    let args: Vec<RunValue> = args.iter().map(|arg| RunValue::I64(*arg)).collect();
    ran_with(program, name, &args)
}

/// The words a root gives.
fn words(values: &[u64]) -> Vec<RunValue> {
    values.iter().map(|value| RunValue::I64(*value)).collect()
}

// ---- binders, fields and results ------------------------------------------------

#[test]
fn a_tracked_parameter_and_a_tracked_result_field_change_no_code() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // plain = function (x: u64) -> (y: u64) { (y = x) }
        let x = hand.of_word("x");
        let y = hand.of_word("y");
        let result = hand.b.tuple_ty(&[y]);
        let given = hand.b.var(0);
        let body = hand.b.tuple(result, &[given]);
        let plain = hand.function("plain", &[x], result, body);
        // token = function (x: u64, held: Token) -> (y: u64, held: Token) {
        //     (y = x, held = held)
        // }
        let x = hand.of_word("x");
        let held = hand.of_token("held");
        let y = hand.of_word("y");
        let back = hand.of_token("held");
        let result = hand.b.tuple_ty(&[y, back]);
        let given = hand.b.var(1);
        let token = hand.b.var(0);
        let body = hand.b.tuple(result, &[given, token]);
        let with_token = hand.function("token", &[x, held], result, body);
        // marked = function (x: u64, made: tracked Option(Token))
        //     -> (y: u64, made: tracked Option(Token)) { (y = x, made = made) }
        let x = hand.of_word("x");
        let option = hand.option_of_token();
        let made = hand.b.tracked("made", option);
        let y = hand.of_word("y");
        let option = hand.option_of_token();
        let back = hand.b.tracked("made", option);
        let result = hand.b.tuple_ty(&[y, back]);
        let given = hand.b.var(1);
        let token = hand.b.var(0);
        let body = hand.b.tuple(result, &[given, token]);
        let marked = hand.function("marked", &[x, made], result, body);

        let program = hand.lower(&[plain, with_token, marked]);
        let plain = function(&program, "hand_dplain");
        assert_eq!(param_types(plain), vec![Ty::I64]);
        assert_eq!(plain.results, vec![Ty::I64]);
        for name in ["hand_dtoken", "hand_dmarked"] {
            let same = Function {
                name: plain.name.clone(),
                ..function(&program, name).clone()
            };
            assert_eq!(&same, plain, "{name}");
            assert_eq!(ran(&program, name, &[7]), words(&[7]));
        }
        assert_eq!(ran(&program, "hand_dplain", &[7]), words(&[7]));
        // `Option(Token)` held `tracked` has no tag: no variant was made.
        assert!(program.variants.is_empty(), "{:?}", program.variants);
    });
}

#[test]
fn a_token_given_back_alone_is_a_function_of_nothing() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // pass = function (held: Token) -> Token { held }
        let held = hand.of_token("held");
        let result = hand.token();
        let body = hand.b.var(0);
        let pass = hand.function("pass", &[held], result, body);
        let program = hand.lower(&[pass]);
        let pass = function(&program, "hand_dpass");
        assert_eq!(param_types(pass), vec![]);
        assert_eq!(pass.results, vec![]);
        assert!(ops_of(pass).is_empty());
        assert_eq!(pass.blocks[0].end, End::Return(vec![]));
        assert_eq!(ran(&program, "hand_dpass", &[]), vec![]);
    });
}

// ---- tracked functions ------------------------------------------------------------

#[test]
fn a_tracked_function_has_no_symbol_and_a_call_of_it_no_instruction() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // open: tracked function (held: Token) -> (held: Token, more: Token)
        let held = hand.of_token("held");
        let back = hand.of_token("held");
        let more = hand.of_token("more");
        let pair = hand.b.tuple_ty(&[back, more]);
        let open = hand.tracked_extern("open", &[held], pair);
        // join = tracked function (held: Token, more: Token, n: u64) -> Token
        //     { held }
        let held = hand.of_token("held");
        let more = hand.of_token("more");
        let n = hand.of_word("n");
        let result = hand.token();
        let ty = hand.b.tracked_pi(&[held, more, n], result);
        let body = hand.b.var(2);
        let lam = hand.b.lam(&[held, more, n], body);
        let join = hand.define("join", ty, lam);
        hand.kind(join, Kind::Tracked);
        // main = function (x: u64, held: Token) -> (y: u64, held: Token) {
        //     both = open(held);
        //     one = join(both.held, both.more, x);
        //     (y = x, held = one)
        // }
        let x = hand.of_word("x");
        let held = hand.of_token("held");
        let y = hand.of_word("y");
        let back = hand.of_token("held");
        let result = hand.b.tuple_ty(&[y, back]);
        // Under [x, held, both, one].
        let given = hand.b.var(3);
        let one = hand.b.var(0);
        let value = hand.b.tuple(result, &[given, one]);
        // Under [x, held, both].
        let both = hand.b.var(0);
        let first = hand.b.proj(both, 0, "held");
        let both = hand.b.var(0);
        let second = hand.b.proj(both, 1, "more");
        let count = hand.b.var(2);
        let joined = hand.call(join, &[first, second, count]);
        let token = hand.token();
        let inner = hand.b.let_in("one", token, joined, value);
        // Under [x, held].
        let token = hand.b.var(0);
        let opened = hand.call(open, &[token]);
        let body = hand.b.let_in("both", pair, opened, inner);
        let main = hand.function("main", &[x, held], result, body);

        let program = hand.lower(&[main]);
        let names: Vec<&str> = program.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, vec!["hand_dmain"]);
        assert!(program.symbols.is_empty(), "{:?}", program.symbols);
        let main = function(&program, "hand_dmain");
        assert_eq!(param_types(main), vec![Ty::I64]);
        assert!(ops_of(main).is_empty(), "{:?}", ops_of(main));
        assert_eq!(ran(&program, "hand_dmain", &[3]), words(&[3]));
    });
}

#[test]
fn a_call_through_a_tracked_function_value_is_nothing() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // through = function (x: u64, f: tracked function (held: Token) -> Token,
        //                     held: Token) -> Token { f(held) }
        let x = hand.of_word("x");
        let inner = hand.of_token("held");
        let token = hand.token();
        let moves = hand.b.tracked_pi(&[inner], token);
        let f = hand.binder("f", moves);
        let held = hand.of_token("held");
        let result = hand.token();
        let callee = hand.b.var(1);
        let given = hand.b.var(0);
        let body = hand.b.app(callee, &[given]);
        let through = hand.function("through", &[x, f, held], result, body);
        let program = hand.lower(&[through]);
        let through = function(&program, "hand_dthrough");
        assert_eq!(param_types(through), vec![Ty::I64]);
        assert_eq!(through.results, vec![]);
        assert!(ops_of(through).is_empty(), "{:?}", ops_of(through));
        assert_eq!(ran(&program, "hand_dthrough", &[1]), vec![]);
    });
}

// ---- records ----------------------------------------------------------------------

/// `(at: u64, access: Token, alloc: Token)`.
fn word_and_two_tokens(hand: &mut Hand) -> TermId {
    let at = hand.of_word("at");
    let access = hand.of_token("access");
    let alloc = hand.of_token("alloc");
    hand.b.tuple_ty(&[at, access, alloc])
}

#[test]
fn a_tuple_of_one_word_and_two_tokens_is_one_word() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // keep = function (v: (at: u64, access: Token, alloc: Token))
        //     -> (at: u64, access: Token, alloc: Token) { v }
        let triple = word_and_two_tokens(&mut hand);
        let v = hand.binder("v", triple);
        let body = hand.b.var(0);
        let keep = hand.function("keep", &[v], triple, body);
        // split = function (v: (at: u64, access: Token, alloc: Token))
        //     -> (at: u64, alloc: Token) { (at = v.at, alloc = v.alloc) }
        let triple = word_and_two_tokens(&mut hand);
        let v = hand.binder("v", triple);
        let at = hand.of_word("at");
        let alloc = hand.of_token("alloc");
        let pair = hand.b.tuple_ty(&[at, alloc]);
        let whole = hand.b.var(0);
        let word = hand.b.proj(whole, 0, "at");
        let whole = hand.b.var(0);
        let token = hand.b.proj(whole, 2, "alloc");
        let body = hand.b.tuple(pair, &[word, token]);
        let split = hand.function("split", &[v], pair, body);
        // apart = function (v: (at: u64, access: Token, alloc: Token))
        //     -> (alloc: Token, at: u64) {
        //     match v { (at, access, alloc) { (alloc = alloc, at = at) } }
        // }
        let triple = word_and_two_tokens(&mut hand);
        let v = hand.binder("v", triple);
        let alloc = hand.of_token("alloc");
        let at = hand.of_word("at");
        let pair = hand.b.tuple_ty(&[alloc, at]);
        // Under [v, at, access, alloc].
        let token = hand.b.var(0);
        let word = hand.b.var(2);
        let taken = hand.b.tuple(pair, &[token, word]);
        let whole = hand.b.var(0);
        let arm = Arm {
            ctor: None,
            names: &["at", "access", "alloc"],
            body: taken,
        };
        let body = hand.b.match_full(whole, None, "v", pair, &[arm], None);
        let apart = hand.function("apart", &[v], pair, body);

        let program = hand.lower(&[keep, split, apart]);
        for name in ["hand_dkeep", "hand_dsplit", "hand_dapart"] {
            let lowered = function(&program, name);
            assert_eq!(param_types(lowered), vec![Ty::I64], "{name}");
            assert_eq!(lowered.results, vec![Ty::I64], "{name}");
            assert!(ops_of(lowered).is_empty(), "{name}: {:?}", ops_of(lowered));
            assert_eq!(ran(&program, name, &[9]), words(&[9]), "{name}");
        }
        // A record of one leaf needs no struct.
        assert!(program.layouts.is_empty(), "{:?}", program.layouts);
    });
}

#[test]
fn a_type_of_a_word_and_a_token_is_that_word() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // Cell = type { Cell(at: u64, access: Token) }
        let cell = hand.b.declare_type("Cell", &[], &[]);
        let at = hand.of_word("at");
        let access = hand.of_token("access");
        let cell_of = hand.b.declare_ctor(cell, "Cell", &[at, access], &[]);
        // make = function (x: u64, held: Token) -> Cell { .Cell(x, held) }
        let x = hand.of_word("x");
        let held = hand.of_token("held");
        let result = hand.b.type_con(cell);
        let head = hand.b.ctor(cell_of);
        let word = hand.b.var(1);
        let token = hand.b.var(0);
        let body = hand.b.app(head, &[word, token]);
        let make = hand.function("make", &[x, held], result, body);
        // read = function (c: Cell) -> (at: u64, access: Token) {
        //     (at = c.at, access = c.access)
        // }
        let ty = hand.b.type_con(cell);
        let c = hand.binder("c", ty);
        let at = hand.of_word("at");
        let access = hand.of_token("access");
        let pair = hand.b.tuple_ty(&[at, access]);
        let whole = hand.b.var(0);
        let word = hand.b.proj(whole, 0, "at");
        let whole = hand.b.var(0);
        let token = hand.b.proj(whole, 1, "access");
        let body = hand.b.tuple(pair, &[word, token]);
        let read = hand.function("read", &[c], pair, body);

        let program = hand.lower(&[make, read]);
        for name in ["hand_dmake", "hand_dread"] {
            let lowered = function(&program, name);
            assert_eq!(param_types(lowered), vec![Ty::I64], "{name}");
            assert_eq!(lowered.results, vec![Ty::I64], "{name}");
            assert!(ops_of(lowered).is_empty(), "{name}: {:?}", ops_of(lowered));
            assert_eq!(ran(&program, name, &[11]), words(&[11]), "{name}");
        }
        assert!(program.layouts.is_empty(), "{:?}", program.layouts);
        assert!(program.variants.is_empty(), "{:?}", program.variants);
    });
}

// ---- the tag ----------------------------------------------------------------------

/// `spend: tracked function (held: Token) -> ()`, and the type `()`.
fn spend(hand: &mut Hand) -> (GlobalId, TermId) {
    let held = hand.of_token("held");
    let nothing = hand.b.tuple_ty(&[]);
    (hand.tracked_extern("spend", &[held], nothing), nothing)
}

#[test]
fn an_option_of_a_token_in_the_program_is_a_tag_and_a_match_on_it_a_jump() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        let (spend, nothing) = spend(&mut hand);
        // pick = function (o: Option(Token)) -> u64 {
        //     match o { .None { 1 } .Some(value) { _ = spend(value); 2 } }
        // }
        let option = hand.option_of_token();
        let o = hand.binder("o", option);
        let result = hand.word();
        let scrutinee = hand.b.var(0);
        let one = hand.b.u64_lit(1);
        // Under [o, value].
        let value = hand.b.var(0);
        let spent = hand.call(spend, &[value]);
        let two = hand.b.u64_lit(2);
        let taken = hand.b.let_in("_", nothing, spent, two);
        let motive = hand.word();
        let (option_id, none, some) = (hand.option, hand.none, hand.some);
        let body = hand
            .b
            .match_on(scrutinee, option_id, motive, &[(none, one), (some, taken)]);
        let pick = hand.function("pick", &[o], result, body);
        // full = function (x: u64, held: Token) -> u64 { pick(.Some(Token, held)) }
        let x = hand.of_word("x");
        let held = hand.of_token("held");
        let result = hand.word();
        let head = hand.b.ctor(some);
        let token_ty = hand.token();
        let token = hand.b.var(0);
        let made = hand.b.app(head, &[token_ty, token]);
        let body = hand.call(pick, &[made]);
        let full = hand.function("full", &[x, held], result, body);
        // empty = function (x: u64) -> u64 { pick(.None(Token)) }
        let x = hand.of_word("x");
        let result = hand.word();
        let head = hand.b.ctor(none);
        let token_ty = hand.token();
        let made = hand.b.app(head, &[token_ty]);
        let body = hand.call(pick, &[made]);
        let empty = hand.function("empty", &[x], result, body);

        let program = hand.lower(&[full, empty]);
        // One variant, none of whose constructors holds a leaf: a tag.
        let [variant] = program.variants.as_slice() else {
            panic!("the variants: {:?}", program.variants);
        };
        let fields: Vec<(&str, &[Ty])> = variant
            .ctors
            .iter()
            .map(|ctor| (ctor.name.as_str(), ctor.fields.as_slice()))
            .collect();
        assert_eq!(fields, vec![("None", &[][..]), ("Some", &[][..])]);
        let pick = program
            .functions
            .iter()
            .find(|function| function.name.starts_with("hand_dpick"))
            .expect("pick is lowered");
        let [Ty::Variant(tag)] = param_types(pick)[..] else {
            panic!("the parameters of pick: {:?}", param_types(pick));
        };
        // The tag is no larger than a word on either target.
        for target in [Target::Arm64Apple, Target::X8664Linux] {
            let layouts = Layouts::new(&program, target).expect("the program is laid out");
            let size = layouts
                .of_ty(Ty::Variant(tag))
                .expect("the tag is laid out");
            assert!(
                size.size >= 1 && size.size <= target.word().size,
                "{size:?}"
            );
        }
        // The `match` is a jump on the tag, and nothing else is done: the
        // call of the tracked function is no instruction.
        assert!(matches!(&pick.blocks[0].end, End::Switch { arms, .. } if arms.len() == 2));
        let consts = |op: &Op| matches!(op, Op::ConstI64(_));
        assert!(ops_of(pick).iter().all(consts), "{:?}", ops_of(pick));
        assert!(program.symbols.is_empty(), "{:?}", program.symbols);
        // Building it is a `Make` with no field.
        let full = function(&program, "hand_dfull");
        assert_eq!(param_types(full), vec![Ty::I64]);
        assert!(
            ops_of(full)
                .iter()
                .any(|op| matches!(op, Op::Make { ctor: 1, fields, .. } if fields.is_empty())),
            "{:?}",
            ops_of(full)
        );
        assert_eq!(ran(&program, "hand_dfull", &[0]), words(&[2]));
        assert_eq!(ran(&program, "hand_dempty", &[0]), words(&[1]));
    });
}

#[test]
fn a_match_on_a_value_held_tracked_reads_no_tag() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // Natural = type { zero, succ(pred: Natural) }
        let nat = hand.b.declare_type("Natural", &[], &[]);
        let nat_ty = hand.b.type_con(nat);
        let zero = hand.b.declare_ctor(nat, "zero", &[], &[]);
        let pred = hand.binder("pred", nat_ty);
        let succ = hand.b.declare_ctor(nat, "succ", &[pred], &[]);
        // Slot = type (n: Natural) {
        //     Free: Slot(zero),
        //     Spare(held: Token): Slot(zero),
        //     Taken(held: Token): Slot(succ(zero)),
        // }
        // `Free` and `Spare` have one result type, so a `Slot` needs a tag.
        let n = hand.b.erased("n", nat_ty);
        let slot = hand.b.declare_type("Slot", &[], &[n]);
        let at_zero = hand.b.ctor(zero);
        hand.b.declare_ctor(slot, "Free", &[], &[at_zero]);
        let held = hand.of_token("held");
        let at_zero = hand.b.ctor(zero);
        hand.b.declare_ctor(slot, "Spare", &[held], &[at_zero]);
        let held = hand.of_token("held");
        let head = hand.b.ctor(succ);
        let none = hand.b.ctor(zero);
        let at_one = hand.b.app(head, &[none]);
        let taken = hand.b.declare_ctor(slot, "Taken", &[held], &[at_one]);
        // take = function (x: u64, made: tracked Slot(succ(zero)))
        //     -> (y: u64, held: Token) {
        //     match made { .Taken(held) { (y = x, held = held) } }
        // }
        let slot_at_one = |hand: &mut Hand| {
            let head = hand.b.ctor(succ);
            let none = hand.b.ctor(zero);
            let one = hand.b.app(head, &[none]);
            let former = hand.b.type_con(slot);
            hand.b.app(former, &[one])
        };
        let x = hand.of_word("x");
        let ty = slot_at_one(&mut hand);
        let made = hand.b.tracked("made", ty);
        let y = hand.of_word("y");
        let held = hand.of_token("held");
        let result = hand.b.tuple_ty(&[y, held]);
        // Under [x, made, held].
        let given = hand.b.var(2);
        let token = hand.b.var(0);
        let value = hand.b.tuple(result, &[given, token]);
        let scrutinee = hand.b.var(0);
        let body = hand.b.match_on(scrutinee, slot, result, &[(taken, value)]);
        let take = hand.function("take", &[x, made], result, body);

        let program = hand.lower(&[take]);
        let take = function(&program, "hand_dtake");
        assert_eq!(param_types(take), vec![Ty::I64]);
        assert_eq!(take.results, vec![Ty::I64]);
        assert_eq!(take.blocks.len(), 1);
        assert!(matches!(take.blocks[0].end, End::Return(_)));
        assert!(ops_of(take).is_empty(), "{:?}", ops_of(take));
        assert!(program.variants.is_empty(), "{:?}", program.variants);
        assert_eq!(ran(&program, "hand_dtake", &[5]), words(&[5]));
    });
}

#[test]
fn a_value_of_a_type_that_needs_no_tag_is_held_whole_and_reads_no_tag() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // Natural = type { zero, succ(pred: Natural) }
        let nat = hand.b.declare_type("Natural", &[], &[]);
        let nat_ty = hand.b.type_con(nat);
        let zero = hand.b.declare_ctor(nat, "zero", &[], &[]);
        let pred = hand.binder("pred", nat_ty);
        let succ = hand.b.declare_ctor(nat, "succ", &[pred], &[]);
        // Pick = type (n: Natural) {
        //     Wide(low: u64, high: u64): Pick(zero),
        //     Narrow(small: u64): Pick(succ(zero)),
        // }
        // The two result types never unify, so a `Pick` needs no tag
        // (`lang.md` 3.3) and is held whole (`lang.md` 5).
        let n = hand.b.erased("n", nat_ty);
        let pick = hand.b.declare_type("Pick", &[], &[n]);
        let low = hand.of_word("low");
        let high = hand.of_word("high");
        let at_zero = hand.b.ctor(zero);
        hand.b.declare_ctor(pick, "Wide", &[low, high], &[at_zero]);
        let small = hand.of_word("small");
        let head = hand.b.ctor(succ);
        let none = hand.b.ctor(zero);
        let at_one = hand.b.app(head, &[none]);
        let narrow = hand.b.declare_ctor(pick, "Narrow", &[small], &[at_one]);
        let pick_at_one = |hand: &mut Hand| {
            let head = hand.b.ctor(succ);
            let none = hand.b.ctor(zero);
            let one = hand.b.app(head, &[none]);
            let former = hand.b.type_con(pick);
            hand.b.app(former, &[one])
        };
        // made = function (x: u64) -> Pick(succ(zero)) { .Narrow(small = x) }
        let x = hand.of_word("x");
        let result = pick_at_one(&mut hand);
        let head = hand.b.ctor(narrow);
        let given = hand.b.var(0);
        let body = hand.b.app(head, &[given]);
        let made = hand.function("made", &[x], result, body);
        // taken = function (picked: Pick(succ(zero))) -> u64 {
        //     match picked { .Narrow(small) { small } }
        // }
        let ty = pick_at_one(&mut hand);
        let picked = hand.binder("picked", ty);
        let result = hand.word();
        let scrutinee = hand.b.var(0);
        let small = hand.b.var(0);
        let body = hand.b.match_on(scrutinee, pick, result, &[(narrow, small)]);
        let taken = hand.function("taken", &[picked], result, body);
        // round = function (x: u64) -> u64 { taken(picked = made(x)) }
        let x = hand.of_word("x");
        let result = hand.word();
        let given = hand.b.var(0);
        let value = hand.call(made, &[given]);
        let body = hand.call(taken, &[value]);
        let round = hand.function("round", &[x], result, body);

        let program = hand.lower(&[round]);
        // Its place in memory is a variant with no tag, and none is made
        // for a tag.
        let names: Vec<(&str, bool)> = program
            .variants
            .iter()
            .map(|def| (def.name.as_str(), def.untagged))
            .collect();
        assert_eq!(names, vec![("Pick_held", true)]);
        // Its value is the address of its block, given back in the caller's
        // slot, and the constructor is its field at offset 0.
        let made = function(&program, "hand_dmade");
        assert_eq!(param_types(made), vec![Ty::I64, Ty::Ptr]);
        assert!(made.results.is_empty(), "{:?}", made.results);
        assert!(
            ops_of(made).iter().all(|op| !matches!(op, Op::Make { .. })),
            "{:?}",
            ops_of(made)
        );
        // The `match` loads the field where it lies and tests nothing.
        let taken = function(&program, "hand_dtaken");
        assert_eq!(param_types(taken), vec![Ty::Ptr]);
        assert_eq!(taken.blocks.len(), 1);
        let loads: Vec<Ty> = ops_of(taken)
            .iter()
            .filter_map(|op| match op {
                Op::Load { ty, .. } => Some(*ty),
                _ => None,
            })
            .collect();
        assert_eq!(loads, vec![Ty::I64]);
        assert_eq!(ran(&program, "hand_dround", &[5]), words(&[5]));
    });
}

// ---- a binding of a call that is no term --------------------------------------------

/// How many instructions of a function are a call.
fn calls(function: &Function) -> usize {
    ops_of(function)
        .iter()
        .filter(|op| matches!(op, Op::Call { .. } | Op::CallCode { .. }))
        .count()
}

#[test]
fn a_binding_of_a_call_that_is_no_term_used_twice_is_one_call() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // fresh = function (x: u64) -> u64 { x }, an action.
        let x = hand.of_word("x");
        let result = hand.word();
        let body = hand.b.var(0);
        let fresh = hand.function("fresh", &[x], result, body);
        hand.action(fresh);
        // twice = function (x: u64) -> (a: u64, b: u64) {
        //     r = fresh(x);
        //     (a = r, b = r)
        // }
        let x = hand.of_word("x");
        let a = hand.of_word("a");
        let b = hand.of_word("b");
        let result = hand.b.tuple_ty(&[a, b]);
        // Under [x, r].
        let first = hand.b.var(0);
        let second = hand.b.var(0);
        let value = hand.b.tuple(result, &[first, second]);
        let given = hand.b.var(0);
        let call = hand.call(fresh, &[given]);
        let word = hand.word();
        let body = hand.b.let_in("r", word, call, value);
        let twice = hand.function("twice", &[x], result, body);

        let program = hand.lower(&[twice]);
        let twice = function(&program, "hand_dtwice");
        assert_eq!(calls(twice), 1, "{:?}", ops_of(twice));
        assert_eq!(ran(&program, "hand_dtwice", &[4]), words(&[4, 4]));
    });
}

#[test]
fn a_call_that_gives_only_a_token_still_runs_once() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // tick = function (x: u64, held: Token) -> (held: Token) { (held = held) },
        // an action: it runs, and what it gives is not in the program.
        let x = hand.of_word("x");
        let held = hand.of_token("held");
        let back = hand.of_token("held");
        let result = hand.b.tuple_ty(&[back]);
        let token = hand.b.var(0);
        let body = hand.b.tuple(result, &[token]);
        let tick = hand.function("tick", &[x, held], result, body);
        hand.action(tick);
        // step = function (x: u64, held: Token) -> (y: u64, held: Token) {
        //     r = tick(x, held);
        //     (y = x, held = r.held)
        // }
        let x = hand.of_word("x");
        let held = hand.of_token("held");
        let y = hand.of_word("y");
        let back = hand.of_token("held");
        let pair = hand.b.tuple_ty(&[y, back]);
        // Under [x, held, r].
        let given = hand.b.var(2);
        let r = hand.b.var(0);
        let token = hand.b.proj(r, 0, "held");
        let value = hand.b.tuple(pair, &[given, token]);
        // Under [x, held].
        let word = hand.b.var(1);
        let token = hand.b.var(0);
        let call = hand.call(tick, &[word, token]);
        let body = hand.b.let_in("r", result, call, value);
        let step = hand.function("step", &[x, held], pair, body);
        // via = function (f: function (x: u64, held: Token) -> (held: Token),
        //                 x: u64, held: Token) -> (y: u64, held: Token) {
        //     r = f(x, held);
        //     (y = x, held = r.held)
        // }
        let inner_x = hand.of_word("x");
        let inner_held = hand.of_token("held");
        let inner_back = hand.of_token("held");
        let inner_result = hand.b.tuple_ty(&[inner_back]);
        let stepper = hand.b.pi(&[inner_x, inner_held], inner_result);
        let f = hand.binder("f", stepper);
        let x = hand.of_word("x");
        let held = hand.of_token("held");
        let y = hand.of_word("y");
        let back = hand.of_token("held");
        let pair = hand.b.tuple_ty(&[y, back]);
        // Under [f, x, held, r].
        let given = hand.b.var(2);
        let r = hand.b.var(0);
        let token = hand.b.proj(r, 0, "held");
        let value = hand.b.tuple(pair, &[given, token]);
        // Under [f, x, held].
        let callee = hand.b.var(2);
        let word = hand.b.var(1);
        let token = hand.b.var(0);
        let call = hand.b.app(callee, &[word, token]);
        let body = hand.b.let_in("r", inner_result, call, value);
        let via = hand.function("via", &[f, x, held], pair, body);

        let program = hand.lower(&[step, via, tick]);
        let step = function(&program, "hand_dstep");
        assert_eq!(param_types(step), vec![Ty::I64]);
        assert_eq!(calls(step), 1, "{:?}", ops_of(step));
        assert_eq!(ran(&program, "hand_dstep", &[6]), words(&[6]));
        let via = function(&program, "hand_dvia");
        assert_eq!(param_types(via), vec![Ty::Code, Ty::I64]);
        assert_eq!(calls(via), 1, "{:?}", ops_of(via));
        let tick = RunValue::Code(function_id(&program, "hand_dtick"));
        assert_eq!(
            ran_with(&program, "hand_dvia", &[tick, RunValue::I64(8)]),
            words(&[8])
        );
    });
}

#[test]
fn a_type_that_waits_on_what_such_a_binding_names_has_no_layout() {
    let mut hand = Hand::new();
    // Natural = type { zero, succ(pred: Natural) }, and count = function () -> Natural
    // { zero }, an action.
    let nat = hand.b.declare_type("Natural", &[], &[]);
    let nat_ty = hand.b.type_con(nat);
    let zero = hand.b.declare_ctor(nat, "zero", &[], &[]);
    let pred = hand.binder("pred", nat_ty);
    let succ = hand.b.declare_ctor(nat, "succ", &[pred], &[]);
    let body = hand.b.ctor(zero);
    let count = hand.function("count", &[], nat_ty, body);
    hand.action(count);
    // match { n = count(); n } { .zero { u64 } .succ(pred) { u64 } }: what
    // `n` names is a new value, so the type never reduces.
    let call = hand.call(count, &[]);
    let n = hand.b.var(0);
    let bound = hand.b.let_in("n", nat_ty, call, n);
    let motive = hand.b.sort();
    let word = hand.word();
    let chosen = hand
        .b
        .match_on(bound, nat, motive, &[(zero, word), (succ, word)]);

    let names = |name: Name| hand.b.text(name);
    let mut judge = lus_kernel::Kernel::new(&hand.b.store, &hand.b.signature, &hand.info);
    let value =
        lus_kernel::eval::eval(&mut judge, &KernelEnv::new(), chosen).expect("the type evaluates");
    let mut table = Leaves::new();
    table.declare_types(&hand.b.signature);
    let found = table.leaves_of(&mut judge, &names, &Context::new().erased(), &value);
    assert!(
        matches!(found, Err(LeafError::NoLayout(NoLayout::StuckOnErased(_)))),
        "{found:?}"
    );
}

// ---- what an instance erases ------------------------------------------------------------

#[test]
fn a_generic_body_that_names_its_binder_lowers_at_a_type_of_tokens() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // keep = function (T: Type, x: T) -> T { x }
        let binders = |hand: &mut Hand| {
            let sort = hand.b.sort();
            let t = hand.b.written(Written::None, "T", sort);
            let of = hand.b.var(0);
            let x = hand.b.written(Written::None, "x", of);
            vec![t, x]
        };
        let own = binders(&mut hand);
        let result = hand.b.var(1);
        let ty = hand.b.pi(&own, result);
        let own = binders(&mut hand);
        let x = hand.b.var(0);
        let lam = hand.b.lam(&own, x);
        let keep = hand.define("keep", ty, lam);
        // held = function (token: Token) -> Token { keep(Token, token) }: at
        // `Token` the binder `x` is a token, and a mention of a token is
        // nothing, so the instance is not refused (`lang.md` 5).
        let token = hand.of_token("token");
        let result = hand.token();
        let (at, given) = (hand.token(), hand.b.var(0));
        let body = hand.call(keep, &[at, given]);
        let held = hand.function("held", &[token], result, body);
        // word = function (n: u64) -> u64 { keep(u64, n) }: the same body
        // with its binder in the program.
        let n = hand.of_word("n");
        let result = hand.word();
        let (at, given) = (hand.word(), hand.b.var(0));
        let body = hand.call(keep, &[at, given]);
        let word = hand.function("word", &[n], result, body);

        let program = hand.lower(&[held, word]);
        let held = function(&program, "hand_dheld");
        assert_eq!(param_types(held), vec![]);
        assert_eq!(held.results, vec![]);
        assert_eq!(ran(&program, "hand_dheld", &[]), vec![]);
        assert_eq!(ran(&program, "hand_dword", &[7]), words(&[7]));
        // The instance at `Token` takes nothing and gives nothing.
        let at_token: Vec<&Function> = program
            .functions
            .iter()
            .filter(|function| function.name.starts_with("hand_dkeep"))
            .filter(|function| function.results.is_empty())
            .collect();
        let [at_token] = at_token.as_slice() else {
            panic!("{:?}", program.functions);
        };
        assert_eq!(param_types(at_token), vec![]);
        assert!(ops_of(at_token).is_empty());
    });
}

#[test]
fn a_match_on_an_erased_value_of_a_type_with_one_constructor_is_no_instruction() {
    with_big_stack(|| {
        let mut hand = Hand::new();
        // Pair = type { Pair(a: u64, b: u64) }: a type with a size and one
        // constructor.
        let pair = hand.b.declare_type("Pair", &[], &[]);
        let (a, b) = (hand.of_word("a"), hand.of_word("b"));
        let pair_of = hand.b.declare_ctor(pair, "Pair", &[a, b], &[]);
        // plain = function (x: u64) -> u64 { x }
        let x = hand.of_word("x");
        let result = hand.word();
        let body = hand.b.var(0);
        let plain = hand.function("plain", &[x], result, body);
        // apart = function (p: ghost Pair, x: u64) -> u64 { match p { .Pair(a, b) { x } } }:
        // one constructor fits, its fields are not in the program, and the
        // `match` compiles to its branch (rule 5 of `lang.md` 1.3).
        let pair_ty = hand.b.type_con(pair);
        let p = hand.b.erased("p", pair_ty);
        let x = hand.of_word("x");
        let result = hand.word();
        let scrutinee = hand.b.var(1);
        // The branch stands under [p, x, a, b].
        let taken = hand.b.var(2);
        let motive = hand.word();
        let body = hand
            .b
            .match_on(scrutinee, pair, motive, &[(pair_of, taken)]);
        let apart = hand.function("apart", &[p, x], result, body);
        // both = function (t: ghost (a: u64, b: u64), x: u64) -> u64 { match t { (a, b) { x } } }
        let (a, b) = (hand.of_word("a"), hand.of_word("b"));
        let tuple_ty = hand.b.tuple_ty(&[a, b]);
        let t = hand.b.erased("t", tuple_ty);
        let x = hand.of_word("x");
        let result = hand.word();
        let scrutinee = hand.b.var(1);
        let taken = hand.b.var(2);
        let motive = hand.word();
        let arms = [Arm {
            ctor: None,
            names: &["a", "b"],
            body: taken,
        }];
        let body = hand.b.match_full(scrutinee, None, "t", motive, &arms, None);
        let both = hand.function("both", &[t, x], result, body);

        let program = hand.lower(&[plain, apart, both]);
        let plain = function(&program, "hand_dplain");
        for name in ["hand_dapart", "hand_dboth"] {
            let same = Function {
                name: plain.name.clone(),
                ..function(&program, name).clone()
            };
            assert_eq!(&same, plain, "{name}");
            assert_eq!(ran(&program, name, &[9]), words(&[9]));
        }
    });
}
