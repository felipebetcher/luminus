//! The instances of a program (`lang.md` 5): a definition that calls itself at
//! a larger type is refused (LUS6004), a cycle of forward declarations is one
//! recursion, a swap of two types ends, and a chain past the bound is refused.
//! A parameter of function type fixes nothing in an instance, since its value
//! is a code address. An instance and a global of a like name do not meet. A
//! `main` that takes no host is refused (LUS6005).
//!
//! The definitions that recurse at a larger type are core terms written by
//! hand, since the library has none. The `main` is elaborated and checked as
//! `lus check` does, from the disk, with one more file in memory.

use std::collections::BTreeMap;

use lus_backend::lower::erase::{Presence, Scope};
use lus_backend::lower::instance::{Instances, MAX_CHAIN, Printer, main_of};
use lus_backend::lower::{Instance, InstanceArg, LowerError};

use lus_core::check::CheckInfo;
use lus_core::eval::{Cx, eval};
use lus_core::ids::Mark;
use lus_core::ids::{GlobalId, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::library::Known;
use lus_core::region::Region;
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold, Written};
use lus_core::testing::Prelude;
use lus_core::value::{Env, Value};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The text of a name, for a test that reads no error text.
fn no_name(_: Name) -> String {
    "_".to_string()
}

/// The qualified name of a global, for a test that reads no error text.
fn no_global(_: GlobalId) -> String {
    "f".to_string()
}

/// What the tests that read no error text write the errors with.
const PRINTER: Printer<'static> = Printer {
    names: &no_name,
    global_name: &no_global,
};

// ---- the library -------------------------------------------------------------

/// The disk, and one more file in memory at a path of its own.
struct WithMain {
    main: Option<(String, String)>,
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match &self.main {
            Some((at, text)) if at == path => Ok(text.clone()),
            _ => DiskFiles.read(path),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        match &self.main {
            Some((at, _)) if at == path => Some(path.to_string()),
            _ => DiskFiles.identity(path),
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// What a test reads of one checked run.
struct Lib<'a> {
    cx: &'a mut Cx<'static>,
    levels: &'a mut LevelGraph,
    info: CheckInfo,
    /// The text of the name of every global, type and constructor.
    texts: BTreeMap<Name, String>,
    /// Every definition, by its module and its name.
    defs: BTreeMap<(String, String), GlobalId>,
}

impl Lib<'_> {
    fn def(&self, module: &str, name: &str) -> GlobalId {
        match self.defs.get(&(module.to_string(), name.to_string())) {
            Some(id) => *id,
            None => panic!("no definition {module}.{name}"),
        }
    }

    /// The text of names, as the caller of the lowering hands it over.
    fn names(&self) -> impl Fn(Name) -> String + use<> {
        let texts = self.texts.clone();
        move |name| texts.get(&name).cloned().unwrap_or_else(|| "_".to_string())
    }
}

/// Elaborates and checks the library with `inputs`, and `main` as
/// `main.lus` when it is given, and hands what the run left to `work`.
fn with_run<T: Send>(
    inputs: &[&str],
    main: Option<&str>,
    work: impl FnOnce(&mut Lib) -> T + Send,
) -> T {
    let inputs: Vec<String> = inputs.iter().map(|one| one.to_string()).collect();
    let main = main.map(str::to_string);
    with_big_stack(move || {
        let root = repo_root();
        let std = root.join("std").to_string_lossy().into_owned();
        let mut paths: Vec<String> = inputs
            .iter()
            .map(|one| root.join(one).to_string_lossy().into_owned())
            .collect();
        // Beside the library, not under its root, so the module is `main`.
        let at = root.join("main.lus");
        let at = at.to_string_lossy().into_owned();
        if main.is_some() {
            paths.push(at.clone());
        }
        let files = WithMain {
            main: main.map(|text| (at, text)),
        };
        let mut session = load(&files, &[("std".to_string(), std)], &paths);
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
        let mut texts = BTreeMap::new();
        {
            let ctx = run.ctx();
            let signature = ctx.cx().signature();
            for index in 0..signature.global_count() {
                if let Some(decl) = signature.global(GlobalId::new(index)) {
                    texts.insert(decl.name, ctx.text_of(decl.name));
                }
            }
            for index in 0..signature.type_con_count() {
                if let Some(decl) = signature.type_con(TypeConId::new(index)) {
                    texts.insert(decl.name, ctx.text_of(decl.name));
                }
            }
        }
        let defs = run
            .definitions()
            .iter()
            .map(|defined| {
                let module = session.name_of(defined.module).to_string();
                ((module, run.ctx().text_of(defined.name)), defined.global)
            })
            .collect();
        let info = run.check_info().clone();
        let (cx, levels) = run.ctx_mut().core_mut();
        let mut lib = Lib {
            cx,
            levels,
            info,
            texts,
            defs,
        };
        work(&mut lib)
    })
}

/// The value, or a test that fails saying what the lowering said.
fn ok<T>(result: Result<T, LowerError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the lowering said: {error:?}"),
    }
}

/// The value of a closed term.
fn closed<'r>(cx: &Cx<'r>, term: TermId) -> Value<'r> {
    match eval(cx, &Env::empty(), term) {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The value of a term of the scope.
fn value_in<'r>(cx: &Cx<'r>, scope: &Scope<'r>, term: TermId) -> Value<'r> {
    match eval(cx, scope.env(), term) {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

// ---- main ---------------------------------------------------------------------

#[test]
fn a_main_that_takes_no_host_is_refused() {
    with_run(
        &["std/prelude.lus", "std/fixed_integers.lus"],
        Some(&lus_testkit::program!(
            "a_main_that_takes_no_host_is_refused"
        )),
        |lib| {
            let main = lib.def("main", "main");
            let names = lib.names();
            let found = main_of(lib.cx, lib.levels, &lib.info, &names, main);
            let ty = lib.cx.signature().global(main).map(|decl| decl.ty);
            match found {
                Err(LowerError::WrongMain {
                    found, found_text, ..
                }) => {
                    assert_eq!(Some(found), ty);
                    assert_eq!(found_text, "function () -> u64");
                }
                other => panic!("{other:?}"),
            }
        },
    );
}

// ---- recursion at a larger type -------------------------------------------------

/// `List(T)`, and globals that call each other at types made from it.
struct Recursive {
    p: Prelude,
    list: TypeConId,
}

impl Recursive {
    fn new() -> Recursive {
        let mut p = Prelude::new(true);
        let sort = p.b.sort();
        let t = p.b.erased("T", sort);
        let list = p.b.declare_type("List", &[t], &[]);
        p.b.declare_ctor(list, "nil", &[], &[]);
        Recursive { p, list }
    }

    /// Declares `name: function (T: Type) -> Natural` with no body yet.
    fn declare(&mut self, name: &str) -> GlobalId {
        let sort = self.p.b.sort();
        let t = self.p.b.erased("T", sort);
        let nat = self.p.nat_ty;
        let ty = self.p.b.pi(&[t], nat);
        self.p
            .b
            .declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Def)
    }

    /// `List(T)` under the one binder `T`.
    fn list_of_t(&mut self) -> TermId {
        let head = self.p.b.type_con(self.list);
        let t = self.p.b.var(0);
        self.p.b.app(head, &[t])
    }

    /// Gives `caller` the body `function (T: Type) { callee(argument) }`.
    fn calls(&mut self, caller: GlobalId, callee: GlobalId, argument: TermId) {
        let sort = self.p.b.sort();
        let t = self.p.b.erased("T", sort);
        let call = self.p.call(callee, &[argument]);
        let body = self.p.b.lam(&[t], call);
        if let Err(error) = self.p.b.signature.set_global_body(caller, body) {
            panic!("{error}");
        }
    }
}

/// Lowers one instance as far as its one call: pushes it, opens its scope,
/// evaluates the argument of the call there, and enters what the call asks.
fn lower_call<'r>(
    instances: &mut Instances<'r>,
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    instance: &Instance,
    callee: GlobalId,
    argument: TermId,
) -> Result<u32, LowerError> {
    lower_call_with(instances, cx, levels, instance, callee, &[argument])
}

/// The same, for a call of several arguments.
fn lower_call_with<'r>(
    instances: &mut Instances<'r>,
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    instance: &Instance,
    callee: GlobalId,
    arguments: &[TermId],
) -> Result<u32, LowerError> {
    ok(instances.push_stack(instance));
    let (scope, _) = ok(Scope::of_instance(cx, levels, instances.keys(), instance));
    let values: Vec<Value<'r>> = arguments
        .iter()
        .map(|argument| value_in(cx, &scope, *argument))
        .collect();
    let asked = ok(instances.instance_of(cx, levels, &scope, callee, &values));
    let entered = instances.enter(cx, PRINTER, asked, Origin(7));
    instances.pop_stack();
    entered
}

#[test]
fn a_definition_that_calls_itself_at_a_larger_type_is_refused() {
    let region = Region::new();
    let mut r = Recursive::new();
    let f = r.declare("f");
    let argument = r.list_of_t();
    r.calls(f, f, argument);
    let nat = r.p.nat_ty;
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx(&region);
    let mut instances = ok(Instances::new(&cx));
    let scope = Scope::new(&region);
    let at_nat = closed(&cx, nat);
    let first = ok(instances.instance_of(&mut cx, &mut levels, &scope, f, &[at_nat]));
    assert_eq!(
        instances.enter(&cx, PRINTER, first.clone(), Origin(1)),
        Ok(0)
    );
    assert_eq!(instances.next().as_ref(), Some(&first));
    let found = lower_call(&mut instances, &mut cx, &mut levels, &first, f, argument);
    match found {
        Err(LowerError::PolymorphicRecursion {
            call,
            building,
            asked,
            building_text,
            asked_text,
        }) => {
            // Both instances are written with the names the caller gave:
            // every name is `_` here and the definition is `f`.
            assert_eq!(building_text, "f(_)");
            assert_eq!(asked_text, "f(_(_))");
            assert_eq!(call, Origin(7));
            assert_eq!(building, first);
            assert_eq!(asked.global, f);
            assert_ne!(asked, first);
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(instances.len(), 1);
}

#[test]
fn a_recursion_at_a_larger_type_names_its_types_as_the_source_writes_them() {
    let region = Region::new();
    // f(T) calls f(List(T)), first at `u8 = FixedInteger(.Unsigned, .Bits8)`. Both
    // instances are written with `u8`, not with the type it unfolds to, and
    // the call is still found to ask for a larger type.
    let mut r = Recursive::new();
    let f = r.declare("f");
    let argument = r.list_of_t();
    r.calls(f, f, argument);
    r.p.b.integers();
    let builtins = *r.p.b.signature.builtins();
    let (Some(integer), Some(unsigned), Some(w8)) = (
        builtins.global(Known::FixedIntegersFixedInteger),
        builtins.ctor(Known::FixedIntegersSignUnsigned),
        builtins.ctor(Known::FixedIntegersWidthBits8),
    ) else {
        panic!("the integers declare no `Integer`, `.Unsigned` or `.W8`");
    };
    let head = r.p.b.global(integer);
    let (sign, width) = (r.p.b.ctor(unsigned), r.p.b.ctor(w8));
    let body = r.p.b.app(head, &[sign, width]);
    let many = r.p.b.sort_of(SortClass::Many);
    let u8_id = r.p.b.define("u8", many, body);
    let u8_ty = r.p.b.global(u8_id);
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx(&region);
    let builder = &r.p.b;
    let names = |name: Name| builder.text(name);
    let printer = Printer {
        names: &names,
        global_name: &no_global,
    };
    let mut instances = ok(Instances::new(&cx));
    let at_u8 = closed(&cx, u8_ty);
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(&region), f, &[at_u8]));
    assert_eq!(
        instances.enter(&cx, printer, first.clone(), Origin(1)),
        Ok(0)
    );
    assert_eq!(instances.next().as_ref(), Some(&first));
    ok(instances.push_stack(&first));
    let (scope, _) = ok(Scope::of_instance(
        &mut cx,
        &mut levels,
        instances.keys(),
        &first,
    ));
    let value = value_in(&cx, &scope, argument);
    let asked = ok(instances.instance_of(&mut cx, &mut levels, &scope, f, &[value]));
    match instances.enter(&cx, printer, asked, Origin(7)) {
        Err(LowerError::PolymorphicRecursion {
            building_text,
            asked_text,
            ..
        }) => {
            assert_eq!(building_text, "f(u8)");
            assert_eq!(asked_text, "f(List(u8))");
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_cycle_of_forward_declarations_is_one_recursion() {
    let region = Region::new();
    // f(T) calls g(List(T)), and g(T) calls f(T).
    let mut r = Recursive::new();
    let f = r.declare("f");
    let g = r.declare("g");
    let larger = r.list_of_t();
    let same = r.p.b.var(0);
    r.calls(f, g, larger);
    r.calls(g, f, same);
    let nat = r.p.nat_ty;
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx(&region);
    let mut instances = ok(Instances::new(&cx));
    assert_eq!(instances.group_of(f), instances.group_of(g));
    let at_nat = closed(&cx, nat);
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(&region), f, &[at_nat]));
    assert_eq!(
        instances.enter(&cx, PRINTER, first.clone(), Origin(1)),
        Ok(0)
    );
    let Some(lowering) = instances.next() else {
        panic!("no instance to lower");
    };
    assert_eq!(
        lower_call(&mut instances, &mut cx, &mut levels, &lowering, g, larger),
        Ok(1)
    );
    let Some(lowering) = instances.next() else {
        panic!("no instance to lower");
    };
    assert_eq!(lowering.global, g);
    let found = lower_call(&mut instances, &mut cx, &mut levels, &lowering, f, same);
    match found {
        Err(LowerError::PolymorphicRecursion { building, .. }) => assert_eq!(building, first),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_call_at_the_same_type_or_a_smaller_one_is_no_recursion_at_a_larger_type() {
    let region = Region::new();
    let mut r = Recursive::new();
    let f = r.declare("f");
    let same = r.p.b.var(0);
    r.calls(f, f, same);
    let nat = r.p.nat_ty;
    let list = r.list;
    let head = r.p.b.type_con(list);
    let list_of_nat = r.p.b.app(head, &[nat]);
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx(&region);
    let mut instances = ok(Instances::new(&cx));
    // f(List(Natural)) calls f(Natural), which is smaller, and f(Natural) calls itself.
    let at_list = closed(&cx, list_of_nat);
    let first =
        ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(&region), f, &[at_list]));
    assert_eq!(
        instances.enter(&cx, PRINTER, first.clone(), Origin(1)),
        Ok(0)
    );
    let Some(lowering) = instances.next() else {
        panic!("no instance to lower");
    };
    ok(instances.push_stack(&lowering));
    let at_nat = closed(&cx, nat);
    let smaller =
        ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(&region), f, &[at_nat]));
    assert_eq!(
        instances.enter(&cx, PRINTER, smaller.clone(), Origin(2)),
        Ok(1)
    );
    assert_eq!(instances.pop_stack(), Some(first));
    let Some(lowering) = instances.next() else {
        panic!("no instance to lower");
    };
    assert_eq!(lowering, smaller);
    assert_eq!(
        lower_call(&mut instances, &mut cx, &mut levels, &lowering, f, same),
        Ok(1)
    );
    assert!(instances.next().is_none());
}

#[test]
fn two_definitions_of_one_name_get_two_names() {
    let region = Region::new();
    let mut r = Recursive::new();
    let nat = r.p.nat_ty;
    let zero = r.p.unary(0);
    let one = r.p.b.define("copy", nat, zero);
    let zero = r.p.unary(0);
    let other = r.p.b.define("copy", nat, zero);
    let f = r.declare("f");
    let texts: Vec<(Name, String)> = ["copy", "f"]
        .iter()
        .map(|text| (r.p.b.name(text), text.to_string()))
        .collect();
    let names = move |name: Name| {
        texts
            .iter()
            .find(|(one, _)| *one == name)
            .map(|(_, text)| text.clone())
            .unwrap_or_default()
    };
    let cx = r.p.b.take_cx(&region);
    let by_id: Vec<(GlobalId, String)> = [one, other, f]
        .iter()
        .filter_map(|id| Some((*id, names(cx.signature().global(*id)?.name))))
        .collect();
    let names = move |id: GlobalId| {
        by_id
            .iter()
            .find(|(one, _)| *one == id)
            .map(|(_, text)| text.clone())
            .unwrap_or_default()
    };
    let mut instances = ok(Instances::new(&cx));
    let first = Instance {
        global: one,
        args: Vec::new(),
    };
    let second = Instance {
        global: other,
        args: Vec::new(),
    };
    let generic = Instance {
        global: f,
        args: vec![InstanceArg::Plain],
    };
    for instance in [&first, &second, &generic] {
        ok(instances.enter(&cx, PRINTER, instance.clone(), Origin(1)));
    }
    assert_eq!(instances.name(&names, &first), "copy");
    assert_eq!(instances.name(&names, &second), "copy_d1");
    assert_eq!(instances.name(&names, &generic), "f");
    let unknown = Instance {
        global: f,
        args: vec![InstanceArg::Plain, InstanceArg::Plain],
    };
    assert_eq!(instances.name(&names, &unknown), "f_d_x3f_");
}

// ---- recursion over two types, and the bound ------------------------------------

impl Recursive {
    /// Declares `name: function (A: Type, B: Type) -> Natural` with no body yet.
    fn declare2(&mut self, name: &str) -> GlobalId {
        let sort = self.p.b.sort();
        let a = self.p.b.erased("A", sort);
        let sort = self.p.b.sort();
        let b = self.p.b.erased("B", sort);
        let nat = self.p.nat_ty;
        let ty = self.p.b.pi(&[a, b], nat);
        self.p
            .b
            .declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Def)
    }

    /// Gives `caller` the body `function (A: Type, B: Type) { callee(a, b) }`.
    fn calls2(&mut self, caller: GlobalId, callee: GlobalId, a: TermId, b: TermId) {
        let sort = self.p.b.sort();
        let first = self.p.b.erased("A", sort);
        let sort = self.p.b.sort();
        let second = self.p.b.erased("B", sort);
        let call = self.p.call(callee, &[a, b]);
        let body = self.p.b.lam(&[first, second], call);
        if let Err(error) = self.p.b.signature.set_global_body(caller, body) {
            panic!("{error}");
        }
    }

    /// A type former `name` with no parameter and one constructor.
    fn plain_type(&mut self, name: &str) -> TermId {
        let id = self.p.b.declare_type(name, &[], &[]);
        self.p.b.declare_ctor(id, "it", &[], &[]);
        self.p.b.type_con(id)
    }
}

/// Lowers the worklist of `f` one call at a time, each instance calling `f`
/// at `a` and `b`, until a call is refused or `steps` instances were lowered.
fn run_calls(
    r: Recursive,
    f: GlobalId,
    start: (TermId, TermId),
    call: (TermId, TermId),
    steps: usize,
) -> Result<usize, LowerError> {
    let region = Region::new();
    let mut r = r;
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx(&region);
    let mut instances = ok(Instances::new(&cx));
    let args = [closed(&cx, start.0), closed(&cx, start.1)];
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(&region), f, &args));
    ok(instances.enter(&cx, PRINTER, first, Origin(1)));
    for _ in 0..steps {
        let Some(lowering) = instances.next() else {
            return Ok(instances.len());
        };
        lower_call_with(
            &mut instances,
            &mut cx,
            &mut levels,
            &lowering,
            f,
            &[call.0, call.1],
        )?;
    }
    Ok(instances.len())
}

#[test]
fn a_swap_of_two_types_ends() {
    // f(A, B) calls f(B, A): f(Natural, Tag) and f(Tag, Natural), and no more.
    let mut r = Recursive::new();
    let f = r.declare2("f");
    let (a, b) = (r.p.b.var(1), r.p.b.var(0));
    r.calls2(f, f, b, a);
    let tag = r.plain_type("Tag");
    let nat = r.p.nat_ty;
    assert_eq!(run_calls(r, f, (nat, tag), (b, a), 10), Ok(2));
}

#[test]
fn a_swap_that_grows_one_side_is_refused() {
    // f(A, B) calls f(B, List(A)): f(Natural, Tag), f(Tag, List(Natural)), then
    // f(List(Natural), List(Tag)), larger than the first at both places.
    let mut r = Recursive::new();
    let f = r.declare2("f");
    let (a, b) = (r.p.b.var(1), r.p.b.var(0));
    let head = r.p.b.type_con(r.list);
    let list_a = r.p.b.app(head, &[a]);
    r.calls2(f, f, b, list_a);
    let tag = r.plain_type("Tag");
    let nat = r.p.nat_ty;
    let found = run_calls(r, f, (nat, tag), (b, list_a), 10);
    assert!(
        matches!(found, Err(LowerError::PolymorphicRecursion { .. })),
        "{found:?}"
    );
}

#[test]
fn a_chain_past_the_bound_is_refused() {
    let region = Region::new();
    // f(T) calls itself; here the chain is made by hand, at `Tag(0)`,
    // `Tag(1)`, and so on: no type contains another, so only the bound
    // stops it.
    let mut r = Recursive::new();
    let f = r.declare("f");
    let same = r.p.b.var(0);
    r.calls(f, f, same);
    let nat = r.p.nat_ty;
    let n = r.p.b.binder(Mark::Erased, "n", nat);
    let tag = r.p.b.declare_type("Tag", &[n], &[]);
    r.p.b.declare_ctor(tag, "it", &[], &[]);
    let mut tags = Vec::new();
    for number in 0..=MAX_CHAIN {
        let literal = r.p.b.nat_lit(number as u64);
        let head = r.p.b.type_con(tag);
        tags.push(r.p.b.app(head, &[literal]));
    }
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx(&region);
    let mut instances = ok(Instances::new(&cx));
    let mut instance_at = |cx: &mut _, instances: &mut _, term: TermId| {
        let value = closed(&*cx, term);
        ok(Instances::instance_of(
            instances,
            cx,
            &mut levels,
            &Scope::new(&region),
            f,
            &[value],
        ))
    };
    let first = instance_at(&mut cx, &mut instances, tags[0]);
    assert_eq!(
        instances.enter(&cx, PRINTER, first.clone(), Origin(1)),
        Ok(0)
    );
    for (number, term) in tags.iter().enumerate().skip(1) {
        let Some(lowering) = instances.next() else {
            panic!("the worklist is empty at {number}");
        };
        ok(instances.push_stack(&lowering));
        let asked = instance_at(&mut cx, &mut instances, *term);
        let entered = instances.enter(&cx, PRINTER, asked.clone(), Origin(7));
        instances.pop_stack();
        if number < MAX_CHAIN {
            assert_eq!(entered, Ok(number as u32));
            continue;
        }
        match entered {
            Err(LowerError::GrowingChain {
                call,
                first: from,
                asked: refused,
                ..
            }) => {
                assert_eq!(call, Origin(7));
                assert_eq!(from, first);
                assert_eq!(refused, asked);
            }
            other => panic!("{other:?}"),
        }
    }
    assert_eq!(instances.len(), MAX_CHAIN);
}

// ---- a function value ---------------------------------------------------------

#[test]
fn a_parameter_of_function_type_fixes_nothing_in_an_instance() {
    let region = Region::new();
    // h(k: function (x: Word) -> Word, T: Type) is called with a named
    // function and with a lambda: both are one instance, keyed by `T` alone,
    // since a function value is a code address (`lang.md` 5). `Word` is a
    // declared type of class `free`, so the function type is of class `free`.
    let mut r = Recursive::new();
    let many = r.p.b.sort_of(SortClass::Many);
    let word =
        r.p.b
            .declare_global("Word", many, None, Unfold::Opaque, GlobalKind::Extern);
    let nat = r.p.b.global(word);
    let at_nat = r.p.nat_ty;
    let x = r.p.b.written(Written::None, "x", nat);
    let fun = r.p.b.pi(&[x], nat);
    let k = r.p.b.written(Written::None, "k", fun);
    let sort = r.p.b.sort();
    let t = r.p.b.erased("T", sort);
    let ty = r.p.b.pi(&[k, t], nat);
    let h =
        r.p.b
            .declare_global("h", ty, None, Unfold::Transparent, GlobalKind::Def);
    let x = r.p.b.written(Written::None, "x", nat);
    let body = r.p.b.var(0);
    let lambda = r.p.b.lam(&[x], body);
    let x = r.p.b.written(Written::None, "x", nat);
    let ty = r.p.b.pi(&[x], nat);
    let x = r.p.b.written(Written::None, "x", nat);
    let body = r.p.b.var(0);
    let body = r.p.b.lam(&[x], body);
    let same = r.p.b.define("same", ty, body);
    let named = r.p.b.global(same);
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx(&region);
    let mut instances = ok(Instances::new(&cx));
    let at_nat = closed(&cx, at_nat);
    let mut made = Vec::new();
    for function in [lambda, named] {
        let value = closed(&cx, function);
        let args = [value, at_nat];
        made.push(ok(instances.instance_of(
            &mut cx,
            &mut levels,
            &Scope::new(&region),
            h,
            &args,
        )));
    }
    assert_eq!(made[0], made[1]);
    assert_eq!(made[0].args.first(), Some(&InstanceArg::Plain));
    assert!(matches!(made[0].args.get(1), Some(InstanceArg::Type(_))));
    let (scope, _) = ok(Scope::of_instance(
        &mut cx,
        &mut levels,
        instances.keys(),
        &made[0],
    ));
    // The function parameter has one code leaf; the type binder has none.
    assert_eq!(
        scope.binder_presences(),
        vec![Presence::Leaves, Presence::Erased]
    );
}

// ---- names and main -----------------------------------------------------------

#[test]
fn an_instance_and_a_global_of_a_like_name_do_not_meet() {
    let region = Region::new();
    let mut r = Recursive::new();
    let f = r.declare("f");
    let nat = r.p.nat_ty;
    let zero = r.p.unary(0);
    let f_1 = r.p.b.define("f_1", nat, zero);
    let head = r.p.b.type_con(r.list);
    let list_nat = r.p.b.app(head, &[nat]);
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx(&region);
    let names = move |id: GlobalId| {
        if id == f {
            "f".to_string()
        } else if id == f_1 {
            "f_1".to_string()
        } else {
            String::new()
        }
    };
    let mut instances = ok(Instances::new(&cx));
    for term in [nat, list_nat] {
        let value = closed(&cx, term);
        let made =
            ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(&region), f, &[value]));
        ok(instances.enter(&cx, PRINTER, made, Origin(1)));
    }
    let plain = Instance {
        global: f_1,
        args: Vec::new(),
    };
    ok(instances.enter(&cx, PRINTER, plain.clone(), Origin(1)));
    let second = instances.instance(1).cloned();
    let Some(second) = second else {
        panic!("no second instance");
    };
    let one = instances.name(&names, &second);
    let other = instances.name(&names, &plain);
    assert_eq!((one.as_str(), other.as_str()), ("f_d1", "f__1"));
}
