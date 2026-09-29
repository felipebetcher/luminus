//! The instances of a program (`lang.md` 5): one for each type a `Type` or
//! family binder is called at, the caller's variables folded, and nothing
//! for a parameter of function type, whose value is a code address; a
//! definition that calls itself at a larger type refused (LUS6004); `main`
//! checked for its type (LUS6005); one instance for each value of a key,
//! a key standing as its value, a call through a key direct, a `match` on
//! a key compiled to the branch taken, a `const` over a key computed at the
//! instance, and a top-level constant mentioned as its value form
//! (`lang.md` 2.15 and 5).
//!
//! The library and the examples are elaborated and checked as `lus check`
//! does. The definitions that recurse at a larger type are core terms written
//! by hand, since the library has none.

use std::collections::BTreeMap;

use lus_backend::layout::Target;
use lus_backend::lower::erase::{Presence, Scope};
use lus_backend::lower::instance::{Instances, MAX_CHAIN, Printer, main_of};
use lus_backend::lower::names::rewrite;
use lus_backend::lower::{Instance, InstanceArg, LowerError, lower_roots};
use lus_backend::rir::interp::{Steps, Strict, Value as RirValue, run_function};
use lus_backend::rir::print::print_program;
use lus_backend::rir::{End, FuncId, Op, Program};
use std::rc::Rc;

use lus_core::check::CheckInfo;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{GlobalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::ids::{Ix, Mark};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, SortClass, Term, Unfold, Written};
use lus_core::testing::Prelude;
use lus_core::value::Head;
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
    cx: &'a mut Cx,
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

    fn global(&self, name: &str) -> GlobalId {
        let signature = self.cx.signature();
        (0..signature.global_count())
            .map(GlobalId::new)
            .find(|id| {
                signature.global(*id).is_some_and(|decl| {
                    self.texts.get(&decl.name).map(String::as_str) == Some(name)
                })
            })
            .unwrap_or_else(|| panic!("no global {name}"))
    }

    /// The text of names, as the caller of the lowering hands it over.
    fn names(&self) -> impl Fn(Name) -> String + use<> {
        let texts = self.texts.clone();
        move |name| texts.get(&name).cloned().unwrap_or_else(|| "_".to_string())
    }

    /// The qualified name of every definition, as the caller of the lowering
    /// hands it over.
    fn global_names(&self) -> impl Fn(GlobalId) -> String + use<> {
        let by_id: BTreeMap<GlobalId, String> = self
            .defs
            .iter()
            .map(|((module, name), id)| (*id, format!("{module}.{name}")))
            .collect();
        move |id| by_id.get(&id).cloned().unwrap_or_else(|| "_".to_string())
    }

    /// The one type former of that name.
    fn type_con(&self, name: &str) -> TypeConId {
        let signature = self.cx.signature();
        (0..signature.type_con_count())
            .map(TypeConId::new)
            .find(|id| {
                signature.type_con(*id).is_some_and(|decl| {
                    self.texts.get(&decl.name).map(String::as_str) == Some(name)
                })
            })
            .unwrap_or_else(|| panic!("no type {name}"))
    }

    fn add(&mut self, term: Term) -> TermId {
        self.cx.store_mut().add(term, Origin::CHECKER)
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

/// The library and the examples that run.
const LIBRARY: &[&str] = &[
    "std/prelude.lus",
    "std/machine.lus",
    "std/memory.lus",
    "std/effects.lus",
    "std/vec.lus",
    "examples/hello.lus",
];

/// The value, or a test that fails saying what the lowering said.
fn ok<T>(result: Result<T, LowerError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the lowering said: {error:?}"),
    }
}

/// The value of a closed term.
fn closed(cx: &Cx, term: TermId) -> Value {
    match eval(cx, &Env::empty(), term) {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

// ---- the instances of the library -------------------------------------------------

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_definition_at_two_types_is_two_instances_and_at_one_type_one() {
    with_run(LIBRARY, None, |lib| {
        let new = lib.def("std.vec", "new");
        let u64_global = lib.global("u64");
        let ptr = lib.global("Ptr");
        let u64_term = lib
            .cx
            .store_mut()
            .add(Term::Global(u64_global), Origin::CHECKER);
        let ptr_head = lib.cx.store_mut().add(Term::Global(ptr), Origin::CHECKER);
        let args = lib.cx.store_mut().add_terms(&[u64_term]);
        let ptr_u64 = lib
            .cx
            .store_mut()
            .add(Term::App(ptr_head, args), Origin::CHECKER);
        let u64_value = closed(lib.cx, u64_term);
        let ptr_value = closed(lib.cx, ptr_u64);
        let mut instances = ok(Instances::new(lib.cx));
        let scope = Scope::new();
        let mut instance_at = |lib: &mut Lib, ty: &Value| {
            let args = [ty.clone(), Value::var(Lvl(0)), Value::U64(16)];
            ok(instances.instance_of(lib.cx, lib.levels, &scope, new, &args))
        };
        let at_u64 = instance_at(lib, &u64_value);
        let at_ptr = instance_at(lib, &ptr_value);
        let again = instance_at(lib, &u64_value);
        assert_eq!(at_u64, again);
        assert_ne!(at_u64, at_ptr);
        assert!(matches!(at_u64.args.first(), Some(InstanceArg::Type(_))));
        assert_eq!(
            at_u64.args.get(1..),
            Some(&[InstanceArg::Plain, InstanceArg::Plain][..])
        );
        let mut instances = ok(Instances::new(lib.cx));
        let enter = |instances: &mut Instances, lib: &mut Lib, ty: &Value| {
            let args = [ty.clone(), Value::var(Lvl(0)), Value::U64(16)];
            let scope = Scope::new();
            let made = ok(instances.instance_of(lib.cx, lib.levels, &scope, new, &args));
            ok(instances.enter(lib.cx, PRINTER, made, Origin::CHECKER))
        };
        assert_eq!(enter(&mut instances, lib, &u64_value), 0);
        assert_eq!(enter(&mut instances, lib, &ptr_value), 1);
        assert_eq!(enter(&mut instances, lib, &u64_value), 0);
        assert_eq!(instances.len(), 2);
        let names = lib.global_names();
        let first = instances.next();
        let second = instances.next();
        assert!(instances.next().is_none());
        let (Some(first), Some(second)) = (first, second) else {
            panic!("the worklist lost an instance");
        };
        assert_eq!(instances.name(&names, &first), "vec_dnew_d0");
        assert_eq!(instances.name(&names, &second), "vec_dnew_d1");
        let names = lib.names();
        let key = |instance: &Instance| match instance.args.first() {
            Some(InstanceArg::Type(key)) => *key,
            other => panic!("{other:?}"),
        };
        assert_eq!(instances.keys().text(lib.cx, &names, key(&first)), "u64");
        assert_eq!(
            instances.keys().text(lib.cx, &names, key(&second)),
            "Ptr(u64)"
        );
    });
}

/// The value of a term of the scope.
fn value_in(cx: &Cx, scope: &Scope, term: TermId) -> Value {
    match eval(cx, scope.env(), term) {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn the_main_of_the_examples_has_the_right_type() {
    let inputs = &[
        "std/prelude.lus",
        "std/machine.lus",
        "examples/hello.lus",
        "examples/rc_main.lus",
    ];
    with_run(inputs, None, |lib| {
        assert!(lib.cx.signature().builtins().host.is_some());
        for module in ["hello", "rc_main"] {
            let main = lib.def(module, "main");
            assert_eq!(
                main_of(lib.cx, lib.levels, &lib.info, &no_name, main),
                Ok(())
            );
        }
        // A definition of another type is not a `main`.
        let size = lib.def("std.vec", "size");
        assert!(matches!(
            main_of(lib.cx, lib.levels, &lib.info, &no_name, size),
            Err(LowerError::WrongMain { .. })
        ));
        // Neither is an `extern` of the right shape.
        let puts = lib.global("puts");
        assert!(matches!(
            main_of(lib.cx, lib.levels, &lib.info, &no_name, puts),
            Err(LowerError::WrongMain { .. })
        ));
    });
}

const WRONG_MAIN: &str = "
main = function () -> u64 {
    7
};
";

#[test]
fn a_main_that_takes_no_host_is_refused() {
    with_run(
        &["std/prelude.lus", "std/machine.lus"],
        Some(WRONG_MAIN),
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

    /// Declares `name: function (T: Type) -> Nat` with no body yet.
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
fn lower_call(
    instances: &mut Instances,
    cx: &mut Cx,
    levels: &mut LevelGraph,
    instance: &Instance,
    callee: GlobalId,
    argument: TermId,
) -> Result<u32, LowerError> {
    lower_call_with(instances, cx, levels, instance, callee, &[argument])
}

/// The same, for a call of several arguments.
fn lower_call_with(
    instances: &mut Instances,
    cx: &mut Cx,
    levels: &mut LevelGraph,
    instance: &Instance,
    callee: GlobalId,
    arguments: &[TermId],
) -> Result<u32, LowerError> {
    ok(instances.push_stack(instance));
    let (scope, _) = ok(Scope::of_instance(cx, levels, instances.keys(), instance));
    let values: Vec<Value> = arguments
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
    let mut r = Recursive::new();
    let f = r.declare("f");
    let argument = r.list_of_t();
    r.calls(f, f, argument);
    let nat = r.p.nat_ty;
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx();
    let mut instances = ok(Instances::new(&cx));
    let scope = Scope::new();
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
fn a_cycle_of_forward_declarations_is_one_recursion() {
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
    let mut cx = r.p.b.take_cx();
    let mut instances = ok(Instances::new(&cx));
    assert_eq!(instances.group_of(f), instances.group_of(g));
    let at_nat = closed(&cx, nat);
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &[at_nat]));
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
    let mut r = Recursive::new();
    let f = r.declare("f");
    let same = r.p.b.var(0);
    r.calls(f, f, same);
    let nat = r.p.nat_ty;
    let list = r.list;
    let head = r.p.b.type_con(list);
    let list_of_nat = r.p.b.app(head, &[nat]);
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx();
    let mut instances = ok(Instances::new(&cx));
    // f(List(Nat)) calls f(Nat), which is smaller, and f(Nat) calls itself.
    let at_list = closed(&cx, list_of_nat);
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &[at_list]));
    assert_eq!(
        instances.enter(&cx, PRINTER, first.clone(), Origin(1)),
        Ok(0)
    );
    let Some(lowering) = instances.next() else {
        panic!("no instance to lower");
    };
    ok(instances.push_stack(&lowering));
    let at_nat = closed(&cx, nat);
    let smaller = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &[at_nat]));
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
    let mut r = Recursive::new();
    let nat = r.p.nat_ty;
    let zero = r.p.unary(0);
    let one = r.p.b.define("twin", nat, zero);
    let zero = r.p.unary(0);
    let other = r.p.b.define("twin", nat, zero);
    let f = r.declare("f");
    let texts: Vec<(Name, String)> = ["twin", "f"]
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
    let cx = r.p.b.take_cx();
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
    assert_eq!(instances.name(&names, &first), "twin");
    assert_eq!(instances.name(&names, &second), "twin_d1");
    assert_eq!(instances.name(&names, &generic), "f");
    let unknown = Instance {
        global: f,
        args: vec![InstanceArg::Plain, InstanceArg::Plain],
    };
    assert_eq!(instances.name(&names, &unknown), "f_d_x3f_");
}

// ---- the caller's variables ---------------------------------------------------

/// `List(u64)`, `Vec(u64, x)` and the scope `items, other: List(u64)`.
fn scope_of_two_lists(lib: &mut Lib) -> (Scope, Value, Value) {
    let u64_value = Value::Rigid(Head::Global(lib.global("u64")), Vec::new());
    let list = lib.type_con("List");
    let list_u64 = Value::TypeCon(list, Rc::from(vec![u64_value.clone()]));
    let mut scope = Scope::new();
    scope.bind(list_u64.clone(), Mark::Erased, Presence::Erased);
    scope.bind(list_u64, Mark::Erased, Presence::Erased);
    let vec = lib.type_con("Vec");
    let at = |level| Value::TypeCon(vec, Rc::from(vec![u64_value.clone(), Value::var(level)]));
    (scope, at(Lvl(0)), at(Lvl(1)))
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_type_argument_that_names_a_variable_of_the_caller_is_folded() {
    with_run(LIBRARY, None, |lib| {
        let new = lib.def("std.vec", "new");
        let (scope, items, other) = scope_of_two_lists(lib);
        let mut instances = ok(Instances::new(lib.cx));
        let mut at = |lib: &mut Lib, ty: &Value| {
            let args = [ty.clone(), Value::var(Lvl(0)), Value::U64(16)];
            ok(instances.instance_of(lib.cx, lib.levels, &scope, new, &args))
        };
        let a = at(lib, &items);
        let b = at(lib, &other);
        assert_eq!(a, b);
        // A `Ptr` of it is keyed too, and is another instance.
        let ptr = lib.global("Ptr");
        let ptr_items = Value::Rigid(
            Head::Global(ptr),
            vec![lus_core::value::Elim::App(Rc::from(vec![items.clone()]))],
        );
        let c = at(lib, &ptr_items);
        assert_ne!(a, c);
        assert!(matches!(c.args.first(), Some(InstanceArg::Type(_))));
        // The instance opens: its type binder is the key's value, over the
        // placeholder at level 0.
        let (opened, _) = ok(Scope::of_instance(lib.cx, lib.levels, instances.keys(), &a));
        assert_eq!(opened.presence(Lvl(0)), Some(Presence::Erased));
        assert_eq!(opened.binder_presences().len(), 3);
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_family_binder_is_keyed_like_a_type_binder() {
    with_run(LIBRARY, None, |lib| {
        let cast = lib.def("std.prelude", "cast");
        let (scope, _, _) = scope_of_two_lists(lib);
        let u64_term = lib.add(Term::Global(lib.global("u64")));
        let vec = lib.add(Term::TypeCon(lib.type_con("Vec")));
        // `function (x: u64) { Vec(u64, items) }` and the same over `other`,
        // written in the scope `items, other`: inside the lambda, `other` is
        // index 1 and `items` index 2.
        let family = |lib: &mut Lib, ix: u32| {
            let var = lib.add(Term::Var(Ix(ix)));
            let args = lib.cx.store_mut().add_terms(&[u64_term, var]);
            let body = lib.add(Term::App(vec, args));
            let x = Binder::new(Name(0), u64_term, Written::from_mark(Mark::Erased), false);
            let telescope = lib.cx.store_mut().add_telescope(&[x]);
            let lam = lib.add(Term::Lam(telescope, body));
            value_in(lib.cx, &scope, lam)
        };
        let over_items = family(lib, 2);
        let over_other = family(lib, 1);
        let u64_value = Value::Rigid(Head::Global(lib.global("u64")), Vec::new());
        let mut instances = ok(Instances::new(lib.cx));
        let mut at = |lib: &mut Lib, family: &Value| {
            let args = [
                u64_value.clone(),
                Value::U64(1),
                Value::U64(1),
                family.clone(),
                Value::var(Lvl(0)),
                Value::var(Lvl(1)),
            ];
            ok(instances.instance_of(lib.cx, lib.levels, &scope, cast, &args))
        };
        let a = at(lib, &over_items);
        let b = at(lib, &over_other);
        assert_eq!(a, b);
        assert!(matches!(a.args.get(3), Some(InstanceArg::Type(_))));
        let (opened, _) = ok(Scope::of_instance(lib.cx, lib.levels, instances.keys(), &a));
        use Presence::{Erased, Leaves};
        assert_eq!(
            opened.binder_presences(),
            vec![Erased, Erased, Erased, Erased, Leaves, Erased]
        );
    });
}

// ---- recursion over two types, and the bound ------------------------------------

impl Recursive {
    /// Declares `name: function (A: Type, B: Type) -> Nat` with no body yet.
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
    let mut r = r;
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx();
    let mut instances = ok(Instances::new(&cx));
    let args = [closed(&cx, start.0), closed(&cx, start.1)];
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &args));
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
    // f(A, B) calls f(B, A): f(Nat, Tag) and f(Tag, Nat), and no more.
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
    // f(A, B) calls f(B, List(A)): f(Nat, Tag), f(Tag, List(Nat)), then
    // f(List(Nat), List(Tag)), larger than the first at both places.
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
    assert_eq!(found.err().map(|error| error.code()), Some(6004));
}

#[test]
fn a_chain_past_the_bound_is_refused() {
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
    let mut cx = r.p.b.take_cx();
    let mut instances = ok(Instances::new(&cx));
    let mut instance_at = |cx: &mut Cx, instances: &mut Instances, term: TermId| {
        let value = closed(cx, term);
        ok(instances.instance_of(cx, &mut levels, &Scope::new(), f, &[value]))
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
    // h(k: function (x: Word) -> Word, T: Type) is called with a named
    // function and with a lambda: both are one instance, keyed by `T` alone,
    // since a function value is a code address (`lang.md` 5). `Word` is a
    // declared type of class `*`, so the function type is of class `*`.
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
    let mut cx = r.p.b.take_cx();
    let mut instances = ok(Instances::new(&cx));
    let at_nat = closed(&cx, at_nat);
    let mut made = Vec::new();
    for function in [lambda, named] {
        let value = closed(&cx, function);
        let args = [value, at_nat.clone()];
        made.push(ok(instances.instance_of(
            &mut cx,
            &mut levels,
            &Scope::new(),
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
    let mut r = Recursive::new();
    let f = r.declare("f");
    let nat = r.p.nat_ty;
    let zero = r.p.unary(0);
    let f_1 = r.p.b.define("f_1", nat, zero);
    let head = r.p.b.type_con(r.list);
    let list_nat = r.p.b.app(head, &[nat]);
    let mut levels = r.p.b.level_graph();
    let mut cx = r.p.b.take_cx();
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
        let made = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &[value]));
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

const OWN_HOST: &str = "
extern Host: 1 Type;

main = function (host: ref Host) {
};
";

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_main_over_a_host_of_its_own_is_refused() {
    with_run(
        &["std/prelude.lus", "std/machine.lus", "std/effects.lus"],
        Some(OWN_HOST),
        |lib| {
            assert!(lib.cx.signature().builtins().host.is_some());
            let main = lib.def("main", "main");
            assert!(matches!(
                main_of(lib.cx, lib.levels, &lib.info, &no_name, main),
                Err(LowerError::WrongMain { .. })
            ));
        },
    );
}

// ---- keys and constants -------------------------------------------------------

/// A program over keys and top-level constants: each root takes `x` and
/// gives a word.
const KEYS: &str = "
(Ord, of_u64, max) = std.ord;

Mode = * type { Low, High };

limit: u64 = 4096;

origin: (x: u64, y: u64) = (x = 5, y = 7);

pick = function (x: u64, mode: const Mode) -> u64 {
    match mode {
        .Low { x / 2 }
        .High { x }
    }
};

below = function (x: u64, n: const u64) -> u64 {
    match x < n {
        .Yes { x }
        .No { n }
    }
};

low = function (x: u64) -> u64 { pick(x, mode = .Low) };

high = function (x: u64) -> u64 { pick(x, mode = .High) };

below_eight = function (x: u64) -> u64 { below(x, n = 8) };

below_nine = function (x: u64) -> u64 { below(x, n = 9) };

below_limit = function (x: u64) -> u64 { below(x, n = limit) };

larger = function (x: u64) -> u64 { max(a = x, b = limit, ord = of_u64) };

first = function (x: u64) -> u64 {
    match x < limit {
        .Yes { origin.x }
        .No { origin.y }
    }
};
";

/// The roots of [`KEYS`], in order.
const KEY_ROOTS: &[&str] = &[
    "low",
    "high",
    "below_eight",
    "below_nine",
    "below_limit",
    "larger",
    "first",
];

/// Lowers the roots of a program written beside the library, and gives the
/// program with the function of each root.
fn lowered_roots(text: &str, roots: &[&str]) -> (Program, Vec<FuncId>) {
    let roots: Vec<String> = roots.iter().map(|root| root.to_string()).collect();
    with_run(
        &["std/prelude.lus", "std/machine.lus", "std/ord.lus"],
        Some(text),
        move |lib| {
            let names = lib.names();
            let global_name = lib.global_names();
            let ids: Vec<GlobalId> = roots.iter().map(|root| lib.def("main", root)).collect();
            let program = match lower_roots(
                lib.cx,
                lib.levels,
                &lib.info,
                &names,
                &global_name,
                &ids,
                Target::Arm64Apple,
            ) {
                Ok(program) => program,
                Err(errors) => panic!("the lowering said: {errors:?}"),
            };
            let funcs = roots
                .iter()
                .map(|root| {
                    let name = rewrite(&format!("main.{root}"));
                    program
                        .functions
                        .iter()
                        .position(|function| function.name == name)
                        .map(|index| FuncId::new(index as u32))
                        .unwrap_or_else(|| {
                            panic!("no function {name} in\n{}", print_program(&program))
                        })
                })
                .collect();
            (program, funcs)
        },
    )
}

/// What the function gives for `x`, run by the interpreter with every fact
/// checked.
fn gives(program: &Program, func: FuncId, x: u64) -> u64 {
    match run_function(
        program,
        Target::Arm64Apple,
        func,
        &[RirValue::I64(x)],
        Steps::DEFAULT,
        Strict::Yes,
    ) {
        Ok((values, _)) => match values.as_slice() {
            [RirValue::I64(value)] => *value,
            other => panic!("the function gave {other:?}"),
        },
        Err(error) => panic!(
            "the interpreter stopped: {error}\n{}",
            print_program(program)
        ),
    }
}

/// The instructions of the functions whose names start so.
fn ops_of<'p>(program: &'p Program, prefix: &str) -> Vec<&'p Op> {
    program
        .functions
        .iter()
        .filter(|function| function.name.starts_with(prefix))
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.insts.iter())
        .map(|inst| &inst.op)
        .collect()
}

#[test]
#[ignore = "waits for its program respelled"]
fn keys_and_constants_run_as_their_values() {
    let (program, funcs) = lowered_roots(KEYS, KEY_ROOTS);
    let run = |root: &str, x: u64| {
        let at = KEY_ROOTS.iter().position(|name| *name == root).unwrap_or(0);
        gives(&program, funcs[at], x)
    };
    assert_eq!((run("low", 10), run("high", 10)), (5, 10));
    assert_eq!((run("below_eight", 3), run("below_eight", 30)), (3, 8));
    assert_eq!((run("below_nine", 3), run("below_nine", 30)), (3, 9));
    assert_eq!((run("below_limit", 3), run("below_limit", 5000)), (3, 4096));
    assert_eq!((run("larger", 3), run("larger", 5000)), (4096, 5000));
    assert_eq!((run("first", 3), run("first", 5000)), (5, 7));
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_definition_has_one_instance_for_each_value_of_its_keys() {
    let (program, _) = lowered_roots(KEYS, KEY_ROOTS);
    let named = |prefix: &str| {
        program
            .functions
            .iter()
            .filter(|function| function.name.starts_with(prefix))
            .count()
    };
    // `pick` at `.Low` and at `.High`; `below` at 8, at 9 and at 4096.
    assert_eq!(named("main_dpick_d"), 2, "{}", print_program(&program));
    assert_eq!(named("main_dbelow_d"), 3, "{}", print_program(&program));
    // A key is nothing at the call: `below` takes `x` alone.
    for function in &program.functions {
        if function.name.starts_with("main_dbelow_d") {
            assert_eq!(function.params().len(), 1, "{}", function.name);
        }
    }
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_key_stands_as_its_value_and_a_match_on_it_is_the_branch_taken() {
    let (program, _) = lowered_roots(KEYS, KEY_ROOTS);
    // `pick` matches on its key: no instance has a switch, and one halves.
    let picks = ops_of(&program, "main_dpick");
    assert!(
        !program
            .functions
            .iter()
            .filter(|function| function.name.starts_with("main_dpick"))
            .flat_map(|function| function.blocks.iter())
            .any(|block| matches!(block.end, End::Switch { .. })),
        "{}",
        print_program(&program)
    );
    assert_eq!(
        picks
            .iter()
            .filter(|op| matches!(op, Op::ShiftRight { .. }))
            .count(),
        1,
        "{}",
        print_program(&program)
    );
    // `below` compares with its key as an immediate.
    let belows = ops_of(&program, "main_dbelow_d");
    for number in [8, 9, 4096] {
        assert!(
            belows
                .iter()
                .any(|op| matches!(op, Op::ConstI64(n) if *n == number)),
            "{number}: {}",
            print_program(&program)
        );
    }
}

/// A `const` over a key, which the checker leaves as written and each
/// instance computes (`lang.md` 2.15).
const HALVED: &str = "
halved = function (x: u64, n: const u64) -> u64 {
    k = const { n / 2 };
    match x < k {
        .Yes { x }
        .No { k }
    }
};

halved_ten = function (x: u64) -> u64 { halved(x, n = 10) };
";

#[test]
#[ignore = "waits for its program respelled"]
fn a_const_over_a_key_is_computed_at_the_instance() {
    let (program, funcs) = lowered_roots(HALVED, &["halved_ten"]);
    assert_eq!(
        (gives(&program, funcs[0], 3), gives(&program, funcs[0], 30)),
        (3, 5)
    );
    // `n / 2` at `n = 10` is the immediate 5, and nothing halves. The
    // prefix names the instance and not `halved_ten`, which calls it.
    let ops = ops_of(&program, "main_dhalved_d1");
    assert!(
        ops.iter().any(|op| matches!(op, Op::ConstI64(5))),
        "{}",
        print_program(&program)
    );
    assert!(
        !ops.iter()
            .any(|op| matches!(op, Op::ShiftRight { .. } | Op::Call { .. })),
        "{}",
        print_program(&program)
    );
}

#[test]
fn a_const_in_runtime_code_runs_as_its_value_form() {
    let text = "
clamp = function (x: u64) -> u64 {
    limit = const { 4000 + 96 };
    match x < limit {
        .Yes { x }
        .No { limit }
    }
};
";
    let (program, funcs) = lowered_roots(text, &["clamp"]);
    assert_eq!(
        (
            gives(&program, funcs[0], 3),
            gives(&program, funcs[0], 5000)
        ),
        (3, 4096)
    );
    let ops = ops_of(&program, "main_dclamp");
    assert!(
        ops.iter().any(|op| matches!(op, Op::ConstI64(4096))),
        "{}",
        print_program(&program)
    );
}

/// A key given a `const` that only a key of the caller stops, by a binding
/// and by a call.
const HALVED_ON: &str = "
scan = function (x: u64, m: const u64) -> u64 {
    match x < m {
        .Yes { x }
        .No { m }
    }
};

half = function (a: u64) -> u64 { half_u64(x = a).h };

by_a_binding = function (x: u64, n: const u64) -> u64 {
    h = const { n / 2 };
    scan(x, m = h)
};

by_a_call = function (x: u64, n: const u64) -> u64 {
    scan(x, m = const half(a = n))
};

halved_ten = function (x: u64) -> u64 { by_a_binding(x, n = 10) };

halved_twenty = function (x: u64) -> u64 { by_a_call(x, n = 20) };
";

#[test]
#[ignore = "waits for its program respelled"]
fn a_key_given_a_const_over_a_key_is_computed_at_the_instance() {
    let (program, funcs) = lowered_roots(HALVED_ON, &["halved_ten", "halved_twenty"]);
    assert_eq!(
        (gives(&program, funcs[0], 3), gives(&program, funcs[0], 30)),
        (3, 5)
    );
    assert_eq!(
        (gives(&program, funcs[1], 3), gives(&program, funcs[1], 30)),
        (3, 10)
    );
    // Each instance of `scan` holds the immediate its caller computed, and
    // nothing halves.
    let ops = ops_of(&program, "main_dscan");
    for immediate in [5, 10] {
        assert!(
            ops.iter()
                .any(|op| matches!(op, Op::ConstI64(found) if *found == immediate)),
            "{}",
            print_program(&program)
        );
    }
    assert!(
        !ops.iter()
            .any(|op| matches!(op, Op::ShiftRight { .. } | Op::Call { .. })),
        "{}",
        print_program(&program)
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_call_through_a_key_is_a_direct_call() {
    let (program, _) = lowered_roots(KEYS, KEY_ROOTS);
    // `max` calls `ord.lt`, which `of_u64` names `lt_u64`: an instruction,
    // with no address and no indirect call.
    let ops = ops_of(&program, "std_dord_dmax");
    assert!(
        ops.iter().any(|op| matches!(op, Op::Less { .. })),
        "{}",
        print_program(&program)
    );
    assert!(
        !ops.iter()
            .any(|op| matches!(op, Op::CallCode { .. } | Op::ConstCode(_))),
        "{}",
        print_program(&program)
    );
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_top_level_constant_is_its_value_form_and_never_a_call() {
    let (program, _) = lowered_roots(KEYS, KEY_ROOTS);
    // No function is made for `limit` or `origin`: a mention is operands.
    assert!(
        !program
            .functions
            .iter()
            .any(|function| function.name.starts_with("main_dlimit")
                || function.name.starts_with("main_dorigin")),
        "{}",
        print_program(&program)
    );
    let ops = ops_of(&program, "main_dfirst");
    assert!(ops.iter().any(|op| matches!(op, Op::ConstI64(4096))));
    assert!(!ops.iter().any(|op| matches!(op, Op::Call { .. })));
}
