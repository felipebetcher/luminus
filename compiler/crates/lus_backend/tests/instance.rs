//! The instances of a program (`lang.md` 5): one for each type a `Type` or
//! family binder is called at, the caller's variables folded, and each
//! closure a function parameter is given; a definition that calls itself at
//! a larger type refused (LUS6004), and so is a lambda over a function value
//! passed inside a cycle (LUS6003); `main` checked for its type (LUS6005).
//!
//! The library and the examples are elaborated and checked as `lus check`
//! does. The definitions that recurse at a larger type are core terms written
//! by hand, since the library has none.

use std::collections::BTreeMap;
use std::path::Path;

use lus_backend::lower::erase::{Presence, Scope};
use lus_backend::lower::instance::{Instances, MAX_CHAIN, Printer, main_of};
use lus_backend::lower::{CaptureKey, ClosureKey, Instance, InstanceArg, LowerError};
use std::rc::Rc;

use lus_core::check::CheckInfo;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{GlobalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::ids::{Ix, Mark};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, Term, Unfold, Written};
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
        let at = Path::new(&std).join("..").join("main.lus");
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
#[ignore = "LATER: B2"]
fn a_definition_at_two_types_is_two_instances_and_at_one_type_one() {
    with_run(LIBRARY, None, |lib| {
        let new = lib.def("vec", "new");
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
            ok(instances.instance_of(lib.cx, lib.levels, &scope, new, &args, &[]))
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
            let made = ok(instances.instance_of(lib.cx, lib.levels, &scope, new, &args, &[]));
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

const CLOSURES: &str = "
apply = function (* f: function (* x: u64) -> u64, * x: u64) -> u64 {
    f(x);
};

same = function (* x: u64) -> u64 {
    x;
};

captured = function (* y: u64) -> u64 {
    apply(function (x) { y; }, 1);
};

named = function (* y: u64) -> u64 {
    apply(same, y);
};

closed = function (* y: u64) -> u64 {
    apply(function (x) { x; }, y);
};
";

/// The instance the first call of `apply` in the body of `caller` asks for.
fn call_of_apply(lib: &mut Lib, caller: GlobalId, apply: GlobalId) -> Instance {
    let arity = match lib.cx.signature().global(caller).map(|decl| decl.ty) {
        Some(ty) => match lib.cx.store().term(ty) {
            Some(Term::Pi(telescope, _, _)) => lib.cx.store().telescope_len(telescope),
            _ => 0,
        },
        None => 0,
    };
    let plain = Instance {
        global: caller,
        args: vec![InstanceArg::Plain; arity as usize],
    };
    let mut instances = ok(Instances::new(lib.cx));
    let (mut scope, _) = ok(Scope::of_instance(
        lib.cx,
        lib.levels,
        instances.keys(),
        &plain,
    ));
    let Some(body) = lib.cx.signature().global(caller).and_then(|decl| decl.body) else {
        panic!("no body");
    };
    let mut term = match lib.cx.store().term(body) {
        Some(Term::Lam(_, inner)) => inner,
        _ => body,
    };
    loop {
        match lib.cx.store().term(term) {
            Some(Term::Let(id)) => {
                let Some(data) = lib.cx.store().let_data(id) else {
                    panic!("a binding the store does not hold");
                };
                let ty = value_in(lib.cx, &scope, data.ty);
                let value = value_in(lib.cx, &scope, data.value);
                scope.define(ty, value, Presence::Leaves);
                term = data.body;
            }
            Some(Term::App(fun, args)) if lib.cx.store().term(fun) == Some(Term::Global(apply)) => {
                let terms = lib.cx.store().terms(args).to_vec();
                let values: Vec<Value> = terms
                    .iter()
                    .map(|arg| value_in(lib.cx, &scope, *arg))
                    .collect();
                // The body walk finds a lambda's captures: here, the lambda
                // of `captured` names `y`, the one parameter of the caller.
                let mut closures = Vec::new();
                for arg in &terms {
                    closures.push(match lib.cx.store().term(*arg) {
                        Some(Term::Lam(_, body)) => {
                            let names_y = lib.cx.store().term(body) == Some(Term::Var(Ix(1)));
                            let captured: Vec<(Lvl, Origin)> = if names_y {
                                vec![(Lvl(1), Origin(11))]
                            } else {
                                Vec::new()
                            };
                            Some(ok(instances.lambda_key(
                                lib.cx,
                                lib.levels,
                                &scope,
                                body,
                                Origin(10),
                                &captured,
                            )))
                        }
                        _ => None,
                    });
                }
                return ok(
                    instances.instance_of(lib.cx, lib.levels, &scope, apply, &values, &closures)
                );
            }
            other => panic!("no call of apply: {other:?}"),
        }
    }
}

/// The value of a term of the scope.
fn value_in(cx: &Cx, scope: &Scope, term: TermId) -> Value {
    match eval(cx, scope.env(), term) {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

#[test]
#[ignore = "LATER: B2"]
fn a_lambda_with_a_capture_is_its_own_closure_and_a_named_function_is_a_name() {
    with_run(
        &["std/prelude.lus", "std/machine.lus"],
        Some(CLOSURES),
        |lib| {
            let apply = lib.def("main", "apply");
            let captured = lib.def("main", "captured");
            let named = lib.def("main", "named");
            let closed_lambda = lib.def("main", "closed");
            let with_capture = call_of_apply(lib, captured, apply);
            match with_capture.args.as_slice() {
                [
                    InstanceArg::Closure(ClosureKey::Lambda { captures, .. }),
                    InstanceArg::Plain,
                ] => {
                    assert_eq!(captures.len(), 1);
                }
                other => panic!("{other:?}"),
            }
            let by_name = call_of_apply(lib, named, apply);
            assert_eq!(
                by_name.args,
                vec![InstanceArg::Closure(ClosureKey::Named), InstanceArg::Plain]
            );
            let no_capture = call_of_apply(lib, closed_lambda, apply);
            assert_eq!(
                no_capture.args,
                vec![InstanceArg::Closure(ClosureKey::Named), InstanceArg::Plain]
            );
        },
    );
}

#[test]
#[ignore = "LATER: B2"]
fn a_parameter_passed_on_keeps_the_closure_of_its_instance() {
    with_run(
        &["std/prelude.lus", "std/machine.lus"],
        Some(CLOSURES),
        |lib| {
            let apply = lib.def("main", "apply");
            let key = ClosureKey::Lambda {
                term: TermId::new(0),
                origin: Origin(9),
                captures: Vec::new(),
            };
            let instance = Instance {
                global: apply,
                args: vec![InstanceArg::Closure(key.clone()), InstanceArg::Plain],
            };
            let mut instances = ok(Instances::new(lib.cx));
            let (scope, _) = ok(Scope::of_instance(
                lib.cx,
                lib.levels,
                instances.keys(),
                &instance,
            ));
            // Level 0 is the placeholder, and `f` the first binder after it.
            assert_eq!(scope.closure(Lvl(1)), Some(&key));
            // `apply(f, x)` inside `apply` passes `f` on as it is.
            let values = [Value::var(Lvl(1)), Value::var(Lvl(2))];
            let again = ok(instances.instance_of(lib.cx, lib.levels, &scope, apply, &values, &[]));
            assert_eq!(again, instance);
        },
    );
}

// ---- main -------------------------------------------------------------------------

#[test]
#[ignore = "LATER: B2"]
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
        let size = lib.def("vec", "size");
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
    7;
};
";

#[test]
#[ignore = "LATER: B2"]
fn a_main_that_takes_no_world_is_refused() {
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
    let asked = ok(instances.instance_of(cx, levels, &scope, callee, &values, &[]));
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
    let first = ok(instances.instance_of(&mut cx, &mut levels, &scope, f, &[at_nat], &[]));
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
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &[at_nat], &[]));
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
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &[at_list], &[]));
    assert_eq!(
        instances.enter(&cx, PRINTER, first.clone(), Origin(1)),
        Ok(0)
    );
    let Some(lowering) = instances.next() else {
        panic!("no instance to lower");
    };
    ok(instances.push_stack(&lowering));
    let at_nat = closed(&cx, nat);
    let smaller = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &[at_nat], &[]));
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
        args: vec![InstanceArg::Closure(ClosureKey::Named)],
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
#[ignore = "LATER: B2"]
fn a_type_argument_that_names_a_variable_of_the_caller_is_folded() {
    with_run(LIBRARY, None, |lib| {
        let new = lib.def("vec", "new");
        let (scope, items, other) = scope_of_two_lists(lib);
        let mut instances = ok(Instances::new(lib.cx));
        let mut at = |lib: &mut Lib, ty: &Value| {
            let args = [ty.clone(), Value::var(Lvl(0)), Value::U64(16)];
            ok(instances.instance_of(lib.cx, lib.levels, &scope, new, &args, &[]))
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
#[ignore = "LATER: B2"]
fn a_family_binder_is_keyed_like_a_type_binder() {
    with_run(LIBRARY, None, |lib| {
        let cast = lib.def("prelude", "cast");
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
            ok(instances.instance_of(lib.cx, lib.levels, &scope, cast, &args, &[]))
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
    let first = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &args, &[]));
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
        ok(instances.instance_of(cx, &mut levels, &Scope::new(), f, &[value], &[]))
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

// ---- a lambda over a function value --------------------------------------------

#[test]
fn a_recursive_call_that_passes_a_lambda_over_a_function_value_is_refused() {
    // h(* k: function (* x: Nat) -> Nat) calls h(k).
    let mut r = Recursive::new();
    let nat = r.p.nat_ty;
    let x = r.p.b.binder(Mark::Many, "x", nat);
    let nat = r.p.nat_ty;
    let fun = r.p.b.pi(&[x], nat);
    let k = r.p.b.binder(Mark::Many, "k", fun);
    let nat = r.p.nat_ty;
    let ty = r.p.b.pi(&[k], nat);
    let h =
        r.p.b
            .declare_global("h", ty, None, Unfold::Transparent, GlobalKind::Def);
    let k_var = r.p.b.var(0);
    let call = r.p.call(h, &[k_var]);
    let nat = r.p.nat_ty;
    let x = r.p.b.binder(Mark::Many, "x", nat);
    let fun = r.p.b.pi(&[x], nat);
    let k = r.p.b.binder(Mark::Many, "k", fun);
    let body = r.p.b.lam(&[k], call);
    if let Err(error) = r.p.b.signature.set_global_body(h, body) {
        panic!("{error}");
    }
    let cx = r.p.b.take_cx();
    let mut instances = ok(Instances::new(&cx));
    let over = |captures| Instance {
        global: h,
        args: vec![InstanceArg::Closure(ClosureKey::Lambda {
            term: TermId::new(0),
            origin: Origin(3),
            captures,
        })],
    };
    let over_function = over(vec![CaptureKey::Closure {
        key: ClosureKey::Named,
        origin: Origin(4),
    }]);
    // From outside the cycle it is an instance like any other.
    assert_eq!(
        instances.enter(&cx, PRINTER, over_function.clone(), Origin(1)),
        Ok(0)
    );
    ok(instances.push_stack(&over_function));
    // A lambda that captures no function value may be passed inside.
    assert_eq!(
        instances.enter(&cx, PRINTER, over(Vec::new()), Origin(2)),
        Ok(1)
    );
    // One that captures a function value may not.
    assert_eq!(
        instances.enter(&cx, PRINTER, over_function.clone(), Origin(8)),
        Err(LowerError::LambdaOverAFunctionValue {
            call: Origin(8),
            lambda: Origin(3),
            captured: Origin(4),
        })
    );
    instances.pop_stack();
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
        let made = ok(instances.instance_of(&mut cx, &mut levels, &Scope::new(), f, &[value], &[]));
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

const OWN_WORLD: &str = "
axiom World: Type;

main = function (1 world: World) -> World {
    world;
};
";

#[test]
#[ignore = "LATER: B2"]
fn a_main_over_a_world_of_its_own_is_refused() {
    with_run(
        &["std/prelude.lus", "std/machine.lus", "std/effects.lus"],
        Some(OWN_WORLD),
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
