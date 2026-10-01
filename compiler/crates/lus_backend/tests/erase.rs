//! Erasure as a judgment, asked of the real library: which binders, bindings,
//! loop states and fields exist at runtime, and what kind of `match` each
//! `match` is (`lang.md` 1.2, 1.3 and 5).
//!
//! The library and the examples are elaborated and checked as `lus check`
//! does, from the disk, with one more file in memory when a test needs a
//! program of its own.

use std::collections::BTreeMap;

use lus_backend::lower::erase::{
    Callee, ERASED_MATCH, ERASED_READ, MatchKind, Presence, Scope, binder_exists, binder_presence,
    call_presences, ctor_fields, erased_scrutinee, global_exists, let_presence, mark_of,
    match_kind, presence, runtime_position_check,
};
use lus_backend::lower::instance::Instances;
use lus_backend::lower::types::TypeKeys;
use lus_backend::lower::{Instance, InstanceArg, LowerError};
use lus_core::check::CheckInfo;
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{Class, CtorId, GlobalId, LetId, Lvl, Mark, Name, Origin, TermId};
use lus_core::ids::{FixId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, FixKind, PiClass, SortClass, Term, Unfold, Written};
use lus_core::testing::Prelude;
use lus_core::value::{Closure, Value};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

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
    fn text(&self, name: Name) -> String {
        self.texts
            .get(&name)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    }

    fn def(&self, module: &str, name: &str) -> GlobalId {
        match self.defs.get(&(module.to_string(), name.to_string())) {
            Some(id) => *id,
            None => panic!(
                "no definition {module}.{name} among {:?}",
                self.defs
                    .keys()
                    .filter(|(_, at)| at == name)
                    .collect::<Vec<_>>()
            ),
        }
    }

    fn global(&self, name: &str) -> GlobalId {
        let signature = self.cx.signature();
        (0..signature.global_count())
            .map(GlobalId::new)
            .find(|id| {
                signature
                    .global(*id)
                    .is_some_and(|decl| self.text(decl.name) == name)
            })
            .unwrap_or_else(|| panic!("no global {name}"))
    }

    fn type_con(&self, name: &str) -> TypeConId {
        let signature = self.cx.signature();
        (0..signature.type_con_count())
            .map(TypeConId::new)
            .find(|id| {
                signature
                    .type_con(*id)
                    .is_some_and(|decl| self.text(decl.name) == name)
            })
            .unwrap_or_else(|| panic!("no type {name}"))
    }

    fn ctor(&self, name: &str) -> CtorId {
        let signature = self.cx.signature();
        (0..signature.ctor_count())
            .map(CtorId::new)
            .find(|id| {
                signature
                    .ctor(*id)
                    .is_some_and(|decl| self.text(decl.name) == name)
            })
            .unwrap_or_else(|| panic!("no constructor {name}"))
    }

    fn add(&mut self, term: Term) -> TermId {
        self.cx.store_mut().add(term, Origin::CHECKER)
    }

    fn app(&mut self, fun: Term, args: &[TermId]) -> TermId {
        let fun = self.add(fun);
        let args = self.cx.store_mut().add_terms(args);
        self.add(Term::App(fun, args))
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
            for index in 0..signature.ctor_count() {
                if let Some(decl) = signature.ctor(CtorId::new(index)) {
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

/// Every file of the library and every example.
const EVERYTHING: &[&str] = &[
    "std/prelude.lus",
    "std/machine.lus",
    "std/memory.lus",
    "std/effects.lus",
    "std/vec.lus",
    "std/chain.lus",
    "std/ord.lus",
    "examples/hello.lus",
    "examples/binary_search.lus",
];

/// A scope of `count` variables of unknown class, each of type bare `Type`.
fn variables(levels: &mut LevelGraph, count: u32) -> Scope {
    let mut scope = Scope::new();
    for _ in 0..count {
        let sort = Value::Sort(levels.fresh(), SortClass::Any);
        scope.bind(sort, Mark::Erased, Presence::Erased);
    }
    scope
}

/// The instance of a global that fixes nothing: every binder a variable.
fn plain(cx: &Cx, global: GlobalId) -> Instance {
    let arity = cx
        .signature()
        .global(global)
        .and_then(|decl| match cx.store().term(decl.ty) {
            Some(Term::Pi(telescope, _, _)) => Some(cx.store().telescope_len(telescope)),
            _ => None,
        })
        .unwrap_or(0);
    Instance {
        global,
        args: vec![InstanceArg::Plain; arity as usize],
    }
}

/// The scope of the body of a global's plain instance, and the body under
/// its parameters.
fn open_body(lib: &mut Lib, global: GlobalId) -> (Scope, TermId) {
    let instance = plain(lib.cx, global);
    let keys = TypeKeys::new();
    let (scope, _) = match Scope::of_instance(lib.cx, lib.levels, &keys, &instance) {
        Ok(opened) => opened,
        Err(error) => panic!("the scope of a body: {error:?}"),
    };
    let Some(body) = lib.cx.signature().global(global).and_then(|decl| decl.body) else {
        panic!("a global with no body");
    };
    let inner = match lib.cx.store().term(body) {
        Some(Term::Lam(_, inner)) => inner,
        _ => body,
    };
    (scope, inner)
}

// ---- a walk down a body --------------------------------------------------------

/// What a walk down a body found.
#[derive(Default)]
struct Found {
    /// Each `match`: the type it names, and its kind.
    matches: Vec<(Option<TypeConId>, Result<MatchKind, LowerError>)>,
    /// Each `Let`: its id, its mark and what it is at runtime.
    lets: Vec<(LetId, Mark, Presence)>,
    /// Each state of each loop: the loop, its place, its forced type and
    /// what it is at runtime.
    states: Vec<(FixId, usize, Value, Presence)>,
    /// Each branch entered: its constructor and what each of its fields is
    /// at runtime.
    branches: Vec<(Option<CtorId>, Vec<Option<Presence>>)>,
    /// Every error a judgment gave on the way.
    errors: Vec<LowerError>,
}

/// Walks a body in its scope as the lowering walks one, asking each judgment
/// where the lowering would ask it.
fn walk(lib: &mut Lib, scope: &mut Scope, term: TermId, found: &mut Found) {
    let Some(node) = lib.cx.store().term(term) else {
        panic!("a term the store does not hold");
    };
    match node {
        Term::Let(id) => {
            let Some(data) = lib.cx.store().let_data(id) else {
                panic!("a binding the store does not hold");
            };
            walk(lib, scope, data.value, found);
            let ty = value_in(lib, scope, data.ty);
            let value = value_in(lib, scope, data.value);
            let presence = let_presence(lib.cx, lib.levels, &lib.info, scope, id, &ty);
            if let Err(error) = &presence {
                found.errors.push(error.clone());
            }
            let (class, presence) = presence.unwrap_or((Class::Zero, Presence::Erased));
            found.lets.push((id, mark_of(class), presence));
            let len = scope.len();
            scope.define(ty, value, presence);
            walk(lib, scope, data.body, found);
            scope.truncate(len);
        }
        Term::Match(id) => {
            let Some(data) = lib.cx.store().match_data(id) else {
                panic!("a match the store does not hold");
            };
            let kind = match_kind(lib.cx, lib.levels, scope, &data);
            if let Err(error) = &kind {
                found.errors.push(error.clone());
            }
            found.matches.push((data.type_con, kind));
            let branches = lib.cx.store().branches(data.branches).to_vec();
            for branch in branches {
                let entered = match scope.enter_branch(lib.cx, lib.levels, &data, &branch) {
                    Ok(entered) => entered,
                    Err(error) => {
                        found.errors.push(error);
                        continue;
                    }
                };
                let fields = entered
                    .fields
                    .iter()
                    .map(|(level, _)| scope.presence(*level))
                    .collect();
                found.branches.push((branch.ctor, fields));
                walk(lib, scope, branch.body, found);
                scope.leave_branch(lib.cx, entered);
            }
            if let Some(default) = data.default {
                walk(lib, scope, default, found);
            }
        }
        Term::App(fun, args) => {
            walk(lib, scope, fun, found);
            for arg in lib.cx.store().terms(args).to_vec() {
                walk(lib, scope, arg, found);
            }
        }
        Term::Tuple(_, fields) => {
            for field in lib.cx.store().terms(fields).to_vec() {
                walk(lib, scope, field, found);
            }
        }
        Term::Proj(base, _, _) => walk(lib, scope, base, found),
        Term::Fix(id) => {
            let Some(data) = lib.cx.store().fix_data(id) else {
                panic!("a loop the store does not hold");
            };
            let len = scope.len();
            let binders = lib
                .cx
                .store()
                .telescope(data.telescope)
                .map(<[Binder]>::to_vec)
                .unwrap_or_default();
            let fix_env = scope.env().clone();
            for (place, binder) in binders.iter().enumerate() {
                let ty = value_in(lib, scope, binder.ty);
                let presence = binder_presence(lib.cx, lib.levels, scope, binder);
                let presence = match presence {
                    Ok(presence) => presence,
                    Err(error) => panic!("a state of a loop: {error:?}"),
                };
                if data.kind == FixKind::Loop {
                    let forced = force(lib.cx, ty.clone()).unwrap_or(ty.clone());
                    found.states.push((id, place, forced, presence));
                }
                scope.bind(ty, Mark::Many, presence);
            }
            let itself = Value::Pi(
                Closure {
                    env: fix_env,
                    telescope: data.telescope,
                    body: data.result,
                },
                PiClass::Computed,
            );
            scope.bind(itself, Mark::Many, Presence::Leaves);
            walk(lib, scope, data.body, found);
            scope.truncate(len);
        }
        _ => {}
    }
}

/// The value of a term of the scope.
fn value_in(lib: &Lib, scope: &Scope, term: TermId) -> Value {
    match eval(lib.cx, scope.env(), term) {
        Ok(value) => value,
        Err(error) => panic!("the value of a term: {error}"),
    }
}

/// Walks the body of one definition of a module.
fn found_in(lib: &mut Lib, module: &str, name: &str) -> Found {
    let global = lib.def(module, name);
    let (mut scope, body) = open_body(lib, global);
    let mut found = Found::default();
    walk(lib, &mut scope, body, &mut found);
    found
}

// ---- the tests -----------------------------------------------------------------

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn every_binder_of_every_signature_has_an_answer() {
    with_run(EVERYTHING, None, |lib| {
        let keys = TypeKeys::new();
        let mut asked = 0usize;
        for index in 0..lib.cx.signature().global_count() {
            let global = GlobalId::new(index);
            let instance = plain(lib.cx, global);
            asked += instance.args.len();
            if let Err(error) = Scope::of_instance(lib.cx, lib.levels, &keys, &instance) {
                panic!("global {index}: {error:?}");
            }
        }
        for index in 0..lib.cx.signature().ctor_count() {
            let ctor = CtorId::new(index);
            let Some(decl) = lib.cx.signature().ctor(ctor).copied() else {
                continue;
            };
            let Some(type_con) = lib.cx.signature().type_con(decl.type_con) else {
                continue;
            };
            let arity = lib.cx.store().telescope_len(type_con.params);
            let params: Vec<Value> = (0..arity).map(|at| Value::var(Lvl(at))).collect();
            let scope = variables(lib.levels, arity);
            if let Err(error) = ctor_fields(lib.cx, lib.levels, scope.locals(), ctor, &params) {
                panic!("constructor {index}: {error:?}");
            }
        }
        assert!(asked > 100, "only {asked} binders");
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn tokens_proofs_and_permissions_do_not_exist_and_data_does() {
    with_run(EVERYTHING, None, |lib| {
        let u64_ty = Term::Global(lib.global("u64"));
        let u64_term = lib.add(u64_ty);
        let world = lib.add(Term::Global(lib.global("World")));
        let heap = lib.add(Term::Global(lib.global("Heap")));
        let one = lib.add(Term::U64(1));
        let eq = lib.app(Term::TypeCon(lib.type_con("Eq")), &[u64_term, one, one]);
        let nat = lib.add(Term::TypeCon(lib.type_con("Nat")));
        let lt = lib.add(Term::Global(lib.global("Lt")));
        let zero = lib.add(Term::Ctor(lib.ctor("zero")));
        let acc = lib.app(Term::TypeCon(lib.type_con("Acc")), &[nat, lt, zero]);
        let null = lib.app(Term::Global(lib.global("null")), &[u64_term]);
        let uninit = lib.app(Term::Ctor(lib.ctor("uninit")), &[u64_term]);
        let whole = lib.add(Term::Ctor(lib.ctor("whole")));
        let perm = lib.app(
            Term::Global(lib.global("CellPerm")),
            &[u64_term, null, uninit, whole],
        );
        let ptr = lib.app(Term::Global(lib.global("Ptr")), &[u64_term]);
        let nil = lib.app(Term::Ctor(lib.ctor("nil")), &[u64_term]);
        let vec = lib.app(Term::TypeCon(lib.type_con("Vec")), &[u64_term, nil]);
        let scope = Scope::new();
        let mut exists = |ty: TermId, mark: Mark| {
            let binder = Binder::new(Name(0), ty, Written::from_mark(mark), false);
            match binder_exists(lib.cx, lib.levels, &scope, &binder) {
                Ok(answer) => answer,
                Err(error) => panic!("{error:?}"),
            }
        };
        for mark in [Mark::One, Mark::Many] {
            for none in [world, heap, eq, acc, perm] {
                assert!(!exists(none, mark), "{none:?} at {mark:?}");
            }
            for some in [u64_term, ptr, vec] {
                assert!(exists(some, mark), "{some:?} at {mark:?}");
            }
        }
        for erased in [u64_term, ptr, vec, world] {
            assert!(!exists(erased, Mark::Erased));
        }
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_token_is_named_at_runtime_and_holds_nothing() {
    with_run(EVERYTHING, None, |lib| {
        let world = Value::Rigid(
            lus_core::value::Head::Global(lib.global("World")),
            Vec::new(),
        );
        let u64_value = Value::Rigid(lus_core::value::Head::Global(lib.global("u64")), Vec::new());
        let answer = |lib: &mut Lib, written, ty: &Value| {
            let none = Scope::new();
            presence(lib.cx, lib.levels, none.locals(), &[], written, ty)
                .map_or(Presence::Erased, |(_, presence)| presence)
        };
        assert_eq!(answer(lib, Written::None, &world), Presence::Empty);
        assert_eq!(answer(lib, Written::Ghost, &world), Presence::Erased);
        assert_eq!(answer(lib, Written::None, &u64_value), Presence::Leaves);
        assert_eq!(answer(lib, Written::Ghost, &u64_value), Presence::Erased);
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_type_binder_does_not_exist() {
    with_run(EVERYTHING, None, |lib| {
        let level = lib.levels.fresh();
        let sort = lib.add(Term::Sort(level, SortClass::Any));
        let scope = Scope::new();
        for mark in [Mark::Erased, Mark::One, Mark::Many] {
            let binder = Binder::new(Name(0), sort, Written::from_mark(mark), false);
            let answer = binder_presence(lib.cx, lib.levels, &scope, &binder);
            assert_eq!(answer, Ok(Presence::Erased));
        }
        // Level 0 is the placeholder of the instance. The `T` of `vec.new`
        // is a `Type` binder; the `heap` a token; the `cap` a number.
        let new = lib.def("std.vec", "new");
        let (scope, _) = open_body(lib, new);
        assert_eq!(scope.presence(Lvl(0)), Some(Presence::Erased));
        assert_eq!(scope.presence(Lvl(1)), Some(Presence::Erased));
        assert_eq!(scope.presence(Lvl(2)), Some(Presence::Empty));
        assert_eq!(scope.presence(Lvl(3)), Some(Presence::Leaves));
        use Presence::{Empty, Erased, Leaves};
        assert_eq!(scope.binder_presences(), vec![Erased, Empty, Leaves]);
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn the_signatures_of_the_library_say_what_runs() {
    with_run(EVERYTHING, None, |lib| {
        let presences = |lib: &mut Lib, global: GlobalId| {
            let (scope, _) = open_body_or_signature(lib, global);
            scope
                .binder_presences()
                .into_iter()
                .map(Some)
                .collect::<Vec<_>>()
        };
        use Presence::{Empty, Erased, Leaves};
        // puts(1 world: World, * text: Str)
        let puts = lib.global("puts");
        assert_eq!(presences(lib, puts), vec![Some(Empty), Some(Leaves)]);
        // size(T: Type, items: List(T), 1 vector: Vec(T, items))
        let size = lib.def("std.vec", "size");
        assert_eq!(
            presences(lib, size),
            vec![Some(Erased), Some(Erased), Some(Leaves)]
        );
        // write(T, * ptr: Ptr(T), 1 perm: CellPerm(..), 1 value: T): at the
        // plain instance `T` is a variable, which is taken to have a size.
        let write = lib.global("write");
        assert_eq!(
            presences(lib, write),
            vec![Some(Erased), Some(Leaves), Some(Empty), Some(Leaves)]
        );
    });
}

/// The scope a global's signature opens, with or without a body.
fn open_body_or_signature(lib: &mut Lib, global: GlobalId) -> (Scope, Value) {
    let instance = plain(lib.cx, global);
    let keys = TypeKeys::new();
    match Scope::of_instance(lib.cx, lib.levels, &keys, &instance) {
        Ok(opened) => opened,
        Err(error) => panic!("{error:?}"),
    }
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_definition_exists_unless_it_is_erased_and_a_declaration_when_it_makes_code_or_data() {
    with_run(EVERYTHING, None, |lib| {
        let puts = lib.global("puts");
        let open_heap = lib.global("open_heap");
        let heap = lib.global("heap");
        let new = lib.def("std.vec", "new");
        let trans = lib.def("std.prelude", "trans");
        let sym = lib.def("std.prelude", "sym");
        let exists =
            |lib: &mut Lib, id: GlobalId| match global_exists(lib.cx, lib.levels, &lib.info, id) {
                Ok(answer) => answer,
                Err(error) => panic!("{error:?}"),
            };
        assert!(exists(lib, puts));
        assert!(!exists(lib, open_heap));
        assert!(!exists(lib, heap));
        assert!(exists(lib, new));
        // `sym` passes in runtime mode, so it stays a definition that runs;
        // `trans` uses an erased name at runtime and is erased (`lang.md` 1.2).
        assert!(exists(lib, sym));
        assert!(!exists(lib, trans));
        let past = GlobalId::new(lib.cx.signature().global_count());
        assert!(!exists(lib, past));
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn the_fuel_of_a_loop_does_not_exist_and_a_number_does() {
    with_run(EVERYTHING, None, |lib| {
        let found = found_in(lib, "binary_search", "binary_search");
        let acc = lib.type_con("Acc");
        let u64_global = lib.global("u64");
        let vec = lib.type_con("Vec");
        assert!(!found.states.is_empty(), "no loop was found");
        let mut seen = (false, false, false);
        for (_, _, ty, presence) in &found.states {
            match ty {
                Value::TypeCon(id, _) if *id == acc => {
                    assert_eq!(*presence, Presence::Erased);
                    seen.0 = true;
                }
                Value::Rigid(lus_core::value::Head::Global(id), _) if *id == u64_global => {
                    assert_eq!(*presence, Presence::Leaves);
                    seen.1 = true;
                }
                Value::TypeCon(id, _) if *id == vec => {
                    assert_eq!(*presence, Presence::Leaves);
                    seen.2 = true;
                }
                _ => {}
            }
        }
        assert_eq!(seen, (true, true, true));
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn a_binding_marked_erased_does_not_exist() {
    with_run(EVERYTHING, None, |lib| {
        let found = found_in(lib, "binary_search", "binary_search");
        let erased = found
            .lets
            .iter()
            .filter(|(_, mark, _)| *mark == Mark::Erased)
            .count();
        assert!(erased > 0, "no erased binding");
        for (id, mark, presence) in &found.lets {
            if *mark == Mark::Erased {
                assert_eq!(*presence, Presence::Erased, "binding {id:?}");
            }
        }
        assert!(
            found
                .lets
                .iter()
                .any(|(_, _, presence)| *presence == Presence::Leaves),
            "no binding exists"
        );
    });
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn the_matches_of_pop_are_a_switch_nothing_and_one_of() {
    with_run(EVERYTHING, None, |lib| {
        let found = found_in(lib, "std.chain", "pop");
        // `pop` matches only on types its module sees, so a name tells the
        // type: `Holds` is the one of `std.chain`, not the one of an example.
        let name_of = |lib: &Lib, id: TypeConId| {
            lib.cx
                .signature()
                .type_con(id)
                .map_or_else(|| "_".to_string(), |decl| lib.text(decl.name))
        };
        let named: Vec<(String, Result<MatchKind, LowerError>)> = found
            .matches
            .iter()
            .map(|(type_con, kind)| {
                let name = type_con.map_or_else(String::new, |id| name_of(lib, id));
                (name, kind.clone())
            })
            .collect();
        let kind_of = |wanted: &str| {
            named
                .iter()
                .filter(|(name, _)| name == wanted)
                .map(|(_, kind)| kind.clone())
                .collect::<Vec<_>>()
        };
        // `head` is an `Option` of a `Ptr`, one word with a tag to test.
        assert_eq!(kind_of("Option"), vec![Ok(MatchKind::Switch)]);
        // `Stack` has one constructor: taking it apart is no instruction. A
        // `Node` is read field by field, with no match.
        assert_eq!(kind_of("Stack"), vec![Ok(MatchKind::OneBranch)]);
        assert!(kind_of("Node").is_empty());
        // `Holds` is erased: on the `.None` path no constructor fits, and
        // after `.Some` only `.Cons` does.
        let holds = kind_of("Holds");
        assert_eq!(holds.len(), 2, "{holds:?}");
        assert!(holds.contains(&Ok(MatchKind::Refuted)), "{holds:?}");
        let one_of: Vec<String> =
            holds
                .iter()
                .filter_map(|kind| match kind {
                    Ok(MatchKind::OneOf(ctor)) => lib.cx.signature().ctor(*ctor).map(|decl| {
                        format!("{}.{}", name_of(lib, decl.type_con), lib.text(decl.name))
                    }),
                    _ => None,
                })
                .collect();
        assert_eq!(one_of, vec!["Holds.Cons".to_string()], "{holds:?}");
        let tuples = kind_of("");
        assert!(tuples.iter().all(|kind| *kind == Ok(MatchKind::OneBranch)));
        for (type_con, kind) in &found.matches {
            assert!(kind.is_ok(), "{type_con:?}: {kind:?}");
        }
    });
}

const REFUTED: &str = "
stop = function (e: Empty) -> u64 {
    match e { }
};
";

#[test]
fn a_match_with_no_branch_is_refuted() {
    with_run(
        &["std/prelude.lus", "std/machine.lus"],
        Some(REFUTED),
        |lib| {
            let found = found_in(lib, "main", "stop");
            let empty = lib.type_con("Empty");
            let kinds: Vec<_> = found
                .matches
                .iter()
                .filter(|(type_con, _)| *type_con == Some(empty))
                .map(|(_, kind)| kind.clone())
                .collect();
            assert_eq!(kinds, vec![Ok(MatchKind::Refuted)]);
        },
    );
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn the_fields_of_a_record_follow_their_marks_and_sizes() {
    with_run(EVERYTHING, None, |lib| {
        // vec(* base: Ptr(T), * len: u64, * cap: u64, len_ok, cap_ok,
        //     1 block: Block(..), 1 perm: ArrayPerm(..)) at T := u64.
        let vec_ctor = lib.ctor("vec");
        let u64_value = Value::Rigid(lus_core::value::Head::Global(lib.global("u64")), Vec::new());
        let items = Value::var(Lvl(0));
        let scope = variables(lib.levels, 1);
        let fields = ctor_fields(
            lib.cx,
            lib.levels,
            scope.locals(),
            vec_ctor,
            &[u64_value, items],
        );
        use Presence::{Empty, Erased, Leaves};
        assert_eq!(
            fields,
            Ok(vec![Leaves, Leaves, Leaves, Erased, Erased, Empty, Empty])
        );
    });
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn every_runtime_body_of_the_library_and_the_examples_is_judged() {
    with_run(EVERYTHING, None, |lib| {
        let defs: Vec<((String, String), GlobalId)> = lib
            .defs
            .iter()
            .map(|(key, id)| (key.clone(), *id))
            .collect();
        let mut walked = 0usize;
        let mut matches = 0usize;
        for ((module, name), global) in defs {
            let has_body = lib
                .cx
                .signature()
                .global(global)
                .is_some_and(|decl| decl.body.is_some());
            let runs = global_exists(lib.cx, lib.levels, &lib.info, global);
            if !has_body || runs != Ok(true) {
                continue;
            }
            let found = found_in(lib, &module, &name);
            walked += 1;
            matches += found.matches.len();
            assert!(
                found.errors.is_empty(),
                "{module}.{name}: {:?}",
                found.errors
            );
        }
        assert!(walked > 20, "only {walked} bodies");
        assert!(matches > 20, "only {matches} matches");
    });
}

const BRANCH_FIELD: &str = "
T = * type (n: Nat) {
    A(p: Nat): Self(p),
    B: Self(.Zero),
};

W = * type (x: T(.Zero)) {
    Wrap(t: T(.Zero)): Self(t),
};

get = function (v: W(.B)) -> T(.Zero) {
    match v {
        .Wrap(t) { t }
    }
};
";

#[test]
fn a_field_of_a_branch_is_asked_above_every_field() {
    with_run(
        &["std/prelude.lus", "std/machine.lus"],
        Some(BRANCH_FIELD),
        |lib| {
            let found = found_in(lib, "main", "get");
            assert!(found.errors.is_empty(), "{:?}", found.errors);
            let w = lib.ctor("Wrap");
            let fields: Vec<_> = found
                .branches
                .iter()
                .filter(|(ctor, _)| *ctor == Some(w))
                .map(|(_, fields)| fields.clone())
                .collect();
            // `T` has a tag: `a` and `b` both fit `T(zero)`.
            assert_eq!(fields, vec![vec![Some(Presence::Leaves)]]);
        },
    );
}

const FAMILY: &str = "
fam = function (F: function (x: u64) -> Type, n: u64) -> u64 {
    n
};
";

#[test]
fn a_binder_of_a_family_type_does_not_exist() {
    with_run(
        &["std/prelude.lus", "std/machine.lus"],
        Some(FAMILY),
        |lib| {
            let fam = lib.def("main", "fam");
            let (scope, _) = open_body_or_signature(lib, fam);
            use Presence::{Erased, Leaves};
            assert_eq!(scope.binder_presences(), vec![Erased, Leaves]);
            // `cast`'s `Family` is a family of types, and is erased too.
            let cast = lib.def("std.prelude", "cast");
            let (scope, _) = open_body_or_signature(lib, cast);
            assert_eq!(
                scope.binder_presences(),
                vec![Erased, Erased, Erased, Erased, Leaves, Erased]
            );
        },
    );
}

#[test]
#[ignore = "waits for lends (lang.md 2.10)"]
fn the_binders_of_a_callee_say_which_arguments_are_lowered() {
    with_run(EVERYTHING, None, |lib| {
        use Presence::{Empty, Erased, Leaves};
        let keys = TypeKeys::new();
        // puts(1 world: World, * text: Str), as an instance of a global.
        let puts = lib.global("puts");
        let instance = plain(lib.cx, puts);
        let callee = Callee::Instance {
            keys: &keys,
            instance: &instance,
        };
        assert_eq!(
            call_presences(lib.cx, lib.levels, &callee),
            Ok(vec![Empty, Leaves])
        );
        // The same, through a value of its function type.
        let ty = lib.cx.signature().global(puts).map(|decl| decl.ty);
        let Some(ty) = ty else {
            panic!("puts has no type");
        };
        let value = force(lib.cx, value_in(lib, &Scope::new(), ty)).unwrap_or(Value::U64(0));
        let Value::Pi(pi, _) = value else {
            panic!("puts is no function");
        };
        let scope = variables(lib.levels, 3);
        let callee = Callee::Function {
            pi: &pi,
            locals: scope.locals(),
        };
        assert_eq!(
            call_presences(lib.cx, lib.levels, &callee),
            Ok(vec![Empty, Leaves])
        );
        // size(T: Type, items: List(T), 1 vector: Vec(T, items)).
        let size = lib.def("std.vec", "size");
        let instance = plain(lib.cx, size);
        let callee = Callee::Instance {
            keys: &keys,
            instance: &instance,
        };
        assert_eq!(
            call_presences(lib.cx, lib.levels, &callee),
            Ok(vec![Erased, Erased, Leaves])
        );
    });
}

// ---- presence by class, on core terms from nothing ------------------------------

/// The fixture of the core's tests, with a `u64` of class `*` that has a
/// size and a token `World` of class `1` that has none.
fn by_class() -> (Prelude, TermId, TermId) {
    let mut p = Prelude::new(true);
    let many = p.b.sort_of(SortClass::Many);
    let word =
        p.b.declare_global("u64", many, None, Unfold::Opaque, GlobalKind::Extern);
    p.b.signature.builtins_mut().u64_type = Some(word);
    let one = p.b.sort_of(SortClass::One);
    let world = p.b.declare("World", one);
    let word = p.b.global(word);
    let world = p.b.global(world);
    (p, word, world)
}

#[test]
fn a_binder_is_present_by_the_class_of_its_type() {
    let (mut p, word, world) = by_class();
    let nat = p.nat_ty;
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx();
    let scope = Scope::new();
    let mut ask = |written, term: TermId| {
        let ty = match eval(&cx, scope.env(), term) {
            Ok(ty) => ty,
            Err(error) => panic!("{error}"),
        };
        match presence(&mut cx, &mut levels, scope.locals(), &[], written, &ty) {
            Ok(found) => found,
            Err(error) => panic!("{error:?}"),
        }
    };
    // `Nat` holds nothing at runtime: its class is `0`, written or not.
    assert_eq!(ask(Written::None, nat), (Class::Zero, Presence::Erased));
    assert_eq!(ask(Written::None, word), (Class::Many, Presence::Leaves));
    assert_eq!(ask(Written::Once, word), (Class::One, Presence::Leaves));
    assert_eq!(ask(Written::Ghost, word), (Class::Zero, Presence::Erased));
    // A token is named at runtime and holds nothing (`lang.md` 3.3).
    assert_eq!(ask(Written::None, world), (Class::One, Presence::Empty));
}

#[test]
fn a_binder_of_a_type_variable_is_present_by_the_class_of_the_instance() {
    // same = function (T: Type, x: T) -> T { x }: `x` is erased at `Nat`,
    // whose class is `0`, and has leaves at `u64` (`lang.md` 5).
    let (mut p, word, _) = by_class();
    let nat = p.nat_ty;
    let sort = p.b.sort();
    let t = p.b.erased("T", sort);
    let t_var = p.b.var(0);
    let x = p.b.written(Written::None, "x", t_var);
    let result = p.b.var(1);
    let ty = p.b.pi(&[t, x], result);
    let sort = p.b.sort();
    let t = p.b.erased("T", sort);
    let t_var = p.b.var(0);
    let x = p.b.written(Written::None, "x", t_var);
    let body = p.b.var(0);
    let body = p.b.lam(&[t, x], body);
    let same = p.b.define("same", ty, body);
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx();
    let mut keys = TypeKeys::new();
    let at = |cx: &mut Cx, levels: &mut LevelGraph, keys: &mut TypeKeys, term: TermId| {
        let value = match eval(cx, Scope::new().env(), term) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        };
        let key = match keys.key(cx, levels, Lvl(0), &value) {
            Ok(key) => key,
            Err(error) => panic!("{error}"),
        };
        let instance = Instance {
            global: same,
            args: vec![InstanceArg::Type(key), InstanceArg::Plain],
        };
        match Scope::of_instance(cx, levels, keys, &instance) {
            Ok((scope, _)) => scope.binder_presences(),
            Err(error) => panic!("{error:?}"),
        }
    };
    assert_eq!(
        at(&mut cx, &mut levels, &mut keys, nat),
        vec![Presence::Erased, Presence::Erased]
    );
    assert_eq!(
        at(&mut cx, &mut levels, &mut keys, word),
        vec![Presence::Erased, Presence::Leaves]
    );
}

#[test]
fn a_declaration_exists_when_it_makes_code_or_data() {
    // `lang.md` 2.2 and 5: a symbol, a function type not of class `0`, and a
    // data symbol, a value of class `*` with a size, exist; a `0 function`, a
    // declared type, a token and a ghost constant do not.
    let (mut p, word, world) = by_class();
    let x = p.b.written(Written::None, "x", word);
    let code_ty = p.b.pi(&[x], word);
    let code =
        p.b.declare_global("code", code_ty, None, Unfold::Opaque, GlobalKind::Extern);
    let x = p.b.written(Written::None, "x", word);
    let ghost_ty = p.b.pi_of(&[x], word, PiClass::Zero);
    let ghost_fn = p.b.declare_global(
        "ghost_fn",
        ghost_ty,
        None,
        Unfold::Opaque,
        GlobalKind::Extern,
    );
    let counter =
        p.b.declare_global("counter", word, None, Unfold::Opaque, GlobalKind::Extern);
    let token =
        p.b.declare_global("token", world, None, Unfold::Opaque, GlobalKind::Extern);
    let nat = p.nat_ty;
    let ghost =
        p.b.declare_global("ghost", nat, None, Unfold::Opaque, GlobalKind::Extern);
    let body = p.b.u64_lit(1);
    let one = p.b.define("one", word, body);
    let body = p.b.u64_lit(2);
    let two = p.b.define("two", word, body);
    let u64_type = p.b.signature.builtins().u64_type.expect("u64");
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx();
    let mut erased = vec![lus_core::check::Kind::Runs; two.index() as usize + 1];
    erased[two.index() as usize] = lus_core::check::Kind::Erased;
    let info = CheckInfo {
        erased,
        ..CheckInfo::default()
    };
    let mut exists = |id: GlobalId| match global_exists(&mut cx, &mut levels, &info, id) {
        Ok(answer) => answer,
        Err(error) => panic!("{error:?}"),
    };
    assert!(exists(code));
    assert!(exists(counter));
    assert!(exists(one));
    assert!(!exists(ghost_fn));
    assert!(!exists(token));
    assert!(!exists(ghost));
    assert!(!exists(u64_type));
    assert!(!exists(two));
    assert!(!exists(GlobalId::new(9999)));
}

#[test]
fn an_unknown_or_an_erased_variable_is_refused_in_a_runtime_position() {
    let (mut p, word, _) = by_class();
    let erased = p.b.var(2);
    let empty = p.b.var(1);
    let leaves = p.b.var(0);
    let past = p.b.var(3);
    let meta = p.b.meta(0);
    let number = p.b.u64_lit(3);
    let cx = p.b.take_cx();
    let u64_value = match eval(&cx, Scope::new().env(), word) {
        Ok(value) => value,
        Err(error) => panic!("{error}"),
    };
    let mut scope = Scope::new();
    scope.bind(u64_value.clone(), Mark::Erased, Presence::Erased);
    scope.bind(u64_value.clone(), Mark::One, Presence::Empty);
    scope.bind(u64_value, Mark::Many, Presence::Leaves);
    let internal =
        |result: Result<(), LowerError>| matches!(result, Err(LowerError::Internal { .. }));
    // An erased variable read at runtime is a binder the instance erases
    // (`lang.md` 5).
    assert_eq!(
        runtime_position_check(&cx, &scope, erased),
        Err(LowerError::Internal {
            origin: Origin::CHECKER,
            what: ERASED_READ,
        })
    );
    assert!(internal(runtime_position_check(&cx, &scope, past)));
    assert!(internal(runtime_position_check(&cx, &scope, meta)));
    assert_eq!(runtime_position_check(&cx, &scope, empty), Ok(()));
    assert_eq!(runtime_position_check(&cx, &scope, leaves), Ok(()));
    assert_eq!(runtime_position_check(&cx, &scope, number), Ok(()));
}

#[test]
fn a_path_rooted_at_an_erased_binder_holds_nothing_to_read() {
    let (mut p, word, _) = by_class();
    // Index 1 is the erased binder, index 0 the one that exists.
    let erased = p.b.var(1);
    let leaves = p.b.var(0);
    let field = p.b.proj(erased, 0, "a");
    let deeper = p.b.proj(field, 1, "b");
    let call = p.b.app(deeper, &[leaves]);
    let of_leaves = p.b.proj(leaves, 0, "a");
    let over = p.b.app(leaves, &[erased]);
    let cx = p.b.take_cx();
    let u64_value = match eval(&cx, Scope::new().env(), word) {
        Ok(value) => value,
        Err(error) => panic!("{error}"),
    };
    let mut scope = Scope::new();
    scope.bind(u64_value.clone(), Mark::Erased, Presence::Erased);
    scope.bind(u64_value, Mark::Many, Presence::Leaves);
    assert!(erased_scrutinee(&cx, &scope, erased));
    assert!(erased_scrutinee(&cx, &scope, field));
    assert!(erased_scrutinee(&cx, &scope, deeper));
    assert!(erased_scrutinee(&cx, &scope, call));
    assert!(!erased_scrutinee(&cx, &scope, leaves));
    assert!(!erased_scrutinee(&cx, &scope, of_leaves));
    // An erased argument is never lowered, so it says nothing of the call.
    assert!(!erased_scrutinee(&cx, &scope, over));
}

/// `use_it = function (P: 0 Type, proof: P, n: u64) -> u64 { n }`, and the
/// fixture it is declared in.
fn with_use_it() -> (Prelude, TermId, GlobalId) {
    let (mut p, word, _) = by_class();
    let binders = |p: &mut Prelude| {
        let zero = p.b.sort_of(SortClass::Zero);
        let pb = p.b.written(Written::None, "P", zero);
        let pv = p.b.var(0);
        let proof = p.b.written(Written::None, "proof", pv);
        let n = p.b.written(Written::None, "n", word);
        vec![pb, proof, n]
    };
    let own = binders(&mut p);
    let ty = p.b.pi(&own, word);
    let own = binders(&mut p);
    let body = p.b.var(0);
    let lam = p.b.lam(&own, body);
    let use_it = p.b.define("use_it", ty, lam);
    (p, word, use_it)
}

#[test]
fn a_type_argument_that_is_a_variable_of_class_zero_keeps_its_class() {
    // `use_it(P, proof, n)` called where `P: 0 Type` is a variable of the
    // caller, a field of a branch: the key folds `P`, and `proof` stays
    // erased at the instance, as it is at a closed type of class `0`. A
    // variable of bare `Type` is of unknown class, which counts as `1`.
    let (mut p, _, use_it) = with_use_it();
    let nat = p.nat_ty;
    let zero = p.b.sort_of(SortClass::Zero);
    let any = p.b.sort();
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx();
    let value = |cx: &Cx, term: TermId| match eval(cx, Scope::new().env(), term) {
        Ok(value) => value,
        Err(error) => panic!("{error}"),
    };
    let mut instances = match Instances::new(&cx) {
        Ok(instances) => instances,
        Err(error) => panic!("{error:?}"),
    };
    let mut presences = |cx: &mut Cx, levels: &mut LevelGraph, sort: Option<TermId>| {
        let mut scope = Scope::new();
        let arg = match sort {
            Some(sort) => {
                let sort = value(cx, sort);
                Value::var(scope.bind(sort, Mark::Erased, Presence::Erased))
            }
            None => value(cx, nat),
        };
        let proof = Value::var(scope.bind(arg.clone(), Mark::Erased, Presence::Erased));
        let args = [arg, proof, Value::U64(5)];
        let instance = match instances.instance_of(cx, levels, &scope, use_it, &args) {
            Ok(instance) => instance,
            Err(error) => panic!("{error:?}"),
        };
        match Scope::of_instance(cx, levels, instances.keys(), &instance) {
            Ok((scope, _)) => scope.binder_presences(),
            Err(error) => panic!("{error:?}"),
        }
    };
    use Presence::{Erased, Leaves};
    assert_eq!(
        presences(&mut cx, &mut levels, Some(zero)),
        vec![Erased, Erased, Leaves]
    );
    assert_eq!(
        presences(&mut cx, &mut levels, None),
        vec![Erased, Erased, Leaves]
    );
    assert_eq!(
        presences(&mut cx, &mut levels, Some(any)),
        vec![Erased, Leaves, Leaves]
    );
}

#[test]
fn a_call_through_a_value_reads_a_type_of_the_scope_by_its_class() {
    // `f(proof)` with `f: function (proof: P) -> u64` and `P: 0 Type` of the
    // scope: the argument is erased, as the lambda's own binder is.
    let (mut p, word, _) = by_class();
    let pv = p.b.var(0);
    let proof = p.b.written(Written::None, "proof", pv);
    let fty = p.b.pi(&[proof], word);
    let zero = p.b.sort_of(SortClass::Zero);
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx();
    let mut scope = Scope::new();
    let zero = match eval(&cx, scope.env(), zero) {
        Ok(value) => value,
        Err(error) => panic!("{error}"),
    };
    let at = scope.bind(zero, Mark::Erased, Presence::Erased);
    let Ok(Value::Pi(pi, _)) = eval(&cx, scope.env(), fty) else {
        panic!("no function type");
    };
    let callee = Callee::Function {
        pi: &pi,
        locals: scope.locals(),
    };
    assert_eq!(
        call_presences(&mut cx, &mut levels, &callee),
        Ok(vec![Presence::Erased])
    );
    let own = presence(
        &mut cx,
        &mut levels,
        scope.locals(),
        &[],
        Written::None,
        &Value::var(at),
    );
    assert_eq!(own, Ok((Class::Zero, Presence::Erased)));
}

#[test]
fn a_generic_match_on_a_binder_its_instance_erases_is_refused_there() {
    // f = function (T: Type, o: Option(T)) -> u64 {
    //     match o { .None { 0 } .Some(v) { 1 } } }
    // At `Nat`, of class `0`, `o` is erased and `Option(Nat)` has a tag to
    // read: the instance is refused (`lang.md` 5). At `u64` it is a switch.
    let (mut p, word, _) = by_class();
    let sort = p.b.sort();
    let tp = p.b.written(Written::None, "T", sort);
    let option = p.b.declare_type("Option", &[tp], &[]);
    let none = p.b.declare_ctor(option, "None", &[], &[]);
    let tv = p.b.var(0);
    let value = p.b.written(Written::None, "value", tv);
    let some = p.b.declare_ctor(option, "Some", &[value], &[]);
    let binders = |p: &mut Prelude| {
        let sort = p.b.sort();
        let t = p.b.written(Written::None, "T", sort);
        let head = p.b.type_con(option);
        let tv = p.b.var(0);
        let ot = p.b.app(head, &[tv]);
        let o = p.b.written(Written::None, "o", ot);
        vec![t, o]
    };
    let own = binders(&mut p);
    let ty = p.b.pi(&own, word);
    let own = binders(&mut p);
    let scrutinee = p.b.var(0);
    let zero = p.b.u64_lit(0);
    let one = p.b.u64_lit(1);
    let found =
        p.b.match_on(scrutinee, option, word, &[(none, zero), (some, one)]);
    let lam = p.b.lam(&own, found);
    let f = p.b.define("f", ty, lam);
    let nat = p.nat_ty;
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx();
    let mut keys = TypeKeys::new();
    let Some(Term::Match(id)) = cx.store().term(found) else {
        panic!("no match");
    };
    let Some(data) = cx.store().match_data(id) else {
        panic!("no match");
    };
    let mut kind_at = |cx: &mut Cx, levels: &mut LevelGraph, ty: TermId| {
        let value = match eval(cx, Scope::new().env(), ty) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        };
        let key = match keys.key(cx, levels, Lvl(0), &value) {
            Ok(key) => key,
            Err(error) => panic!("{error}"),
        };
        let instance = Instance {
            global: f,
            args: vec![InstanceArg::Type(key), InstanceArg::Plain],
        };
        let (mut scope, _) = match Scope::of_instance(cx, levels, &keys, &instance) {
            Ok(opened) => opened,
            Err(error) => panic!("{error:?}"),
        };
        match_kind(cx, levels, &mut scope, &data)
    };
    match kind_at(&mut cx, &mut levels, nat) {
        Err(LowerError::Internal { what, .. }) => assert_eq!(what, ERASED_MATCH),
        other => panic!("{other:?}"),
    }
    assert_eq!(kind_at(&mut cx, &mut levels, word), Ok(MatchKind::Switch));
}
