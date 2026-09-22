//! Erasure as a judgment, asked of the real library: which binders, bindings,
//! loop states and fields exist at runtime, and what kind of `match` each
//! `match` is (`lang.md` 1.2, 1.3 and 5).
//!
//! The library and the examples are elaborated and checked as `lus check`
//! does, from the disk, with one more file in memory when a test needs a
//! program of its own.

use std::collections::BTreeMap;
use std::path::Path;

use lus_backend::lower::erase::{
    MatchKind, Presence, Scope, binder_exists, binder_presence, ctor_fields, global_exists,
    let_presence, match_kind, presence, runtime_position_check, state_exists, state_presence,
};
use lus_backend::lower::types::TypeKeys;
use lus_backend::lower::{Instance, InstanceArg, LowerError};
use lus_core::check::CheckInfo;
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{CtorId, GlobalId, Ix, LetId, Lvl, Mark, MetaId, Name, Origin, TermId};
use lus_core::ids::{FixId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::term::{Binder, FixKind, Term};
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
            None => panic!("no definition {module}.{name}"),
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
        let at = Path::new(&std).join("..").join("main.lus");
        let at = at.to_string_lossy().into_owned();
        if main.is_some() {
            paths.push(at.clone());
        }
        let files = WithMain {
            main: main.map(|text| (at, text)),
        };
        let mut session = load(&files, &[std], &paths);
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
    "std/pool.lus",
    "std/rc.lus",
    "examples/hello.lus",
    "examples/rc_main.lus",
    "examples/binary_search.lus",
];

/// The instance of a global that fixes nothing: every binder a variable.
fn plain(cx: &Cx, global: GlobalId) -> Instance {
    let arity = cx
        .signature()
        .global(global)
        .and_then(|decl| match cx.store().term(decl.ty) {
            Some(Term::Pi(telescope, _)) => Some(cx.store().telescope_len(telescope)),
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
            let mark = lib.info.let_marks.get(id.index() as usize).copied();
            let presence = let_presence(lib.cx, lib.levels, &lib.info, scope.depth(), id, &ty);
            let presence = presence.unwrap_or(Presence::Erased);
            if let Some(mark) = mark {
                found.lets.push((id, mark, presence));
            }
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
            found.matches.push((data.type_con, kind));
            let branches = lib.cx.store().branches(data.branches).to_vec();
            for branch in branches {
                let Ok(entered) = scope.enter_branch(lib.cx, lib.levels, &data, &branch) else {
                    continue;
                };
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
                let presence = match data.kind {
                    FixKind::Loop => {
                        state_presence(lib.cx, lib.levels, &lib.info, id, place, scope.depth(), &ty)
                    }
                    FixKind::Function => binder_presence(lib.cx, lib.levels, scope, binder),
                };
                let presence = match presence {
                    Ok(presence) => presence,
                    Err(error) => panic!("a state of a loop: {error:?}"),
                };
                if data.kind == FixKind::Loop {
                    let forced = force(lib.cx, ty.clone()).unwrap_or(ty.clone());
                    found.states.push((id, place, forced, presence));
                }
                scope.bind(ty, binder.mark, presence);
            }
            let itself = Value::Pi(Closure {
                env: fix_env,
                telescope: data.telescope,
                body: data.result,
            });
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
            if let Err(error) = ctor_fields(lib.cx, lib.levels, Lvl(arity), ctor, &params) {
                panic!("constructor {index}: {error:?}");
            }
        }
        assert!(asked > 100, "only {asked} binders");
    });
}

#[test]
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
            let binder = Binder {
                mark,
                name: Name(0),
                implicit: false,
                ty,
            };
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
fn a_token_is_named_at_runtime_and_holds_nothing() {
    with_run(EVERYTHING, None, |lib| {
        let world = Value::Rigid(
            lus_core::value::Head::Global(lib.global("World")),
            Vec::new(),
        );
        let u64_value = Value::Rigid(lus_core::value::Head::Global(lib.global("u64")), Vec::new());
        let answer = |lib: &mut Lib, mark, ty: &Value| {
            presence(lib.cx, lib.levels, Lvl(0), mark, ty).unwrap_or(Presence::Erased)
        };
        assert_eq!(answer(lib, Mark::One, &world), Presence::Empty);
        assert_eq!(answer(lib, Mark::Erased, &world), Presence::Erased);
        assert_eq!(answer(lib, Mark::Many, &u64_value), Presence::Leaves);
        assert_eq!(answer(lib, Mark::Erased, &u64_value), Presence::Erased);
    });
}

#[test]
fn a_type_binder_does_not_exist() {
    with_run(EVERYTHING, None, |lib| {
        let level = lib.levels.fresh();
        let sort = lib.add(Term::Sort(level));
        let scope = Scope::new();
        for mark in [Mark::Erased, Mark::One, Mark::Many] {
            let binder = Binder {
                mark,
                name: Name(0),
                implicit: false,
                ty: sort,
            };
            let answer = binder_presence(lib.cx, lib.levels, &scope, &binder);
            assert_eq!(answer, Ok(Presence::Erased));
        }
        // The `T` of `vec.new` is a `Type` binder; the `heap` a token; the
        // `cap` a number.
        let new = lib.def("vec", "new");
        let (scope, _) = open_body(lib, new);
        assert_eq!(scope.presence(Lvl(0)), Some(Presence::Erased));
        assert_eq!(scope.presence(Lvl(1)), Some(Presence::Empty));
        assert_eq!(scope.presence(Lvl(2)), Some(Presence::Leaves));
    });
}

#[test]
fn the_signatures_of_the_library_say_what_runs() {
    with_run(EVERYTHING, None, |lib| {
        let presences = |lib: &mut Lib, global: GlobalId| {
            let (scope, _) = open_body_or_signature(lib, global);
            (0..scope.len())
                .map(|at| scope.presence(Lvl(at as u32)))
                .collect::<Vec<_>>()
        };
        use Presence::{Empty, Erased, Leaves};
        // puts(1 world: World, * text: Str)
        let puts = lib.global("puts");
        assert_eq!(presences(lib, puts), vec![Some(Empty), Some(Leaves)]);
        // size(T: Type, items: List(T), 1 vector: Vec(T, items))
        let size = lib.def("vec", "size");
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
fn a_definition_exists_unless_it_is_erased_and_an_axiom_never_does() {
    with_run(EVERYTHING, None, |lib| {
        let signature = lib.cx.signature();
        let puts = lib.global("puts");
        let open_heap = lib.global("open_heap");
        let new = lib.def("vec", "new");
        let trans = lib.def("prelude", "trans");
        let sym = lib.def("prelude", "sym");
        assert!(global_exists(&lib.info, signature, puts));
        assert!(!global_exists(&lib.info, signature, open_heap));
        assert!(global_exists(&lib.info, signature, new));
        // `sym` passes in runtime mode, so it stays a definition that runs;
        // `trans` uses an erased name at runtime and is erased (`lang.md` 1.2).
        assert!(global_exists(&lib.info, signature, sym));
        assert!(!global_exists(&lib.info, signature, trans));
        let past = GlobalId::new(signature.global_count());
        assert!(!global_exists(&lib.info, signature, past));
    });
}

#[test]
fn the_fuel_of_a_loop_does_not_exist_and_a_number_does() {
    with_run(EVERYTHING, None, |lib| {
        let found = found_in(lib, "binary_search", "binary_search");
        let acc = lib.type_con("Acc");
        let u64_global = lib.global("u64");
        let vec = lib.type_con("Vec");
        assert!(!found.states.is_empty(), "no loop was found");
        let mut seen = (false, false, false);
        for (fix, place, ty, presence) in &found.states {
            let exists = state_exists(lib.cx, lib.levels, &lib.info, *fix, *place, Lvl(0), ty).ok();
            match ty {
                Value::TypeCon(id, _) if *id == acc => {
                    assert_eq!(*presence, Presence::Erased);
                    seen.0 = true;
                }
                Value::Rigid(lus_core::value::Head::Global(id), _) if *id == u64_global => {
                    assert_eq!(*presence, Presence::Leaves);
                    assert_eq!(exists, Some(true));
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
fn the_matches_of_pop_are_a_switch_nothing_and_one_of() {
    with_run(EVERYTHING, None, |lib| {
        let found = found_in(lib, "chain", "pop");
        let dec = lib.type_con("Dec");
        let eq = lib.type_con("Eq");
        let chain = lib.type_con("Chain");
        let chain_node = lib.ctor("chain_node");
        let kind_of = |wanted: Option<TypeConId>| {
            found
                .matches
                .iter()
                .filter(|(type_con, _)| *type_con == wanted)
                .map(|(_, kind)| kind.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(kind_of(Some(dec)), vec![Ok(MatchKind::Switch)]);
        assert_eq!(kind_of(Some(eq)), vec![Ok(MatchKind::OneBranch)]);
        assert_eq!(kind_of(Some(chain)), vec![Ok(MatchKind::OneOf(chain_node))]);
        let tuples = kind_of(None);
        assert!(!tuples.is_empty());
        assert!(tuples.iter().all(|kind| *kind == Ok(MatchKind::OneBranch)));
        for (type_con, kind) in &found.matches {
            assert!(kind.is_ok(), "{type_con:?}: {kind:?}");
        }
    });
}

const REFUTED: &str = "
import effects (World, abort);

stop = function (1 world: World) -> u64 {
    match abort(world, 1) { };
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
fn an_unknown_or_an_erased_variable_is_refused_in_a_runtime_position() {
    with_run(&["std/prelude.lus", "std/machine.lus"], None, |lib| {
        let u64_value = Value::Rigid(lus_core::value::Head::Global(lib.global("u64")), Vec::new());
        let mut scope = Scope::new();
        scope.bind(u64_value.clone(), Mark::Erased, Presence::Erased);
        scope.bind(u64_value.clone(), Mark::One, Presence::Empty);
        scope.bind(u64_value, Mark::Many, Presence::Leaves);
        // Index 2 is the first binder, index 0 the last.
        let erased = lib.add(Term::Var(Ix(2)));
        let empty = lib.add(Term::Var(Ix(1)));
        let leaves = lib.add(Term::Var(Ix(0)));
        let past = lib.add(Term::Var(Ix(3)));
        let meta = lib.add(Term::Meta(MetaId::new(0)));
        let number = lib.add(Term::U64(3));
        let internal =
            |result: Result<(), LowerError>| matches!(result, Err(LowerError::Internal { .. }));
        assert!(internal(runtime_position_check(lib.cx, &scope, erased)));
        assert!(internal(runtime_position_check(lib.cx, &scope, past)));
        assert!(internal(runtime_position_check(lib.cx, &scope, meta)));
        assert_eq!(runtime_position_check(lib.cx, &scope, empty), Ok(()));
        assert_eq!(runtime_position_check(lib.cx, &scope, leaves), Ok(()));
        assert_eq!(runtime_position_check(lib.cx, &scope, number), Ok(()));
    });
}

#[test]
fn the_fields_of_a_record_follow_their_marks_and_sizes() {
    with_run(EVERYTHING, None, |lib| {
        // vec(* base: Ptr(T), * len: u64, * cap: u64, len_ok, cap_ok,
        //     1 block: Block(..), 1 perm: ArrayPerm(..)) at T := u64.
        let vec_ctor = lib.ctor("vec");
        let u64_value = Value::Rigid(lus_core::value::Head::Global(lib.global("u64")), Vec::new());
        let items = Value::var(Lvl(0));
        let fields = ctor_fields(lib.cx, lib.levels, Lvl(1), vec_ctor, &[u64_value, items]);
        use Presence::{Empty, Erased, Leaves};
        assert_eq!(
            fields,
            Ok(vec![Leaves, Leaves, Leaves, Erased, Erased, Empty, Empty])
        );
    });
}
