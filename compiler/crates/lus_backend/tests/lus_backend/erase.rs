//! Erasure as a judgment (`lang.md` 1.2, 1.3 and 5): a `match` with no branch
//! is refuted, the field of a branch is asked above every field, a binder of
//! a family type does not exist, and a binder, a declaration and a variable
//! are present or not by the class of their type, on core terms written by
//! hand.
//!
//! The programs of the first tests are elaborated and checked as `lus check`
//! does, from the disk, with one more file in memory.

use std::collections::BTreeMap;

use lus_backend::lower::erase::{
    Callee, MatchKind, Presence, Scope, binder_presence, call_presences, erased_scrutinee,
    global_exists, let_presence, mark_of, match_kind, presence, runtime_position_check,
};
use lus_backend::lower::instance::Instances;
use lus_backend::lower::types::TypeKeys;
use lus_backend::lower::{ErasedUse, Instance, InstanceArg, LowerError};
use lus_core::check::CheckInfo;
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{Class, CtorId, GlobalId, LetId, Lvl, Mark, Name, Origin, TermId};
use lus_core::ids::{FixId, TypeConId};
use lus_core::integer::IntegerType;
use lus_core::level::LevelGraph;
use lus_core::library::Known;
use lus_core::region::Region;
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
    cx: &'a mut Cx<'static>,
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
fn open_body(lib: &mut Lib, global: GlobalId) -> (Scope<'static>, TermId) {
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
    states: Vec<(FixId, usize, Value<'static>, Presence)>,
    /// Each branch entered: its constructor and what each of its fields is
    /// at runtime.
    branches: Vec<(Option<CtorId>, Vec<Option<Presence>>)>,
    /// Every error a judgment gave on the way.
    errors: Vec<LowerError>,
}

/// Walks a body in its scope as the lowering walks one, asking each judgment
/// where the lowering would ask it.
fn walk(lib: &mut Lib, scope: &mut Scope<'static>, term: TermId, found: &mut Found) {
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
                    Ok(Some(entered)) => entered,
                    // A branch no value reaches has nothing to walk.
                    Ok(None) => continue,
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
            let fix_env = *scope.env();
            for (place, binder) in binders.iter().enumerate() {
                let ty = value_in(lib, scope, binder.ty);
                let presence = binder_presence(lib.cx, lib.levels, scope, binder);
                let presence = match presence {
                    Ok(presence) => presence,
                    Err(error) => panic!("a state of a loop: {error:?}"),
                };
                if data.kind == FixKind::Loop {
                    let forced = force(lib.cx, ty).unwrap_or(ty);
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
fn value_in(lib: &Lib, scope: &Scope<'static>, term: TermId) -> Value<'static> {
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

/// The scope a global's signature opens, with or without a body.
fn open_body_or_signature(lib: &mut Lib, global: GlobalId) -> (Scope<'static>, Value<'static>) {
    let instance = plain(lib.cx, global);
    let keys = TypeKeys::new();
    match Scope::of_instance(lib.cx, lib.levels, &keys, &instance) {
        Ok(opened) => opened,
        Err(error) => panic!("{error:?}"),
    }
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

const BRANCH_FIELD: &str = "
T = free type (n: Nat) {
    A(p: Nat): Self(p),
    B: Self(.Zero),
};

W = free type (x: T(.Zero)) {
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

// ---- presence by class, on core terms from nothing ------------------------------

/// The fixture of the core's tests, with a `u64` of class `free` that has a
/// size, `MachineInteger(.Unsigned, .Bits64)` as `machine.lus` defines it, and a token
/// `World` of class `linear` that has none.
fn by_class() -> (Prelude, TermId, TermId) {
    let mut p = Prelude::new(true);
    let word = p.b.integers();
    let one = p.b.sort_of(SortClass::One);
    let world = p.b.declare("World", one);
    let word = p.b.global(word);
    let world = p.b.global(world);
    (p, word, world)
}

#[test]
fn a_binder_is_present_by_the_class_of_its_type() {
    let region = Region::new();
    let (mut p, word, world) = by_class();
    let nat = p.nat_ty;
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx(&region);
    let scope = Scope::new(&region);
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
    // `Natural` holds nothing at runtime: its class is `ghost`, written or not.
    assert_eq!(ask(Written::None, nat), (Class::Zero, Presence::Erased));
    assert_eq!(ask(Written::None, word), (Class::Many, Presence::Leaves));
    assert_eq!(ask(Written::Once, word), (Class::One, Presence::Leaves));
    assert_eq!(ask(Written::Ghost, word), (Class::Zero, Presence::Erased));
    // A token is named at runtime and holds nothing (`lang.md` 3.3).
    assert_eq!(ask(Written::None, world), (Class::One, Presence::Empty));
}

#[test]
fn a_binder_of_a_type_variable_is_present_by_the_class_of_the_instance() {
    let region = Region::new();
    // same = function (T: Type, x: T) -> T { x }: `x` is erased at `Natural`,
    // whose class is `ghost`, and has leaves at `u64` (`lang.md` 5).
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
    let mut cx = p.b.take_cx(&region);
    let mut keys = TypeKeys::new();
    let at = |cx: &mut _, levels: &mut LevelGraph, keys: &mut _, term: TermId| {
        let value = match eval(cx, Scope::new(&region).env(), term) {
            Ok(value) => value,
            Err(error) => panic!("{error}"),
        };
        let key = match TypeKeys::key(keys, cx, levels, Lvl(0), &value) {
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
    let region = Region::new();
    // `lang.md` 2.2 and 5: a symbol, a function type not of class `ghost`, and a
    // data symbol, a value of class `free` with a size, exist; a `ghost function`, a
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
    let integer =
        p.b.signature
            .builtins()
            .global(Known::MachineInteger)
            .expect("`Integer`");
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx(&region);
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
    assert!(!exists(integer));
    assert!(!exists(two));
    assert!(!exists(GlobalId::new(9999)));
}

#[test]
fn an_unknown_or_an_erased_variable_is_refused_in_a_runtime_position() {
    let region = Region::new();
    let (mut p, word, _) = by_class();
    let erased = p.b.var(2);
    let empty = p.b.var(1);
    let leaves = p.b.var(0);
    let past = p.b.var(3);
    let meta = p.b.meta(0);
    let number = p.b.u64_lit(3);
    let cx = p.b.take_cx(&region);
    let u64_value = match eval(&cx, Scope::new(&region).env(), word) {
        Ok(value) => value,
        Err(error) => panic!("{error}"),
    };
    let mut scope = Scope::new(&region);
    scope.bind(u64_value, Mark::Erased, Presence::Erased);
    scope.bind(u64_value, Mark::One, Presence::Empty);
    scope.bind(u64_value, Mark::Many, Presence::Leaves);
    let internal =
        |result: Result<(), LowerError>| matches!(result, Err(LowerError::Internal { .. }));
    // An erased variable read at runtime is a binder the instance erases
    // (`lang.md` 5).
    assert_eq!(
        runtime_position_check(&cx, &scope, erased),
        Err(LowerError::ErasedBinder {
            origin: Origin::CHECKER,
            used: ErasedUse::Read,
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
    let region = Region::new();
    let (mut p, word, _) = by_class();
    // Index 1 is the erased binder, index 0 the one that exists.
    let erased = p.b.var(1);
    let leaves = p.b.var(0);
    let field = p.b.proj(erased, 0, "a");
    let deeper = p.b.proj(field, 1, "b");
    let call = p.b.app(deeper, &[leaves]);
    let of_leaves = p.b.proj(leaves, 0, "a");
    let over = p.b.app(leaves, &[erased]);
    let cx = p.b.take_cx(&region);
    let u64_value = match eval(&cx, Scope::new(&region).env(), word) {
        Ok(value) => value,
        Err(error) => panic!("{error}"),
    };
    let mut scope = Scope::new(&region);
    scope.bind(u64_value, Mark::Erased, Presence::Erased);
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

/// `use_it = function (P: ghost Type, proof: P, n: u64) -> u64 { n }`, and the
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
    let region = Region::new();
    // `use_it(P, proof, n)` called where `P: ghost Type` is a variable of the
    // caller, a field of a branch: the key folds `P`, and `proof` stays
    // erased at the instance, as it is at a closed type of class `ghost`. A
    // variable of bare `Type` is of unknown class, which counts as `linear`.
    let (mut p, _, use_it) = with_use_it();
    let nat = p.nat_ty;
    let zero = p.b.sort_of(SortClass::Zero);
    let any = p.b.sort();
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx(&region);
    let value = |cx: &_, term: TermId| match eval(cx, Scope::new(&region).env(), term) {
        Ok(value) => value,
        Err(error) => panic!("{error}"),
    };
    let mut instances = match Instances::new(&cx) {
        Ok(instances) => instances,
        Err(error) => panic!("{error:?}"),
    };
    let mut presences = |cx: &mut _, levels: &mut LevelGraph, sort: Option<TermId>| {
        let mut scope = Scope::new(&region);
        let arg = match sort {
            Some(sort) => {
                let sort = value(cx, sort);
                Value::var(scope.bind(sort, Mark::Erased, Presence::Erased))
            }
            None => value(cx, nat),
        };
        let proof = Value::var(scope.bind(arg, Mark::Erased, Presence::Erased));
        let args = [arg, proof, Value::Integer(IntegerType::U64, 5)];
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
    let region = Region::new();
    // `f(proof)` with `f: function (proof: P) -> u64` and `P: ghost Type` of the
    // scope: the argument is erased, as the lambda's own binder is.
    let (mut p, word, _) = by_class();
    let pv = p.b.var(0);
    let proof = p.b.written(Written::None, "proof", pv);
    let fty = p.b.pi(&[proof], word);
    let zero = p.b.sort_of(SortClass::Zero);
    let mut levels = p.b.level_graph();
    let mut cx = p.b.take_cx(&region);
    let mut scope = Scope::new(&region);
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
    let region = Region::new();
    // f = function (T: Type, o: Option(T)) -> u64 {
    //     match o { .None { 0 } .Some(v) { 1 } } }
    // At `Natural`, of class `ghost`, `o` is erased and `Option(Natural)` has a tag to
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
    let mut cx = p.b.take_cx(&region);
    let mut keys = TypeKeys::new();
    let Some(Term::Match(id)) = cx.store().term(found) else {
        panic!("no match");
    };
    let Some(data) = cx.store().match_data(id) else {
        panic!("no match");
    };
    let mut kind_at = |cx: &mut _, levels: &mut LevelGraph, ty: TermId| {
        let value = match eval(cx, Scope::new(&region).env(), ty) {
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
        Err(LowerError::ErasedBinder { used, .. }) => assert_eq!(used, ErasedUse::Match),
        other => panic!("{other:?}"),
    }
    assert_eq!(kind_at(&mut cx, &mut levels, word), Ok(MatchKind::Switch));
}
