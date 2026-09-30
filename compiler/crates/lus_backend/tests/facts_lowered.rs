//! The facts the lowering reads from the types of an instance (`lang.md`
//! 2.10 and 4.6): `total` from what the checker found may not end
//! (`lang.md` 2.8) and from what each function calls; on each address a
//! parameter holds, at any depth of its record, `nonnull`; on a `ref` or a
//! `mut`, `dereferenceable` for the size of its cell when that has a closed
//! layout; on an owned `Ptr`, the same only in a function that may free
//! nothing. `noalias` and `readonly` are never written: a `ref` may stand
//! beside another `ref` of the same cell.
//!
//! The programs of the library are checked as `lus check` does and lowered
//! for one target; the rest are written in the core and lowered as roots.

use std::path::Path;

use lus_backend::layout::Target;
use std::collections::BTreeMap;

use lus_backend::lower::{LowerError, lower, lower_roots};
use lus_backend::rir::print::print_program;
use lus_backend::rir::{Function, ParamFacts, Program, Ty};
use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Name, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, Place, SortClass, Unfold, Written};
use lus_core::testing::Memory;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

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

/// Checks a program over the library and lowers it for `Arm64Apple`. The
/// program is `text` when it is given, and the file at `path` when not.
fn lower_text(text: Option<&str>, path: &str) -> Result<Program, Vec<LowerError>> {
    let text = text.map(str::to_string);
    let path = path.to_string();
    with_big_stack(move || {
        let root = repo_root();
        let std = root.join("std").to_string_lossy().into_owned();
        let at = match text {
            Some(_) => Path::new(&std)
                .join("..")
                .join("main.lus")
                .to_string_lossy()
                .into_owned(),
            None => root.join(&path).to_string_lossy().into_owned(),
        };
        let files = WithMain {
            main: text.map(|text| (at.clone(), text)),
        };
        let mut session = load(
            &files,
            &[("std".to_string(), std)],
            std::slice::from_ref(&at),
        );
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
        let texts = run.ctx().name_texts().to_vec();
        let count = run.ctx().cx().signature().global_count() as usize;
        let mut qualified = vec![String::new(); count];
        for declared in run.declared() {
            let module = session.name_of(declared.module).to_string();
            for index in declared.globals.0..declared.globals.1 {
                let bare = run
                    .ctx()
                    .cx()
                    .signature()
                    .global(GlobalId::new(index))
                    .and_then(|decl| texts.get(decl.name.0 as usize).cloned())
                    .unwrap_or_default();
                if let Some(slot) = qualified.get_mut(index as usize) {
                    *slot = format!("{module}.{bare}");
                }
            }
        }
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| run.ctx().text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let [main] = mains.as_slice() else {
            panic!("definitions named main: {mains:?}");
        };
        let main = *main;
        let info = run.check_info().clone();
        let (cx, levels) = run.ctx_mut().core_mut();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        let global_name = move |id: GlobalId| {
            qualified
                .get(id.index() as usize)
                .cloned()
                .unwrap_or_default()
        };
        lower(
            cx,
            levels,
            &info,
            &names,
            &global_name,
            main,
            Target::Arm64Apple,
        )
    })
}

/// The lowered program, or a test that fails with what the lowering said.
fn lowered(text: &str) -> Program {
    match lower_text(Some(text), "") {
        Ok(program) => program,
        Err(errors) => panic!("the lowering said: {errors:?}"),
    }
}

/// The one function of that name.
fn function<'a>(program: &'a Program, name: &str) -> &'a Function {
    program
        .functions
        .iter()
        .find(|function| function.name == name)
        .unwrap_or_else(|| panic!("no function {name} in\n{}", print_program(program)))
}

/// The facts of each parameter of a function, one for each, all off when the
/// function has none.
fn params(function: &Function) -> Vec<ParamFacts> {
    let count = function.params().len();
    if function.facts.params.is_empty() {
        return vec![ParamFacts::default(); count];
    }
    assert_eq!(function.facts.params.len(), count, "{}", function.name);
    function.facts.params.clone()
}

/// The facts of an address, spelled out. `noalias` and `readonly` are never
/// among them.
fn facts(nonnull: bool, dereferenceable: u64) -> ParamFacts {
    ParamFacts {
        noalias: false,
        readonly: false,
        nonnull,
        dereferenceable,
    }
}

/// No fact.
const NONE: ParamFacts = ParamFacts {
    noalias: false,
    readonly: false,
    nonnull: false,
    dereferenceable: 0,
};

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn main_of_hello_is_total() {
    let program = match lower_text(None, "compiler/tests/build/hello/main.lus") {
        Ok(program) => program,
        Err(errors) => panic!("the lowering said: {errors:?}"),
    };
    let main = function(&program, "main_dmain");
    assert!(main.facts.total);
    assert!(main.facts.params.is_empty());
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_lambda_and_a_local_function_take_the_answer_of_their_definition() {
    let text = r#"
(Host, puts) = std.effects;

apply = function (f: function (x: u64) -> u64, x: u64) -> u64 {
    f(x)
};

main = function (host: Ref Host) {
    offset: u64 = 3;
    shifted = apply(f = function (x) { offset }, x = 4);
    counted = function (n: u64) -> u64 {
        n
    };
    match shifted == 3 {
        .Yes { puts(host, text = "three"); }
        .No { puts(host, text = "not three"); }
    };
    match counted(n = 1) == 1 {
        .Yes { puts(host, text = "one"); }
        .No { puts(host, text = "not one"); }
    }
};
"#;
    let program = lowered(text);
    let lambdas: Vec<&Function> = program
        .functions
        .iter()
        .filter(|function| function.name.starts_with("main_dmain_dlambda"))
        .collect();
    assert!(!lambdas.is_empty(), "{}", print_program(&program));
    assert!(
        program
            .functions
            .iter()
            .any(|function| function.cycle.is_some()),
        "{}",
        print_program(&program)
    );
    for function in &program.functions {
        // `apply` calls through a code address, and `main` calls `apply`.
        let wanted = !(function.name.starts_with("main_dapply") || function.name == "main_dmain");
        assert_eq!(function.facts.total, wanted, "{}", function.name);
    }
}

// ---- facts on core terms ---------------------------------------------------------
//
// These functions are written in the core over the declarations of
// `memory.lus` (`lus_core::testing::Memory`), and each is lowered as a root.

/// The memory fixture, with `Host`, `Unit` and a C function that may free.
struct Mem {
    m: Memory,
    names: BTreeMap<GlobalId, String>,
    host: GlobalId,
    nat: GlobalId,
    release: GlobalId,
}

impl Mem {
    fn new() -> Mem {
        let mut m = Memory::new();
        let one = m.b.sort_of(SortClass::One);
        let host = m.b.declare("Host", one);
        let word = m.u64_ty;
        let x = m.b.written(Written::None, "x", word);
        let nat_ty = m.nat_ty;
        let ty = m.b.pi(&[x], nat_ty);
        let nat =
            m.b.declare_global("nat", ty, None, Unfold::Opaque, GlobalKind::Extern);
        m.b.signature.builtins_mut().nat_of_u64 = Some(nat);
        // release: function (a: 0 Place, p: Ptr(u64, heap, whole, a)) -> u64,
        // a C function the lowering cannot look into, so it may free.
        let place = m.place_ty;
        let a = m.b.written(Written::Ghost, "a", place);
        let alloc = m.b.var(0);
        let word = m.u64_ty;
        let ptr = m.ptr_of(word, m.heap, alloc);
        let p = m.b.written(Written::None, "p", ptr);
        let word = m.u64_ty;
        let ty = m.b.pi(&[a, p], word);
        let release =
            m.b.declare_global("release", ty, None, Unfold::Opaque, GlobalKind::Extern);
        let mut names = BTreeMap::new();
        names.insert(release, "hand.release".to_string());
        Mem {
            m,
            names,
            host,
            nat,
            release,
        }
    }

    /// `Ptr(elem, heap, whole, alloc)`.
    fn ptr(&mut self, elem: TermId, alloc: TermId) -> TermId {
        self.m.ptr_of(elem, self.m.heap, alloc)
    }

    /// `name = function (binders) -> u64 { body }`, the binders made twice by
    /// `binders`, once for the type and once for the function.
    fn define(
        &mut self,
        name: &str,
        binders: impl Fn(&mut Mem) -> Vec<Binder>,
        body: TermId,
    ) -> GlobalId {
        let own = binders(self);
        let word = self.m.u64_ty;
        let ty = self.m.b.pi(&own, word);
        let own = binders(self);
        let lam = self.m.b.lam(&own, body);
        let id = self.m.b.define(name, ty, lam);
        self.names.insert(id, format!("hand.{name}"));
        id
    }

    fn lower(mut self, roots: &[GlobalId]) -> Program {
        let mut levels = self.m.b.level_graph();
        let mut cx = self.m.b.take_cx();
        let b = &self.m.b;
        let names = |name: Name| b.text(name);
        let qualified = self.names.clone();
        let global_name = move |id: GlobalId| qualified.get(&id).cloned().unwrap_or_default();
        match lower_roots(
            &mut cx,
            &mut levels,
            &CheckInfo::default(),
            &names,
            &global_name,
            roots,
            Target::Arm64Apple,
        ) {
            Ok(program) => program,
            Err(errors) => panic!("the lowering said: {errors:?}"),
        }
    }
}

/// The binders `a: 0 Place, p: Ptr(elem, heap, whole, a)`, with `elem`
/// made under `a`.
fn over_a_pointer(mem: &mut Mem, elem: impl Fn(&mut Mem) -> TermId) -> Vec<Binder> {
    let place = mem.m.place_ty;
    let a = mem.m.b.written(Written::Ghost, "a", place);
    let elem = elem(mem);
    let alloc = mem.m.b.var(0);
    let ptr = mem.ptr(elem, alloc);
    let p = mem.m.b.written(Written::None, "p", ptr);
    vec![a, p]
}

/// `Array(u64, n)` for a closed `n`.
fn words(mem: &mut Mem, n: u64) -> TermId {
    let word = mem.m.u64_ty;
    let n = mem.m.b.nat_lit(n);
    mem.m.b.array(word, n)
}

#[test]
fn an_owned_pointer_is_nonnull_and_dereferenceable_for_its_cell_and_nothing_more() {
    // cell = function (a: 0 Place, p: Ptr(u64, heap, whole, a)) -> u64 { 0 }
    // three = function (a: 0 Place, p: Ptr(Array(u64, 3), heap, whole, a)) -> u64 { 0 }
    let mut mem = Mem::new();
    let zero = mem.m.b.u64_lit(0);
    let cell = mem.define("cell", |mem| over_a_pointer(mem, |mem| mem.m.u64_ty), zero);
    let zero = mem.m.b.u64_lit(0);
    let three = mem.define(
        "three",
        |mem| over_a_pointer(mem, |mem| words(mem, 3)),
        zero,
    );
    let program = mem.lower(&[cell, three]);
    assert_eq!(
        params(function(&program, "hand_dcell")),
        vec![facts(true, 8)]
    );
    assert_eq!(
        params(function(&program, "hand_dthree")),
        vec![facts(true, 24)]
    );
    let text = print_program(&program);
    assert!(text.contains("ptr nonnull deref 8"), "{text}");
    assert!(
        !text.contains("noalias") && !text.contains("readonly"),
        "{text}"
    );
}

#[test]
fn a_function_that_may_free_keeps_the_size_of_a_lend_and_drops_the_one_of_an_owned_pointer() {
    // frees = function (c: 0 Place, r: Ref(u64, c), a: 0 Place,
    //     p: Ptr(u64, heap, whole, a)) -> u64 { release(a, p) }
    let mut mem = Mem::new();
    let binders = |mem: &mut Mem| {
        let place = mem.m.place_ty;
        let c = mem.m.b.written(Written::Ghost, "c", place);
        let word = mem.m.u64_ty;
        let at = mem.m.b.abstract_place(0);
        let lent = mem.m.b.ref_ty(word, at);
        let r = mem.m.b.written(Written::None, "r", lent);
        let mut rest = over_a_pointer(mem, |mem| mem.m.u64_ty);
        let mut all = vec![c, r];
        all.append(&mut rest);
        all
    };
    let head = mem.m.b.global(mem.release);
    let a = mem.m.b.var(1);
    let p = mem.m.b.var(0);
    let call = mem.m.b.app(head, &[a, p]);
    let frees = mem.define("frees", binders, call);
    let zero = mem.m.b.u64_lit(0);
    let keeps = mem.define("keeps", binders, zero);
    let program = mem.lower(&[frees, keeps]);
    assert_eq!(
        params(function(&program, "hand_dfrees")),
        vec![facts(true, 8), facts(true, 0)]
    );
    assert_eq!(
        params(function(&program, "hand_dkeeps")),
        vec![facts(true, 8), facts(true, 8)]
    );
}

#[test]
fn a_string_and_an_array_whose_length_runs_are_nonnull_and_of_no_known_size() {
    // text = function (r: Ref(Str, static)) -> u64 { 0 }
    // open = function (n: u64, a: 0 Place, p: Ptr(Array(u64, nat(n)), heap, whole, a)) -> u64 { 0 }
    let mut mem = Mem::new();
    let zero = mem.m.b.u64_lit(0);
    let text = mem.define(
        "text",
        |mem| {
            let str_ty = mem.m.b.global(mem.m.str_type);
            let fixed = mem.m.b.place(Place::Static);
            let lent = mem.m.b.ref_ty(str_ty, fixed);
            vec![mem.m.b.written(Written::None, "r", lent)]
        },
        zero,
    );
    let zero = mem.m.b.u64_lit(0);
    let open = mem.define(
        "open",
        |mem| {
            let word = mem.m.u64_ty;
            let n = mem.m.b.written(Written::None, "n", word);
            let mut rest = over_a_pointer(mem, |mem| {
                let head = mem.m.b.global(mem.nat);
                let count = mem.m.b.var(1);
                let length = mem.m.b.app(head, &[count]);
                let word = mem.m.u64_ty;
                mem.m.b.array(word, length)
            });
            let mut all = vec![n];
            all.append(&mut rest);
            all
        },
        zero,
    );
    let program = mem.lower(&[text, open]);
    assert_eq!(
        params(function(&program, "hand_dtext")),
        vec![facts(true, 0)]
    );
    assert_eq!(
        params(function(&program, "hand_dopen")),
        vec![NONE, facts(true, 0)]
    );
}

#[test]
fn a_pointer_in_a_field_of_a_record_gets_its_facts_and_a_lend_of_a_token_is_no_parameter() {
    // fields = function (host: Ref(Host, static), a: 0 Place,
    //     r: (base: Ptr(u64, heap, whole, a), n: u64)) -> u64 { 0 }
    let mut mem = Mem::new();
    let zero = mem.m.b.u64_lit(0);
    let fields = mem.define(
        "fields",
        |mem| {
            let token = mem.m.b.global(mem.host);
            let fixed = mem.m.b.place(Place::Static);
            let lent = mem.m.b.ref_ty(token, fixed);
            let host = mem.m.b.written(Written::None, "host", lent);
            let place = mem.m.place_ty;
            let a = mem.m.b.written(Written::Ghost, "a", place);
            let word = mem.m.u64_ty;
            let alloc = mem.m.b.var(0);
            let ptr = mem.ptr(word, alloc);
            let base = mem.m.b.written(Written::None, "base", ptr);
            let word = mem.m.u64_ty;
            let n = mem.m.b.written(Written::None, "n", word);
            let record = mem.m.b.tuple_ty(&[base, n]);
            let r = mem.m.b.written(Written::None, "r", record);
            vec![host, a, r]
        },
        zero,
    );
    let program = mem.lower(&[fields]);
    let found = function(&program, "hand_dfields");
    let tys: Vec<Ty> = found.params().iter().map(|(_, ty)| *ty).collect();
    assert_eq!(tys, vec![Ty::Ptr, Ty::I64]);
    assert_eq!(params(found), vec![facts(true, 8), NONE]);
}
