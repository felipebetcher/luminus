//! What stands while an atomic invariant is open (`lang.md` 4.8). An
//! `Opened` of an `.Atomic` or a `.Sequential` invariant is held from the
//! call that gives it to the call that takes it, and while it is held at
//! most one atomic instruction runs, and nothing else that does.
//!
//! Each program is a block of statements over a small library: an `Opened`
//! with `open`, `close` and `pass`, which are tracked, two instructions,
//! `resolve`, and `work`, which runs. A refusal is built twice, once with
//! the statement that breaks the rule under the open invariant, at `HERE`,
//! and once with it after the `close`.

use lus_core::ids::{Class, CtorId, GlobalId, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, SortClass, Unfold, Written};
use lus_kernel::Why;

use crate::fixture::{Case, Fx};

/// The fixture, with the shorthands the programs are written in.
pub struct World {
    pub fx: Fx,
}

impl World {
    pub fn new() -> World {
        World { fx: Fx::new() }
    }

    pub fn word(&mut self) -> TermId {
        self.fx.u64_ty()
    }

    pub fn nat(&mut self) -> TermId {
        self.fx.nat_ty()
    }

    /// The name `name = function (params) -> result { body }`, which runs.
    pub fn func(
        &mut self,
        name: &str,
        params: &[Binder],
        result: TermId,
        body: TermId,
    ) -> GlobalId {
        let ty = self.fx.b.pi(params, result);
        let value = self.fx.b.lam(params, body);
        self.fx.define(name, ty, value, false)
    }

    /// An `extern` that runs, of this type.
    pub fn extern_fn(&mut self, name: &str, params: &[Binder], result: TermId) -> GlobalId {
        let ty = self.fx.b.pi(params, result);
        self.fx.declare(name, ty, None, GlobalKind::Extern, false)
    }

    pub fn case(self, global: GlobalId) -> Case {
        let info = self.fx.info();
        self.fx.case(info, global)
    }
}

/// The bindings of a block, and the names in scope for each one. A term made
/// for a binding stands under the names before it.
pub struct Blk {
    names: Vec<&'static str>,
    lets: Vec<(&'static str, Written, TermId, TermId)>,
}

impl Blk {
    pub fn new(names: &[&'static str]) -> Blk {
        Blk {
            names: names.to_vec(),
            lets: Vec::new(),
        }
    }

    /// The de Bruijn index of the last variable of that name.
    pub fn ix(&self, name: &str) -> u32 {
        let Some(at) = self.names.iter().rposition(|known| *known == name) else {
            panic!("no variable {name}");
        };
        u32::try_from(self.names.len() - 1 - at).unwrap_or(0)
    }

    pub fn var(&self, world: &mut World, name: &str) -> TermId {
        world.fx.var(self.ix(name))
    }

    pub fn bind(&mut self, name: &'static str, written: Written, ty: TermId, value: TermId) {
        self.lets.push((name, written, ty, value));
        self.names.push(name);
    }

    /// The block with `tail` as its last term, under all the names.
    pub fn finish(self, world: &mut World, tail: TermId) -> TermId {
        let mut body = tail;
        for (name, written, ty, value) in self.lets.into_iter().rev() {
            body = world.fx.binding(name, written, ty, value, body);
        }
        body
    }
}

/// The kind of an invariant, as a statement writes it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum K {
    /// `.Atomic`.
    Atomic,
    /// `.Local`.
    Local,
    /// `.Sequential`.
    Sequential,
    /// `kind`, a parameter of the function.
    Param,
    /// `pick(flag)`: `.Local` where `flag` is `.yes`, `.Atomic` where it is
    /// `.no`.
    Picked,
}

/// One statement of a block. Each one that gives a value binds `v`, and an
/// `Opened` has the name the statement gives it.
#[derive(Clone, Copy)]
pub enum Stmt {
    /// `name = open(kind);`, a tracked call that gives an `Opened`.
    Open(K, &'static str),
    /// `done = close(kind, name);`, a tracked call that takes it.
    Close(K, &'static str),
    /// `to = pass(kind, from);`, a tracked call that takes an `Opened` and
    /// gives one in its place.
    Pass(K, &'static str, &'static str),
    /// `v = load(cell);`, an instruction.
    Load,
    /// `v = store(cell, cell);`, an instruction.
    Store,
    /// `v = resolve(cell);`, which runs and compiles to nothing.
    Resolve,
    /// `v = work(cell);`, a call that runs.
    Work,
    /// `v = match flag { .yes { cell } .no { cell } };`, a jump on a tag.
    Match,
    /// `v = loop { cell };`.
    Loop,
}

/// What a function takes and gives beside `cell: u64` and `flag: Bool`.
#[derive(Clone, Copy, Default)]
pub struct Shape {
    /// `kind: Kind`, a parameter, before the others.
    pub kind: bool,
    /// `key: Opened(zero, kind, zero, zero)`, a parameter, after the others.
    pub key: Option<K>,
    /// The function gives the `Opened` of that name and kind back, and no
    /// `u64`.
    pub gives: Option<(K, &'static str)>,
}

/// The fixture with the declarations the rule reads, each known to the
/// kernel as a builtin of the signature.
pub struct At {
    pub m: World,
    kind: TypeConId,
    atomic: CtorId,
    local: CtorId,
    sequential: CtorId,
    opened: GlobalId,
    open: GlobalId,
    close: GlobalId,
    pass: GlobalId,
    load: GlobalId,
    store: GlobalId,
    resolve: GlobalId,
    work: GlobalId,
    pick: GlobalId,
}

impl At {
    pub fn new() -> At {
        let mut m = World::new();
        // Kind = 0 type { Atomic; Local; Sequential; };
        let kind = m.fx.b.declare_type_of("Kind", &[], &[], Some(Class::Zero));
        let atomic = m.fx.b.declare_ctor(kind, "Atomic", &[], &[]);
        let local = m.fx.b.declare_ctor(kind, "Local", &[], &[]);
        let sequential = m.fx.b.declare_ctor(kind, "Sequential", &[], &[]);

        // extern Opened: function (name: Nat, kind: Kind, thread: Nat,
        //     bound: Nat) -> tracked Type;
        let nat = m.nat();
        let name = m.fx.erased("name", nat);
        let kind_ty = m.fx.b.type_con(kind);
        let of_kind = m.fx.erased("kind", kind_ty);
        let nat = m.nat();
        let thread = m.fx.erased("thread", nat);
        let nat = m.nat();
        let bound = m.fx.erased("bound", nat);
        let tracked = m.fx.b.sort_of(SortClass::Tracked);
        let opened_ty = m.fx.b.pi(&[name, of_kind, thread, bound], tracked);
        let opened =
            m.fx.declare("Opened", opened_ty, None, GlobalKind::Extern, false);
        let mut at = At {
            m,
            kind,
            atomic,
            local,
            sequential,
            opened,
            open: opened,
            close: opened,
            pass: opened,
            load: opened,
            store: opened,
            resolve: opened,
            work: opened,
            pick: opened,
        };

        // extern open: tracked function (kind: Kind) -> Opened(zero, kind,
        //     zero, zero);
        let kind_ty = at.m.fx.b.type_con(kind);
        let of_kind = at.m.fx.erased("kind", kind_ty);
        let kind_here = at.m.fx.var(0);
        let result = at.opened_of(kind_here);
        let ty = at.m.fx.b.tracked_pi(&[of_kind], result);
        at.open = at.tracked_extern("open", ty);

        // extern close: tracked function (kind: Kind, opened: Opened(zero,
        //     kind, zero, zero)) -> Nat;
        let kind_here = at.m.fx.var(0);
        let held = at.opened_of(kind_here);
        let taken = at.m.fx.many("opened", held);
        let result = at.m.nat();
        let ty = at.m.fx.b.tracked_pi(&[of_kind, taken], result);
        at.close = at.tracked_extern("close", ty);

        // extern pass: tracked function (kind: Kind, opened: Opened(zero,
        //     kind, zero, zero)) -> Opened(zero, kind, zero, zero);
        let kind_here = at.m.fx.var(1);
        let result = at.opened_of(kind_here);
        let ty = at.m.fx.b.tracked_pi(&[of_kind, taken], result);
        at.pass = at.tracked_extern("pass", ty);

        // extern load: function (at: u64) -> u64, and the others that run.
        at.load = at.runs("load", &["at"]);
        at.store = at.runs("store", &["at", "value"]);
        at.resolve = at.runs("resolve", &["value"]);
        at.work = at.runs("work", &["a"]);

        // pick = 0 function (b: Bool) -> Kind {
        //     match b { .yes { .Local } .no { .Atomic } }
        // };
        let boolean = at.m.fx.boolean;
        let bool_ty = at.m.fx.b.type_con(boolean);
        let b = at.m.fx.many("b", bool_ty);
        let kind_ty = at.m.fx.b.type_con(kind);
        let ty = at.m.fx.b.pi(&[b], kind_ty);
        let scrutinee = at.m.fx.var(0);
        let motive = at.m.fx.b.type_con(kind);
        let (yes, no) = (at.m.fx.ctor(local), at.m.fx.ctor(atomic));
        let branches = [(at.m.fx.yes, yes), (at.m.fx.no, no)];
        let matched = at.m.fx.b.match_on(scrutinee, boolean, motive, &branches);
        let bool_ty = at.m.fx.b.type_con(boolean);
        let body = at.m.fx.with_eq(matched, bool_ty);
        let value = at.m.fx.b.lam(&[b], body);
        at.pick = at.m.fx.define("pick", ty, value, true);

        let builtins = at.m.fx.b.signature.builtins_mut();
        builtins.opened = Some(opened);
        builtins.kind = Some(kind);
        builtins.kind_atomic = Some(atomic);
        builtins.kind_sequential = Some(sequential);
        builtins.instructions[0] = Some(at.load);
        builtins.instructions[1] = Some(at.store);
        builtins.resolve = Some(at.resolve);
        at
    }

    /// A tracked declaration that takes or gives an `Opened`, a token: a
    /// call of it is no term (rule 6 of `lang.md` 1.3).
    fn tracked_extern(&mut self, name: &str, ty: TermId) -> GlobalId {
        let id = self.m.fx.declare(name, ty, None, GlobalKind::Extern, false);
        self.action(id);
        id
    }

    /// Says the global is an action in the table of actions.
    fn action(&mut self, id: GlobalId) {
        if self.m.fx.b.signature.set_action(id).is_err() {
            panic!("the signature does not hold that global");
        }
    }

    /// `extern name: function (params: u64) -> u64`, which runs.
    fn runs(&mut self, name: &str, params: &[&str]) -> GlobalId {
        let mut binders = Vec::with_capacity(params.len());
        for param in params {
            let word = self.m.word();
            binders.push(self.m.fx.many(param, word));
        }
        let result = self.m.word();
        self.m.extern_fn(name, &binders, result)
    }

    /// `Opened(zero, kind, zero, zero)`.
    fn opened_of(&mut self, kind: TermId) -> TermId {
        let zero = self.m.fx.zero;
        let (name, thread, bound) = (
            self.m.fx.ctor(zero),
            self.m.fx.ctor(zero),
            self.m.fx.ctor(zero),
        );
        self.m.fx.call(self.opened, &[name, kind, thread, bound])
    }

    /// The kind `kind`, under the names of `blk`.
    fn kind_of(&mut self, blk: &Blk, kind: K) -> TermId {
        match kind {
            K::Atomic => self.m.fx.ctor(self.atomic),
            K::Local => self.m.fx.ctor(self.local),
            K::Sequential => self.m.fx.ctor(self.sequential),
            K::Param => blk.var(&mut self.m, "kind"),
            K::Picked => {
                let flag = blk.var(&mut self.m, "flag");
                self.m.fx.call(self.pick, &[flag])
            }
        }
    }

    /// The term at `HERE` when `fault` says so.
    fn marked(&mut self, term: TermId, fault: bool) -> TermId {
        if fault { self.m.fx.here(term) } else { term }
    }

    /// One statement, bound under the names of `blk`.
    fn stmt(&mut self, blk: &mut Blk, stmt: Stmt, fault: bool) {
        match stmt {
            Stmt::Open(kind, name) => {
                let of = self.kind_of(blk, kind);
                let value = self.m.fx.call(self.open, &[of]);
                let of = self.kind_of(blk, kind);
                let ty = self.opened_of(of);
                blk.bind(name, Written::None, ty, value);
            }
            Stmt::Close(kind, name) => {
                let of = self.kind_of(blk, kind);
                let key = blk.var(&mut self.m, name);
                let value = self.m.fx.call(self.close, &[of, key]);
                let ty = self.m.nat();
                blk.bind("done", Written::None, ty, value);
            }
            Stmt::Pass(kind, from, to) => {
                let of = self.kind_of(blk, kind);
                let key = blk.var(&mut self.m, from);
                let value = self.m.fx.call(self.pass, &[of, key]);
                let of = self.kind_of(blk, kind);
                let ty = self.opened_of(of);
                blk.bind(to, Written::None, ty, value);
            }
            Stmt::Load | Stmt::Resolve | Stmt::Work => {
                let callee = match stmt {
                    Stmt::Load => self.load,
                    Stmt::Resolve => self.resolve,
                    _ => self.work,
                };
                let cell = blk.var(&mut self.m, "cell");
                let value = self.m.fx.call(callee, &[cell]);
                self.value(blk, value, fault);
            }
            Stmt::Store => {
                let (cell, again) = (blk.var(&mut self.m, "cell"), blk.var(&mut self.m, "cell"));
                let value = self.m.fx.call(self.store, &[cell, again]);
                self.value(blk, value, fault);
            }
            Stmt::Match => {
                let flag = blk.var(&mut self.m, "flag");
                let motive = self.m.word();
                let (yes, no) = (blk.var(&mut self.m, "cell"), blk.var(&mut self.m, "cell"));
                let boolean = self.m.fx.boolean;
                let branches = [(self.m.fx.yes, yes), (self.m.fx.no, no)];
                let matched = self.m.fx.b.match_on(flag, boolean, motive, &branches);
                let matched = self.marked(matched, fault);
                let ty = self.m.fx.b.type_con(boolean);
                let value = self.m.fx.with_eq(matched, ty);
                self.value(blk, value, false);
            }
            Stmt::Loop => {
                // The body stands under the name of the loop too.
                let cell = self.m.fx.var(blk.ix("cell") + 1);
                let result = self.m.word();
                let value = self
                    .m
                    .fx
                    .loop_fix("loop", &[], result, cell, Unfold::Transparent);
                self.value(blk, value, fault);
            }
        }
    }

    /// `v: u64 = value`.
    fn value(&mut self, blk: &mut Blk, value: TermId, fault: bool) {
        let value = self.marked(value, fault);
        let word = self.m.word();
        blk.bind("v", Written::None, word, value);
    }

    /// `f = function (cell: u64, flag: Bool) -> u64 { stmts; cell }`, with
    /// what `shape` adds, and the statement of the number `fault` at `HERE`.
    pub fn program(mut self, shape: Shape, stmts: &[Stmt], fault: Option<usize>) -> Case {
        let mut params = Vec::new();
        let mut names: Vec<&'static str> = Vec::new();
        if shape.kind {
            let kind_ty = self.m.fx.b.type_con(self.kind);
            params.push(self.m.fx.erased("kind", kind_ty));
            names.push("kind");
        }
        let word = self.m.word();
        params.push(self.m.fx.many("cell", word));
        names.push("cell");
        let boolean = self.m.fx.b.type_con(self.m.fx.boolean);
        params.push(self.m.fx.many("flag", boolean));
        names.push("flag");
        if let Some(kind) = shape.key {
            let of = self.kind_of(&Blk::new(&names), kind);
            let ty = self.opened_of(of);
            params.push(self.m.fx.many("key", ty));
            names.push("key");
        }
        let mut blk = Blk::new(&names);
        for (number, &stmt) in stmts.iter().enumerate() {
            self.stmt(&mut blk, stmt, fault == Some(number));
        }
        let tail = match shape.gives {
            Some((_, name)) => blk.var(&mut self.m, name),
            None => blk.var(&mut self.m, "cell"),
        };
        let body = blk.finish(&mut self.m, tail);
        // The result stands under the parameters.
        let result = match shape.gives {
            Some((kind, _)) => {
                let of = self.kind_of(&Blk::new(&names), kind);
                self.opened_of(of)
            }
            None => self.m.word(),
        };
        let f = self.m.func("f", &params, result, body);
        // It calls an action or holds a token, so it is one.
        self.action(f);
        self.m.case(f)
    }
}

impl At {
    /// `f = function (cell: u64, flag: Bool) -> u64 { v = match flag { .yes
    /// { yes } .no { no } }; cell }`, with `stmts` then `cell` in the branch
    /// `on_yes` names and `cell` alone in the other, and the statement of
    /// the number `fault` at `HERE`.
    fn branched(mut self, on_yes: bool, stmts: &[Stmt], fault: Option<usize>) -> Case {
        let names = ["cell", "flag"];
        let word = self.m.word();
        let cell = self.m.fx.many("cell", word);
        let boolean = self.m.fx.boolean;
        let bool_ty = self.m.fx.b.type_con(boolean);
        let flag = self.m.fx.many("flag", bool_ty);
        let mut blk = Blk::new(&names);
        for (number, &stmt) in stmts.iter().enumerate() {
            self.stmt(&mut blk, stmt, fault == Some(number));
        }
        let tail = blk.var(&mut self.m, "cell");
        let taken = blk.finish(&mut self.m, tail);
        let left = Blk::new(&names).var(&mut self.m, "cell");
        let (yes, no) = if on_yes { (taken, left) } else { (left, taken) };
        let scrutinee = Blk::new(&names).var(&mut self.m, "flag");
        let motive = self.m.word();
        let branches = [(self.m.fx.yes, yes), (self.m.fx.no, no)];
        let matched = self.m.fx.b.match_on(scrutinee, boolean, motive, &branches);
        let bool_ty = self.m.fx.b.type_con(boolean);
        let value = self.m.fx.with_eq(matched, bool_ty);
        let mut outer = Blk::new(&names);
        let word = self.m.word();
        outer.bind("v", Written::None, word, value);
        let tail = outer.var(&mut self.m, "cell");
        let body = outer.finish(&mut self.m, tail);
        let result = self.m.word();
        let f = self.m.func("f", &[cell, flag], result, body);
        self.action(f);
        self.m.case(f)
    }
}

/// `f`, with nothing added to it.
fn plain(stmts: &[Stmt], fault: Option<usize>) -> Case {
    At::new().program(Shape::default(), stmts, fault)
}

/// `open; load; <stmt>; close` at `kind`, with `stmt` at `HERE`, and its
/// counterpart `open; load; close; <stmt>`.
fn under_and_after(kind: K, stmt: Stmt) -> (Case, Case) {
    let (open, close) = (Stmt::Open(kind, "key"), Stmt::Close(kind, "key"));
    let broken = plain(&[open, Stmt::Load, stmt, close], Some(2));
    let kept = plain(&[open, Stmt::Load, close, stmt], None);
    (broken, kept)
}

// ---- what is refused ---------------------------------------------------------

#[test]
fn a_second_instruction_is_refused_and_one_after_the_close_passes() {
    let (broken, kept) = under_and_after(K::Atomic, Stmt::Store);
    broken.refused(Why::Atomic);
    kept.accepted();
}

#[test]
fn a_sequential_invariant_follows_the_same_rule() {
    let (broken, kept) = under_and_after(K::Sequential, Stmt::Store);
    broken.refused(Why::Atomic);
    kept.accepted();
}

#[test]
fn a_call_that_runs_is_refused_and_one_after_the_close_passes() {
    let (broken, kept) = under_and_after(K::Atomic, Stmt::Work);
    broken.refused(Why::Atomic);
    kept.accepted();
}

#[test]
fn a_match_that_chooses_a_branch_is_refused_and_one_after_the_close_passes() {
    let (broken, kept) = under_and_after(K::Atomic, Stmt::Match);
    broken.refused(Why::Atomic);
    kept.accepted();
}

#[test]
fn a_loop_is_refused_and_one_after_the_close_passes() {
    let (broken, kept) = under_and_after(K::Atomic, Stmt::Loop);
    broken.refused(Why::Atomic);
    kept.accepted();
}

/// A function that runs neither takes nor gives an `Opened` that follows
/// the rule: one that gives one back is refused where it is declared,
/// whatever its body (`lang.md` 4.8).
#[test]
fn a_function_that_runs_and_gives_the_opened_back_is_refused() {
    let shape = Shape {
        gives: Some((K::Atomic, "key")),
        ..Shape::default()
    };
    let open = Stmt::Open(K::Atomic, "key");
    let broken = At::new().program(shape, &[open, Stmt::Load, Stmt::Store], Some(2));
    broken.refused_for(Why::Atomic);
    let kept = At::new().program(shape, &[open, Stmt::Load], None);
    kept.refused_for(Why::Atomic);
}

/// And one that takes one among its binders is refused there too.
#[test]
fn a_function_that_runs_and_takes_an_opened_is_refused() {
    let shape = Shape {
        key: Some(K::Atomic),
        ..Shape::default()
    };
    let close = Stmt::Close(K::Atomic, "key");
    let broken = At::new().program(shape, &[Stmt::Load, Stmt::Store, close], Some(1));
    broken.refused_for(Why::Atomic);
    let kept = At::new().program(shape, &[Stmt::Load, close, Stmt::Store], None);
    kept.refused_for(Why::Atomic);
}

/// An `Opened` whose kind is a parameter may be one of an `.Atomic`
/// invariant, so it follows the rule.
#[test]
fn an_opened_of_a_kind_that_is_a_parameter_follows_the_rule() {
    let shape = Shape {
        kind: true,
        ..Shape::default()
    };
    let (open, close) = (Stmt::Open(K::Param, "key"), Stmt::Close(K::Param, "key"));
    let broken = At::new().program(shape, &[open, Stmt::Load, Stmt::Store, close], Some(2));
    broken.refused(Why::Atomic);
    let kept = At::new().program(shape, &[open, Stmt::Load, close, Stmt::Store], None);
    kept.accepted();
}

/// A call that takes an `Opened` and gives one in its place leaves the
/// invariant open: the instruction before it still counts.
#[test]
fn an_opened_passed_through_a_tracked_call_keeps_its_count() {
    let open = Stmt::Open(K::Atomic, "key");
    let pass = Stmt::Pass(K::Atomic, "key", "again");
    let close = Stmt::Close(K::Atomic, "again");
    let broken = plain(&[open, Stmt::Load, pass, Stmt::Store, close], Some(3));
    broken.refused(Why::Atomic);
    let kept = plain(&[open, Stmt::Load, pass, close, Stmt::Store], None);
    kept.accepted();
}

/// An invariant opened inside another leaves the outer one open across
/// what it admits: the two share one instruction.
#[test]
fn an_invariant_opened_inside_another_shares_its_instruction() {
    let (outer, inner) = (Stmt::Open(K::Atomic, "key"), Stmt::Open(K::Atomic, "low"));
    let (shut, done) = (Stmt::Close(K::Atomic, "low"), Stmt::Close(K::Atomic, "key"));
    let broken = plain(
        &[outer, inner, Stmt::Load, shut, Stmt::Store, done],
        Some(4),
    );
    broken.refused(Why::Atomic);
    let kept = plain(&[outer, inner, Stmt::Load, shut, done, Stmt::Store], None);
    kept.accepted();
}

// ---- what stands ---------------------------------------------------------------

#[test]
fn one_instruction_stands_with_tracked_calls_around_it() {
    let stmts = [
        Stmt::Open(K::Atomic, "key"),
        Stmt::Pass(K::Atomic, "key", "second"),
        Stmt::Load,
        Stmt::Pass(K::Atomic, "second", "third"),
        Stmt::Close(K::Atomic, "third"),
    ];
    plain(&stmts, None).accepted();
}

/// `resolve` runs and compiles to nothing, so it is not counted, before the
/// instruction or after it.
#[test]
fn resolve_stands_beside_the_one_instruction() {
    let stmts = [
        Stmt::Open(K::Atomic, "key"),
        Stmt::Resolve,
        Stmt::Load,
        Stmt::Resolve,
        Stmt::Close(K::Atomic, "key"),
    ];
    plain(&stmts, None).accepted();
}

/// Nothing has to find a `.Local` invariant closed, so its `Opened` is held
/// across any number of instructions and whatever else runs.
#[test]
fn a_local_invariant_is_held_across_several_instructions() {
    let stmts = [
        Stmt::Open(K::Local, "key"),
        Stmt::Load,
        Stmt::Work,
        Stmt::Store,
        Stmt::Match,
        Stmt::Loop,
        Stmt::Close(K::Local, "key"),
    ];
    plain(&stmts, None).accepted();
}

/// An `.Atomic` invariant is opened and closed while a `.Local` one is
/// open, each time around one instruction.
#[test]
fn an_atomic_invariant_is_opened_twice_inside_a_local_one() {
    let stmts = [
        Stmt::Open(K::Local, "key"),
        Stmt::Open(K::Atomic, "low"),
        Stmt::Load,
        Stmt::Close(K::Atomic, "low"),
        Stmt::Work,
        Stmt::Open(K::Atomic, "low"),
        Stmt::Store,
        Stmt::Close(K::Atomic, "low"),
        Stmt::Close(K::Local, "key"),
    ];
    plain(&stmts, None).accepted();
}

/// What runs before the `open` is not under the invariant.
#[test]
fn what_runs_before_the_open_is_not_under_the_invariant() {
    let stmts = [
        Stmt::Load,
        Stmt::Work,
        Stmt::Open(K::Atomic, "key"),
        Stmt::Store,
        Stmt::Close(K::Atomic, "key"),
    ];
    plain(&stmts, None).accepted();
}

/// A branch reads what its `match` refines: under `.yes` the kind is
/// `pick(.yes)`, `.Local`, whose `Opened` is held across two instructions,
/// and under `.no` it is `.Atomic`, which admits one (`lang.md` 2.6, 4.8).
#[test]
fn the_kind_of_an_opened_is_read_where_a_branch_refines_it() {
    let stmts = [
        Stmt::Open(K::Picked, "key"),
        Stmt::Load,
        Stmt::Store,
        Stmt::Close(K::Picked, "key"),
    ];
    At::new().branched(true, &stmts, None).accepted();
    At::new()
        .branched(false, &stmts, Some(2))
        .refused(Why::Atomic);
}
