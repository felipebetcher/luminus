//! The program the tests of the four classes start from (`lang.md` 1.1): a
//! declared type of each class, `Option`, the `ghost type` `List`, a record of
//! bytes and a token, functions of each kind, and what a test needs beside
//! them: `Equal`, a `Bool` that runs, and three tracked declarations. A test
//! adds its definitions, says the kind of each and which are actions, and
//! asks the kernel about the whole program.
//!
//! The term a test breaks a rule with stands at `HERE`.

use std::collections::BTreeMap;

use lus_core::testing::Tokens;
use lus_kernel::{Refusal, Why, check_program};
use lus_term::check::{CheckInfo, Kind};
use lus_term::ids::{Class, CtorId, GlobalId, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::term::{Binder, PiClass, SOME_VALUE, Written};

/// The place of the one term a test breaks a rule with.
pub const HERE: Origin = Origin(7);

/// The fixture, and the answers of the checker a test gives with it.
pub struct Tk {
    /// The declarations of the four classes.
    pub t: Tokens,
    /// `Equal = type (T: Type, left: T, right: T) { Reflexivity: Self(left, left) }`.
    pub eq: TypeConId,
    /// `.Reflexivity`.
    pub refl: CtorId,
    /// `Bool = free type { Yes, No }`: a tag that runs.
    pub boolean: TypeConId,
    /// `.Yes`.
    pub yes: CtorId,
    /// `.No`.
    pub no: CtorId,
    /// `external freeze: tracked function (heap: Heap) -> Fact`: it takes a
    /// token and gives a fact.
    pub freeze: GlobalId,
    /// `external fresh: tracked function () -> Heap`: it gives a token.
    pub fresh: GlobalId,
    /// `external merge: tracked function (xs: tracked List(Heap), spare: Heap)
    /// -> Heap`: it takes a list of tokens.
    pub merge: GlobalId,
    kinds: BTreeMap<GlobalId, Kind>,
    may_not_end: Vec<GlobalId>,
}

impl Tk {
    /// The fixture, with the table of actions as the declarations make it:
    /// each function that takes or gives a token is one.
    pub fn new() -> Tk {
        let mut t = Tokens::new();
        let b = &mut t.b;
        // Eq = type (T: Type, left: T, right: T) { Reflexivity: Self(left, left) };
        let sort = b.sort();
        let ty = b.erased("T", sort);
        let ty_in_left = b.var(0);
        let left = b.erased("left", ty_in_left);
        let ty_in_right = b.var(1);
        let right = b.erased("right", ty_in_right);
        let eq = b.declare_type("Equal", &[ty, left], &[right]);
        let left_in_refl = b.var(0);
        let refl = b.declare_ctor(eq, "Reflexivity", &[], &[left_in_refl]);
        b.signature
            .builtins_mut()
            .set(Known::PreludeEqual, Found::Type(eq));
        // Bool = free type { Yes, No };
        let boolean = b.declare_type_of("Bool", &[], &[], Some(Class::Many));
        let yes = b.declare_ctor(boolean, "Yes", &[], &[]);
        let no = b.declare_ctor(boolean, "No", &[], &[]);
        // extern freeze: tracked function (heap: Heap) -> Fact;
        let heap = b.written(Written::None, "heap", t.heap_ty);
        let freeze_ty = b.tracked_pi(&[heap], t.fact_ty);
        let freeze = b.declare("freeze", freeze_ty);
        // extern fresh: tracked function () -> Heap;
        let fresh_ty = b.tracked_pi(&[], t.heap_ty);
        let fresh = b.declare("fresh", fresh_ty);
        // extern merge: tracked function (xs: tracked List(Heap), spare: Heap) -> Heap;
        let list = b.type_con(t.list);
        let heaps = b.app(list, &[t.heap_ty]);
        let xs = b.tracked("xs", heaps);
        let spare = b.written(Written::None, "spare", t.heap_ty);
        let merge_ty = b.tracked_pi(&[xs, spare], t.heap_ty);
        let merge = b.declare("merge", merge_ty);
        let mut tk = Tk {
            t,
            eq,
            refl,
            boolean,
            yes,
            no,
            freeze,
            fresh,
            merge,
            kinds: BTreeMap::new(),
            may_not_end: Vec::new(),
        };
        for id in [tk.t.spend, tk.t.renew, tk.t.join, freeze, fresh, merge] {
            tk.action(id);
        }
        // `u64` is the definition of a type, erased by its type (`lang.md`
        // 1.2): the table of kinds says so, as the checker's does.
        tk.kind(tk.t.u64, Kind::Erased);
        tk
    }

    // ---- terms -------------------------------------------------------------

    /// The same node again, at `HERE`.
    pub fn here(&mut self, term: TermId) -> TermId {
        let Some(node) = self.t.b.store.term(term) else {
            panic!("the store does not hold that term");
        };
        self.t.b.add_at(node, HERE)
    }

    pub fn var(&mut self, ix: u32) -> TermId {
        self.t.b.var(ix)
    }

    pub fn lit(&mut self, value: u64) -> TermId {
        self.t.b.u64_lit(value)
    }

    /// A binder with nothing written: it has the class of its type.
    pub fn plain(&mut self, name: &str, ty: TermId) -> Binder {
        self.t.b.written(Written::None, name, ty)
    }

    /// A binder whose type is written `ghost T`.
    pub fn ghost(&mut self, name: &str, ty: TermId) -> Binder {
        self.t.b.written(Written::Ghost, name, ty)
    }

    /// A binder whose type is written `tracked T`.
    pub fn tracked(&mut self, name: &str, ty: TermId) -> Binder {
        self.t.b.tracked(name, ty)
    }

    /// `Bool`.
    pub fn bool_ty(&mut self) -> TermId {
        self.t.b.type_con(self.boolean)
    }

    /// `Equal(ty, left, right)`.
    pub fn eq_of(&mut self, ty: TermId, left: TermId, right: TermId) -> TermId {
        let head = self.t.b.type_con(self.eq);
        self.t.b.app(head, &[ty, left, right])
    }

    /// `.Reflexivity`, of `Equal(ty, value, value)`.
    pub fn refl_of(&mut self, ty: TermId, value: TermId) -> TermId {
        let head = self.t.b.ctor(self.refl);
        self.t.b.app(head, &[ty, value])
    }

    /// `.Some(value)`, of `Option(ty)`.
    pub fn some_of(&mut self, ty: TermId, value: TermId) -> TermId {
        let head = self.t.b.ctor(self.t.some);
        self.t.b.app(head, &[ty, value])
    }

    /// `.Nil`, of `List(ty)`.
    pub fn nil_of(&mut self, ty: TermId) -> TermId {
        let head = self.t.b.ctor(self.t.nil);
        self.t.b.app(head, &[ty])
    }

    /// `.Prepend(head, tail)`, of `List(ty)`.
    pub fn cons_of(&mut self, ty: TermId, head: TermId, tail: TermId) -> TermId {
        let ctor = self.t.b.ctor(self.t.cons);
        self.t.b.app(ctor, &[ty, head, tail])
    }

    /// A call of a global with every argument.
    pub fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        self.t.call(global, args)
    }

    /// `name: ty = value; body`, with `written` at the head of `ty`.
    pub fn binding(
        &mut self,
        written: Written,
        name: &str,
        ty: TermId,
        value: TermId,
        body: TermId,
    ) -> TermId {
        self.t.b.let_written(written, name, ty, value, body)
    }

    /// A `match` on a value of the type `ty`, the former `type_con` applied
    /// to its arguments, with each branch given the equation between the
    /// scrutinee and what it is taken apart into (`lang.md` 2.6).
    pub fn match_on(
        &mut self,
        scrutinee: TermId,
        type_con: TypeConId,
        ty: TermId,
        motive: TermId,
        branches: &[(CtorId, TermId)],
    ) -> TermId {
        let matched = self.t.b.match_on(scrutinee, type_con, motive, branches);
        crate::fixture::with_eq(&mut self.t.b, matched, ty)
    }

    /// A `match` on a `Bool`.
    pub fn by_cases(
        &mut self,
        scrutinee: TermId,
        motive: TermId,
        yes: TermId,
        no: TermId,
    ) -> TermId {
        let ty = self.bool_ty();
        let branches = [(self.yes, yes), (self.no, no)];
        self.match_on(scrutinee, self.boolean, ty, motive, &branches)
    }

    // ---- definitions and the answers of the checker --------------------------

    /// `name = function (binders) -> result { body };` of the kind `kind`:
    /// written `tracked function` for a tracked one, and with nothing
    /// written otherwise. The table of kinds says `kind`.
    pub fn function(
        &mut self,
        name: &str,
        binders: &[Binder],
        result: TermId,
        body: TermId,
        kind: Kind,
    ) -> GlobalId {
        let class = match kind {
            Kind::Tracked => PiClass::Tracked,
            Kind::Runs | Kind::Erased => PiClass::Computed,
        };
        self.function_of(name, binders, result, body, class, kind)
    }

    /// The same, with the class of the function type and the entry of the
    /// table of kinds each given.
    pub fn function_of(
        &mut self,
        name: &str,
        binders: &[Binder],
        result: TermId,
        body: TermId,
        class: PiClass,
        kind: Kind,
    ) -> GlobalId {
        let ty = self.t.b.pi_of(binders, result, class);
        let value = self.t.b.lam(binders, body);
        self.define(name, ty, value, kind)
    }

    /// `name: ty = body;`, with its entry in the table of kinds.
    pub fn define(&mut self, name: &str, ty: TermId, body: TermId, kind: Kind) -> GlobalId {
        let id = self.t.b.define(name, ty, body);
        self.kinds.insert(id, kind);
        id
    }

    /// Says the global is of that kind in the table of kinds.
    pub fn kind(&mut self, id: GlobalId, kind: Kind) {
        self.kinds.insert(id, kind);
    }

    /// Says the global is an action in the table of actions.
    pub fn action(&mut self, id: GlobalId) {
        if self.t.b.signature.set_action(id).is_err() {
            panic!("the signature does not hold that global");
        }
    }

    /// Says the global may not end in the table of what may not end.
    pub fn may_not_end(&mut self, id: GlobalId) {
        self.may_not_end.push(id);
    }

    /// The answers a test gives: the kinds as it said them, with every
    /// declaration one that runs, and no parameter marked positive.
    pub fn info(&self) -> CheckInfo {
        let store = &self.t.b.store;
        let signature = &self.t.b.signature;
        let globals = signature.global_count();
        let kind = |index| {
            self.kinds
                .get(&GlobalId::new(index))
                .copied()
                .unwrap_or_default()
        };
        let positive_params = (0..signature.type_con_count())
            .map(|index| {
                let params = signature
                    .type_con(TypeConId::new(index))
                    .map_or(0, |decl| store.telescope_len(decl.own_params));
                vec![false; params as usize]
            })
            .collect();
        CheckInfo {
            erased: (0..globals).map(kind).collect(),
            may_not_end: (0..globals)
                .map(|index| self.may_not_end.contains(&GlobalId::new(index)))
                .collect(),
            positive_params,
            ..CheckInfo::default()
        }
    }

    /// What the kernel says of the whole program, declarations included, in
    /// the order they were declared.
    pub fn run(&self) -> Result<(), Vec<Refusal>> {
        let globals: Vec<GlobalId> = (0..self.t.b.signature.global_count())
            .map(GlobalId::new)
            .collect();
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| self.t.b.text(name) == SOME_VALUE;
        // The definition named `main` is `main` (`lang.md` 4.2).
        let mains: Vec<GlobalId> = globals
            .iter()
            .copied()
            .filter(|id| {
                let decl = self.t.b.signature.global(*id);
                decl.is_some_and(|decl| self.t.b.text(decl.name) == "main")
            })
            .collect();
        // The error the writer is shown is what the refusal says; these
        // tests read where and why the kernel stopped.
        check_program(
            &self.t.b.store,
            &self.t.b.signature,
            &self.info(),
            &globals,
            &some_value,
            &mains,
        )
        .map_err(|refusals| {
            refusals
                .into_iter()
                .map(|refusal| Refusal {
                    error: None,
                    ..refusal
                })
                .collect()
        })
    }

    /// The kernel says yes.
    pub fn accepted(&self) {
        assert_eq!(self.run(), Ok(()));
    }

    /// The kernel refuses `global`, at `HERE`, for that reason, and nothing
    /// else.
    pub fn refused(&self, global: GlobalId, why: Why) {
        let expected = Refusal {
            origin: HERE,
            global,
            why,
            error: None,
        };
        assert_eq!(self.run(), Err(vec![expected]));
    }

    /// The kernel refuses `global` for that reason, at whatever place, and
    /// nothing else.
    pub fn refused_for(&self, global: GlobalId, why: Why) {
        let found = self.run().map_err(|refusals| {
            refusals
                .iter()
                .map(|refusal| (refusal.global, refusal.why))
                .collect::<Vec<_>>()
        });
        assert_eq!(found, Err(vec![(global, why)]));
    }
}
