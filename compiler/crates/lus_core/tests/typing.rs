//! Typing of core terms, on terms made by hand with
//! `lus_core::testing`.
//!
//! A type is shown by quoting it and printing it under the names of the scope,
//! so that each test reads like the program it stands for. `Folded` keeps
//! every call as it was written; `Unfolded` forces at every node, which is how
//! a test sees what a branch taught the context.
//!
//! The classes the passes read here are those of `lang.md` 1.3, rule 2: `Nat`
//! is `0`, a `u64` declared `* Type` is `*`, a `Heap` declared `1 Type` is
//! `1`, and a variable of bare `Type` is not known and counts as `1`.

use lus_core::check::typing::{Entered, Locals, callee_binders, enter_branch, enter_branch_at};
use lus_core::check::typing::{class_above, class_at, field_type, leave_branch, type_of};
use lus_core::check::usage::check_body;
use lus_core::check::{CheckCode, CheckInfo};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Class, CtorId, GlobalId, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::print::{PrintOptions, print_open_term};
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::Place;
use lus_core::term::Written;
use lus_core::term::{Binder, BranchData, FixKind, MatchData, Range, SortClass, Term, Unfold};
use lus_core::testing::{Arm, Memory, Prelude};
use lus_core::value::Head;
use lus_core::value::Value;

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The prelude moved into a context, with a scope that typing and the printer
/// read together: one name for each binder.
struct Run {
    p: Prelude,
    cx: Cx,
    levels: LevelGraph,
    locals: Locals,
    scope: Vec<Name>,
}

impl Run {
    fn of(mut p: Prelude) -> Run {
        let levels = p.b.level_graph();
        let cx = p.b.take_cx();
        Run {
            p,
            cx,
            levels,
            locals: Locals::new(),
            scope: Vec::new(),
        }
    }

    /// The type of a term, or a test that fails.
    fn ty(&mut self, term: TermId) -> Value {
        ok(self.try_ty(term))
    }

    /// The type of a term, whatever the answer.
    fn try_ty(&mut self, term: TermId) -> Result<Value, CoreError> {
        type_of(&mut self.cx, &mut self.levels, &mut self.locals, term)
    }

    /// The type of a term in the surface syntax, with every call as it was
    /// written.
    fn type_text(&mut self, term: TermId) -> String {
        let value = self.ty(term);
        self.show(&value)
    }

    /// The type of a term with everything unfolded, which is what shows the
    /// local definitions a branch made.
    fn type_text_under_defs(&mut self, term: TermId) -> String {
        let value = self.ty(term);
        self.show_with(&value, QuoteMode::Unfolded)
    }

    fn show(&mut self, value: &Value) -> String {
        self.show_with(value, QuoteMode::Folded)
    }

    fn show_with(&mut self, value: &Value, mode: QuoteMode) -> String {
        let depth = self.locals.depth();
        let term = ok(quote(&mut self.cx, depth, value, mode));
        self.print(term)
    }

    /// A term in the surface syntax, under the names of the scope.
    fn print(&self, term: TermId) -> String {
        print_open_term(
            self.cx.store(),
            self.cx.signature(),
            &|name| self.p.b.text(name),
            &self.scope,
            term,
            PrintOptions::verbose(),
        )
    }

    /// Brings a variable into scope, with the type that term stands for.
    fn bind(&mut self, text: &str, ty: TermId) -> Lvl {
        let env = self.locals.env().clone();
        let value = ok(eval(&self.cx, &env, ty));
        self.bind_value(text, value)
    }

    /// The same, with the type as a value.
    fn bind_value(&mut self, text: &str, ty: Value) -> Lvl {
        let name = self.p.b.name(text);
        self.push(name, ty)
    }

    /// The same, with the name as the core carries it.
    fn push(&mut self, name: Name, ty: Value) -> Lvl {
        self.scope.push(name);
        self.locals.push_bound(ty)
    }

    /// The class a binder with that mark written on it and that type counts
    /// at, where the scope stands.
    fn class(&mut self, written: Written, ty: TermId) -> Class {
        let value = self.value(ty);
        ok(class_at(&self.cx, &self.locals, written, &value))
    }

    /// A use of the binder at a level, read where the scope now stands. It is
    /// how a test reads the same name at two depths.
    fn at(&mut self, level: Lvl) -> TermId {
        let Some(ix) = level.to_index(self.locals.depth()) else {
            panic!("that level is not in scope");
        };
        self.cx.store_mut().add(Term::Var(ix), Origin::CHECKER)
    }

    /// The value of a term where the scope stands.
    fn value(&mut self, term: TermId) -> Value {
        let env = self.locals.env().clone();
        ok(eval(&self.cx, &env, term))
    }

    /// The `match` a term is, and its branches.
    fn parts(&self, term: TermId) -> (MatchData, Vec<BranchData>) {
        let Some(Term::Match(id)) = self.cx.store().term(term) else {
            panic!("that term is no match");
        };
        let Some(data) = self.cx.store().match_data(id) else {
            panic!("the store lost the match");
        };
        let branches = self.cx.store().branches(data.branches).to_vec();
        (data, branches)
    }

    /// Goes into a branch and gives its fields the names the test wrote, so
    /// that what is printed inside the branch reads like the source.
    fn enter(&mut self, term: TermId, at: usize, names: &[&str]) -> Entered {
        let entered = ok(self.try_enter(term, at));
        for text in names {
            let name = self.p.b.name(text);
            self.scope.push(name);
        }
        assert_eq!(
            self.scope.len(),
            self.locals.len(),
            "the names and the binders of the branch do not agree"
        );
        entered
    }

    /// The same, whatever the answer, through the twin that starts the count.
    fn try_enter(&mut self, term: TermId, at: usize) -> Result<Entered, CoreError> {
        let (data, branches) = self.parts(term);
        let Some(branch) = branches.get(at).copied() else {
            panic!("the match has no branch there");
        };
        enter_branch(
            &mut self.cx,
            &mut self.levels,
            &mut self.locals,
            data,
            branch,
        )
    }

    /// The same, from a depth a caller already reached.
    fn try_enter_at(&mut self, term: TermId, at: usize, rec: u32) -> Result<Entered, CoreError> {
        let (data, branches) = self.parts(term);
        let Some(branch) = branches.get(at).copied() else {
            panic!("the match has no branch there");
        };
        enter_branch_at(
            &mut self.cx,
            &mut self.levels,
            &mut self.locals,
            data,
            branch,
            rec,
        )
    }

    fn leave(&mut self, entered: Entered) {
        let len = entered.locals;
        leave_branch(&mut self.cx, &mut self.locals, entered);
        self.scope.truncate(len);
    }
}

// ---- the fixture ------------------------------------------------------------

/// `Vect(A: Type)` indexed by a `Nat`, with `vnil` and `vcons`: a type whose
/// constructor has parameters, fields and a result index.
struct Vect {
    type_con: TypeConId,
    vnil: CtorId,
    vcons: CtorId,
}

fn declare_vect(p: &mut Prelude) -> Vect {
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let a_param = p.b.erased("A", sort);
    let n_index = p.b.written(Written::None, "n", nat_ty);
    let type_con = p.b.declare_type("Vect", &[a_param], &[n_index]);

    // vnil : Vect(A, zero); the index stands under the parameters.
    let zero = p.b.ctor(p.zero);
    let vnil = p.b.declare_ctor(type_con, "vnil", &[], &[zero]);

    // vcons(k: Nat, head: A, tail: Vect(A, k)) : Vect(A, succ(k))
    let k = p.b.written(Written::None, "k", nat_ty);
    // Under [A, k]: `A` is index 1.
    let a_in_head = p.b.var(1);
    let head = p.b.written(Written::None, "head", a_in_head);
    // Under [A, k, head]: `A` is index 2 and `k` is index 1.
    let vect = p.b.type_con(type_con);
    let a_in_tail = p.b.var(2);
    let k_in_tail = p.b.var(1);
    let tail_ty = p.b.app(vect, &[a_in_tail, k_in_tail]);
    let tail = p.b.written(Written::None, "tail", tail_ty);
    // Under [A, k, head, tail]: `k` is index 2.
    let succ = p.b.ctor(p.succ);
    let k_in_result = p.b.var(2);
    let index = p.b.app(succ, &[k_in_result]);
    let vcons =
        p.b.declare_ctor(type_con, "vcons", &[k, head, tail], &[index]);

    Vect {
        type_con,
        vnil,
        vcons,
    }
}

/// A tuple type `(* len: Nat, 1 data: Vect(Nat, len))`: the type of its second
/// field mentions its first.
fn vector_tuple(p: &mut Prelude, vect: &Vect) -> TermId {
    let nat_ty = p.nat_ty;
    let len = p.b.written(Written::None, "len", nat_ty);
    let head = p.b.type_con(vect.type_con);
    let nat = p.b.type_con(p.nat);
    // Under [len]: `len` is index 0.
    let len_in_ty = p.b.var(0);
    let data_ty = p.b.app(head, &[nat, len_in_ty]);
    let data = p.b.written(Written::Once, "data", data_ty);
    p.b.tuple_ty(&[len, data])
}

// ---- one rule for each form -------------------------------------------------

#[test]
fn a_variable_has_the_type_its_binder_gave_it() {
    let p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let mut run = Run::of(p);
    let level = run.bind("n", nat_ty);
    let term = run.at(level);
    assert_eq!(run.type_text(term), "Nat");
}

#[test]
fn a_variable_that_no_binder_holds_is_an_error() {
    let p = Prelude::new(true);
    let mut run = Run::of(p);
    let term = run
        .cx
        .store_mut()
        .add(Term::Var(lus_core::ids::Ix(0)), Origin::CHECKER);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::BadId));
}

#[test]
fn a_global_has_the_type_it_was_declared_with() {
    let mut p = Prelude::new(true);
    let add = p.b.global(p.add);
    let mut run = Run::of(p);
    assert_eq!(run.type_text(add), "function (a: Nat, b: Nat) -> Nat");
}

#[test]
fn a_type_former_is_a_function_of_its_parameters_and_its_indices() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat = p.b.type_con(p.nat);
    let term = p.b.type_con(vect.type_con);
    let mut run = Run::of(p);
    // `Nat` takes neither, so it is a sort on its own.
    assert_eq!(run.type_text(nat), "Type");
    assert_eq!(run.type_text(term), "function (A: 0 Type, n: Nat) -> Type");
}

#[test]
fn a_constructor_takes_the_parameters_of_its_type_and_then_its_fields() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let vnil = p.b.ctor(vect.vnil);
    let vcons = p.b.ctor(vect.vcons);
    let zero = p.b.ctor(p.zero);
    let mut run = Run::of(p);
    // The parameters are erased and implicit, and the result is the type
    // applied to them and to the constructor's own indices.
    assert_eq!(run.type_text(vnil), "function (A: 0 Type) -> Vect(A, 0)");
    assert_eq!(
        run.type_text(vcons),
        "function (A: 0 Type, k: Nat, head: A, tail: Vect(A, k)) -> Vect(A, succ(k))"
    );
    // A constructor with no parameter and no field is not a function at all.
    assert_eq!(run.type_text(zero), "Nat");
}

#[test]
fn the_indices_of_a_constructor_may_repeat_a_parameter() {
    // Eq(A: Type, a: A) indexed by an A, with refl : Eq(A, a, a).
    let mut p = Prelude::new(true);
    let sort = p.b.sort();
    let a_param = p.b.erased("A", sort);
    // Under [A]: `A` is index 0.
    let a_ty = p.b.var(0);
    let a_value = p.b.erased("a", a_ty);
    // The index stands under the parameters: `A` is index 1.
    let a_ty_again = p.b.var(1);
    let b_index = p.b.written(Written::None, "b", a_ty_again);
    let eq = p.b.declare_type("Eq", &[a_param, a_value], &[b_index]);
    let a_in_result = p.b.var(0);
    let refl = p.b.declare_ctor(eq, "refl", &[], &[a_in_result]);
    let term = p.b.ctor(refl);
    let mut run = Run::of(p);
    assert_eq!(
        run.type_text(term),
        "function (A: 0 Type, a: 0 A) -> Eq(A, a, a)"
    );
}

#[test]
fn a_constructor_the_signature_does_not_hold_is_an_error() {
    let p = Prelude::new(true);
    let mut run = Run::of(p);
    let term = run
        .cx
        .store_mut()
        .add(Term::Ctor(CtorId::new(99)), Origin::CHECKER);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::BadId));
}

#[test]
fn a_call_gives_the_result_under_the_arguments_it_was_given() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    // replicate: function (A: Type, * n: Nat, * value: A) -> Vect(A, n)
    let sort = p.b.sort();
    let a = p.b.erased("A", sort);
    let nat_ty = p.nat_ty;
    let n = p.b.written(Written::None, "n", nat_ty);
    let a_in_value = p.b.var(1);
    let value = p.b.written(Written::None, "value", a_in_value);
    let head = p.b.type_con(vect.type_con);
    let a_in_result = p.b.var(2);
    let n_in_result = p.b.var(1);
    let applied = p.b.app(head, &[a_in_result, n_in_result]);
    let ty = p.b.pi(&[a, n, value], applied);
    let replicate = p.b.define("replicate", ty, ty);

    let nat = p.b.type_con(p.nat);
    let three = p.b.nat_lit(3);
    let zero = p.b.ctor(p.zero);
    let call = p.call(replicate, &[nat, three, zero]);
    let mut run = Run::of(p);
    // The result mentions `n`, so it is the argument that was passed.
    assert_eq!(run.type_text(call), "Vect(Nat, 3)");
}

#[test]
fn a_call_of_something_that_is_no_function_is_malformed() {
    let mut p = Prelude::new(true);
    let zero = p.b.ctor(p.zero);
    let one = p.b.nat_lit(1);
    let call = p.b.app(zero, &[one]);
    let mut run = Run::of(p);
    assert_eq!(run.try_ty(call).err(), Some(CoreError::Malformed));
}

#[test]
fn a_call_with_the_wrong_number_of_arguments_is_an_arity_error() {
    let mut p = Prelude::new(true);
    let one = p.b.nat_lit(1);
    let call = p.call(p.add, &[one]);
    let mut run = Run::of(p);
    assert_eq!(run.try_ty(call).err(), Some(CoreError::Arity));
}

#[test]
fn a_lambda_is_the_function_type_of_its_telescope() {
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let a = p.b.written(Written::None, "a", nat_ty);
    let b = p.b.written(Written::Once, "b", nat_ty);
    // The body is the second parameter, so the result type is `Nat`.
    let body = p.b.var(0);
    let lam = p.b.lam(&[a, b], body);
    let mut run = Run::of(p);
    assert_eq!(run.type_text(lam), "function (a: Nat, b: 1 Nat) -> Nat");
}

#[test]
fn the_result_of_a_lambda_may_mention_its_own_parameters() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let sort = p.b.sort();
    let a = p.b.erased("A", sort);
    let nat_ty = p.nat_ty;
    let n = p.b.written(Written::None, "n", nat_ty);
    // A parameter of type `Vect(A, n)`, given back: the result mentions both.
    let head = p.b.type_con(vect.type_con);
    let a_in_ty = p.b.var(1);
    let n_in_ty = p.b.var(0);
    let vect_ty = p.b.app(head, &[a_in_ty, n_in_ty]);
    let items = p.b.written(Written::None, "items", vect_ty);
    let body = p.b.var(0);
    let lam = p.b.lam(&[a, n, items], body);
    let mut run = Run::of(p);
    assert_eq!(
        run.type_text(lam),
        "function (A: 0 Type, n: Nat, items: Vect(A, n)) -> Vect(A, n)"
    );
}

#[test]
fn a_let_is_transparent_in_its_body() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let three = p.b.nat_lit(3);
    // let n: Nat = 3; let items: Vect(Nat, n) = vnil(Nat); items;
    let head = p.b.type_con(vect.type_con);
    let nat = p.b.type_con(p.nat);
    // Under [n]: `n` is index 0.
    let n_in_ty = p.b.var(0);
    let items_ty = p.b.app(head, &[nat, n_in_ty]);
    let vnil = p.b.ctor(vect.vnil);
    let nat_again = p.b.type_con(p.nat);
    let empty = p.b.app(vnil, &[nat_again]);
    // Under [n, items]: `items` is index 0.
    let use_items = p.b.var(0);
    let inner = p.b.let_in("items", items_ty, empty, use_items);
    let term = p.b.let_in("n", nat_ty, three, inner);
    let mut run = Run::of(p);
    // The type of the body is the declared type of `items`, with `n` in force.
    assert_eq!(run.type_text(term), "Vect(Nat, 3)");
}

#[test]
fn a_tuple_carries_the_type_it_was_written_with() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let zero = p.b.ctor(p.zero);
    let vnil = p.b.ctor(vect.vnil);
    let nat = p.b.type_con(p.nat);
    let empty = p.b.app(vnil, &[nat]);
    let tuple = p.b.tuple(tuple_ty, &[zero, empty]);
    let mut run = Run::of(p);
    // The printer names the tuple so that the type it writes is valid
    // Luminus: the second field is read through that name.
    assert_eq!(run.type_text(tuple), "(len: Nat, data: 1 Vect(Nat, len))");
    // A tuple type is a type.
    assert_eq!(run.type_text(tuple_ty), "Type");
}

#[test]
fn a_projection_reads_a_field_under_the_fields_before_it() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let mut run = Run::of(p);
    let level = run.bind("v", tuple_ty);
    let base = run.at(level);
    let len = run.p.b.name("len");
    let first = run
        .cx
        .store_mut()
        .add(Term::Proj(base, 0, len), Origin::CHECKER);
    let data = run.p.b.name("data");
    let second = run
        .cx
        .store_mut()
        .add(Term::Proj(base, 1, data), Origin::CHECKER);
    assert_eq!(run.type_text(first), "Nat");
    // The type of the second field mentions the first, as a projection.
    assert_eq!(run.type_text(second), "Vect(Nat, v.len)");

    // A field past the last one is a term that cannot be.
    let past = run
        .cx
        .store_mut()
        .add(Term::Proj(base, 7, data), Origin::CHECKER);
    assert_eq!(run.try_ty(past).err(), Some(CoreError::Malformed));
}

#[test]
fn a_projection_of_a_type_with_one_constructor_stands_under_its_parameters() {
    let mut p = Prelude::new(true);
    let pair = p.b.type_con(p.pair);
    let nat = p.b.type_con(p.nat);
    let sort = p.b.sort();
    let pair_ty = p.b.app(pair, &[nat, sort]);
    let mut run = Run::of(p);
    let level = run.bind("small", pair_ty);
    let base = run.at(level);
    let first_name = run.p.b.name("first");
    let first = run
        .cx
        .store_mut()
        .add(Term::Proj(base, 0, first_name), Origin::CHECKER);
    let second_name = run.p.b.name("second");
    let second = run
        .cx
        .store_mut()
        .add(Term::Proj(base, 1, second_name), Origin::CHECKER);
    assert_eq!(run.type_text(first), "Nat");
    assert_eq!(run.type_text(second), "Type");
}

#[test]
fn a_projection_of_a_type_with_more_than_one_constructor_is_malformed() {
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let name = p.b.name("first");
    let term = p.b.add(Term::Proj(three, 0, name));
    let mut run = Run::of(p);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::Malformed));
}

#[test]
fn a_local_function_is_the_function_type_of_its_telescope() {
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let a = p.b.written(Written::None, "a", nat_ty);
    let b = p.b.written(Written::None, "b", nat_ty);
    // Inside the body the scope is [a, b, again]: the function is index 0.
    let body = p.b.var(1);
    let fix = p.b.fix("again", &[a, b], nat_ty, body, Unfold::Transparent);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let call = p.b.app(fix, &[one, two]);
    let mut run = Run::of(p);
    assert_eq!(run.type_text(fix), "function (a: Nat, b: Nat) -> Nat");
    assert_eq!(run.type_text(call), "Nat");

    // The self name inside the body has the type of the function itself: the
    // body stands under the binders and then under the function.
    let pi = run.ty(fix);
    run.bind("x", nat_ty);
    run.bind("y", nat_ty);
    let itself = run.bind_value("again", pi);
    let term = run.at(itself);
    assert_eq!(run.type_text(term), "function (a: Nat, b: Nat) -> Nat");
}

#[test]
fn a_function_of_no_parameter_has_a_function_type_and_its_call_the_result() {
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let body = p.b.nat_lit(1);
    // `function () { 1; }` is a function of no parameter (`lang.md` 2.3), and
    // `(function () { 1; })()` is a call of it.
    let lam = p.b.lam(&[], body);
    let call = p.b.app(lam, &[]);
    // A local function of no parameter is a function too, and `()` calls it.
    let fix = p.b.fix("now", &[], nat_ty, body, Unfold::Transparent);
    let fix_call = p.b.app(fix, &[]);
    // A `loop` of no state is another thing: it is called where it is
    // written (`lang.md` 2.14), so it is a value of its result type.
    let looped =
        p.b.fix_of_kind("now", FixKind::Loop, &[], nat_ty, body, Unfold::Transparent);
    let mut run = Run::of(p);
    assert_eq!(run.type_text(lam), "function () -> Nat");
    assert_eq!(run.type_text(call), "Nat");
    assert_eq!(run.type_text(fix), "function () -> Nat");
    assert_eq!(run.type_text(fix_call), "Nat");
    assert_eq!(run.type_text(looped), "Nat");
}

#[test]
fn a_sort_and_a_function_type_are_types() {
    let mut p = Prelude::new(true);
    let sort = p.b.sort();
    let nat_ty = p.nat_ty;
    let a = p.b.written(Written::None, "a", nat_ty);
    let pi = p.b.pi(&[a], nat_ty);
    let mut run = Run::of(p);
    assert_eq!(run.type_text(sort), "Type");
    assert_eq!(run.type_text(pi), "Type");
}

#[test]
fn a_literal_has_the_type_the_checker_knows_by_name() {
    // `extern u64: Type;` of `machine.lus` and `extern Str: Type;` of
    // `effects.lus`: both are globals with no body, and the type of a literal
    // is the value of that global.
    let mut p = Prelude::new(true);
    let sort = p.b.sort();
    let u64_type =
        p.b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
    let sort = p.b.sort();
    let str_type = p.b.declare("Str", sort);
    p.b.signature.builtins_mut().u64_type = Some(u64_type);
    p.b.signature.builtins_mut().str_type = Some(str_type);
    let three = p.b.nat_lit(3);
    let word = p.b.u64_lit(7);
    let text = p.b.str_lit("hello");
    let mut run = Run::of(p);
    assert_eq!(run.type_text(three), "Nat");
    assert_eq!(run.type_text(word), "u64");
    // A string literal is a reader of static data (`lang.md` 2.11).
    assert_eq!(run.type_text(text), "Ref Const Str");
}

#[test]
fn a_literal_whose_type_the_checker_does_not_know_is_an_error() {
    let mut p = Prelude::new(false);
    let three = p.b.nat_lit(3);
    let word = p.b.u64_lit(7);
    let text = p.b.str_lit("hello");
    let mut run = Run::of(p);
    assert_eq!(run.try_ty(three).err(), Some(CoreError::BadId));
    assert_eq!(run.try_ty(word).err(), Some(CoreError::BadId));
    assert_eq!(run.try_ty(text).err(), Some(CoreError::BadId));
}

#[test]
fn a_metavariable_has_no_type_in_core() {
    let mut p = Prelude::new(true);
    let meta = p.b.meta(0);
    let mut run = Run::of(p);
    assert_eq!(run.try_ty(meta).err(), Some(CoreError::BadId));
}

// ---- `match` ----------------------------------------------------------------

/// `match n { zero => 0; succ(k) => k; }` on a variable `n: Nat`, with
/// `T: Type` and `v: Vect(T, n)` in scope around it. The scope is [T, n, v].
struct OnNat {
    run: Run,
    /// The `match`, whose motive is `Nat`.
    term: TermId,
    /// The level of `v`.
    v: Lvl,
    /// The level of `n`.
    n: Lvl,
}

fn on_nat() -> OnNat {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let head = p.b.type_con(vect.type_con);
    // Under [T, n]: `T` is index 1 and `n` is index 0.
    let t_in_ty = p.b.var(1);
    let n_in_ty = p.b.var(0);
    let v_ty = p.b.app(head, &[t_in_ty, n_in_ty]);
    // Under [T, n, v]: `n` is index 1.
    let scrutinee = p.b.var(1);
    let zero_body = p.b.ctor(p.zero);
    // Under [T, n, v, k]: `k` is index 0.
    let succ_body = p.b.var(0);
    let term = p.b.match_on(
        scrutinee,
        p.nat,
        nat_ty,
        &[(p.zero, zero_body), (p.succ, succ_body)],
    );

    let mut run = Run::of(p);
    run.bind("T", sort);
    let n = run.bind("n", nat_ty);
    let v = run.bind("v", v_ty);
    OnNat { run, term, v, n }
}

#[test]
fn a_match_has_the_type_of_its_motive_at_the_scrutinee() {
    let mut on = on_nat();
    assert_eq!(on.run.type_text(on.term), "Nat");
}

#[test]
fn a_branch_reads_a_variable_at_the_type_the_refinement_gives_it() {
    let mut on = on_nat();
    // Outside the branch the type of `v` mentions `n`.
    let outside = on.run.at(on.v);
    assert_eq!(on.run.type_text(outside), "Vect(T, n)");

    let entered = on.run.enter(on.term, 1, &["k"]);
    assert_eq!(entered.fields.len(), 1);
    // `k` is a `Nat`, which is of class `0` (`lang.md` 1.3, rule 2).
    assert_eq!(
        entered.fields.first().map(|field| field.1),
        Some(Class::Zero)
    );
    assert_eq!(entered.scrutinee, Some(on.n));
    // The scrutinee is `succ(k)` in this branch, so `v` is read at that type.
    let inside = on.run.at(on.v);
    assert_eq!(on.run.type_text_under_defs(inside), "Vect(T, succ(k))");
    // Folded, the type is still written with the name the context gave it.
    assert_eq!(on.run.type_text(inside), "Vect(T, n)");

    on.run.leave(entered);
    let outside = on.run.at(on.v);
    assert_eq!(on.run.type_text_under_defs(outside), "Vect(T, n)");
}

#[test]
fn the_branch_of_a_constructor_with_no_field_still_tells_the_scrutinee() {
    let mut on = on_nat();
    let entered = on.run.enter(on.term, 0, &[]);
    assert!(entered.fields.is_empty());
    let inside = on.run.at(on.v);
    // The branch says the scrutinee is its constructor applied to its fields,
    // as the elaborator did, so it is `zero` and not the number
    // `0` that evaluation would have made of it.
    assert_eq!(on.run.type_text_under_defs(inside), "Vect(T, zero)");
    on.run.leave(entered);
}

#[test]
fn entering_and_leaving_a_branch_leaves_everything_as_it_was() {
    let mut on = on_nat();
    let locals = on.run.locals.len();
    let defs = on.run.cx.def_count();
    let before = {
        let term = on.run.at(on.v);
        on.run.type_text(term)
    };

    let first = on.run.enter(on.term, 1, &["k"]);
    assert_eq!(on.run.locals.len(), locals + 1);
    assert_eq!(on.run.cx.def_count(), defs + 1);
    let Some(&(k, _)) = first.fields.first() else {
        panic!("the branch bound no field");
    };

    // A second `match`, on the field the first branch bound: two deep.
    let inner = match_on_nat(&mut on.run, k);
    let second = on.run.enter(inner, 1, &["j"]);
    assert_eq!(on.run.locals.len(), locals + 2);
    assert_eq!(on.run.cx.def_count(), defs + 2);
    // `n` is `succ(k)` and `k` is `succ(j)`, so `v` is read at both.
    let inside = on.run.at(on.v);
    assert_eq!(
        on.run.type_text_under_defs(inside),
        "Vect(T, succ(succ(j)))"
    );

    on.run.leave(second);
    assert_eq!(on.run.locals.len(), locals + 1);
    assert_eq!(on.run.cx.def_count(), defs + 1);
    on.run.leave(first);
    assert_eq!(on.run.locals.len(), locals);
    assert_eq!(on.run.cx.def_count(), defs);
    let term = on.run.at(on.v);
    assert_eq!(on.run.type_text(term), before);
}

/// `match x { zero => x; succ(_) => x; }` on the variable at a level, with the
/// motive `Nat`. It is built where the scope now stands.
fn match_on_nat(run: &mut Run, level: Lvl) -> TermId {
    let scrutinee = run.at(level);
    let (nat, zero, succ, nat_ty) = (run.p.nat, run.p.zero, run.p.succ, run.p.nat_ty);
    let body = run
        .cx
        .store_mut()
        .add(Term::Var(lus_core::ids::Ix(0)), Origin::CHECKER);
    let hypotheses = run.cx.store_mut().add_telescope(&[]);
    let branches = [
        BranchData {
            ctor: Some(zero),
            names: Range::empty(),
            hypotheses,
            body: scrutinee,
        },
        BranchData {
            ctor: Some(succ),
            names: Range::empty(),
            hypotheses,
            body,
        },
    ];
    let range = run.cx.store_mut().add_branches(&branches);
    let motive_name = run.p.b.name("scrutinee");
    let id = run.cx.store_mut().add_match(MatchData {
        scrutinee,
        type_con: Some(nat),
        motive_name,
        motive: nat_ty,
        branches: range,
        default: None,
    });
    run.cx.store_mut().add(Term::Match(id), Origin::CHECKER)
}

/// `match v { vnil => 0; vcons(k, head, tail) => 0; }` on `v: Vect(T, n)`,
/// with `T: Type` and `n: Nat` in scope around it. The scope is [T, n, v].
struct OnVect {
    run: Run,
    /// The `match`, whose motive is `Nat`.
    term: TermId,
    /// The level of `n`, which the branch of `vcons` refines.
    n: Lvl,
}

fn on_vect() -> OnVect {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let head = p.b.type_con(vect.type_con);
    // Under [T, n]: `T` is index 1 and `n` is index 0.
    let t_in_ty = p.b.var(1);
    let n_in_ty = p.b.var(0);
    let v_ty = p.b.app(head, &[t_in_ty, n_in_ty]);
    // Under [T, n, v]: `v` is index 0.
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let term = p.b.match_on(
        scrutinee,
        vect.type_con,
        nat_ty,
        &[(vect.vnil, body), (vect.vcons, body)],
    );

    let mut run = Run::of(p);
    run.bind("T", sort);
    let n = run.bind("n", nat_ty);
    run.bind("v", v_ty);
    OnVect { run, term, n }
}

#[test]
fn a_branch_learns_what_index_unification_says() {
    // The equation between the result index and `n` is what gives `n` a value.
    let OnVect { mut run, term, n } = on_vect();

    let entered = run.enter(term, 1, &["k", "head", "tail"]);
    assert_eq!(entered.fields.len(), 3);
    let Some(&(tail, _)) = entered.fields.get(2) else {
        panic!("the branch bound no third field");
    };
    // `n` is still a `Nat`, and it now stands for `succ(k)`.
    let use_n = run.at(n);
    assert_eq!(run.type_text(use_n), "Nat");
    let value = run.value(use_n);
    assert_eq!(run.show_with(&value, QuoteMode::Unfolded), "succ(k)");
    // The type of the third field is under the ones before it.
    let use_tail = run.at(tail);
    assert_eq!(run.type_text_under_defs(use_tail), "Vect(T, k)");
    run.leave(entered);

    // The branch of `vnil` says `n` is `zero`.
    let entered = run.enter(term, 0, &[]);
    let use_n = run.at(n);
    let value = run.value(use_n);
    assert_eq!(run.show_with(&value, QuoteMode::Unfolded), "0");
    run.leave(entered);
}

#[test]
fn a_branch_that_index_unification_rules_out_is_malformed() {
    // match v { vnil => 0; } on v: Vect(T, succ(m)): `zero = succ(m)` is `No`.
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let head = p.b.type_con(vect.type_con);
    let succ = p.b.ctor(p.succ);
    // Under [T, m]: `T` is index 1 and `m` is index 0.
    let t_in_ty = p.b.var(1);
    let m_in_ty = p.b.var(0);
    let index = p.b.app(succ, &[m_in_ty]);
    let v_ty = p.b.app(head, &[t_in_ty, index]);
    // Under [T, m, v]: `v` is index 0.
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let term =
        p.b.match_on(scrutinee, vect.type_con, nat_ty, &[(vect.vnil, body)]);

    let mut run = Run::of(p);
    run.bind("T", sort);
    run.bind("m", nat_ty);
    run.bind("v", v_ty);
    let locals = run.locals.len();
    let defs = run.cx.def_count();
    assert_eq!(run.try_enter(term, 0).err(), Some(CoreError::Malformed));
    // Nothing is left pushed on the error path.
    assert_eq!(run.locals.len(), locals);
    assert_eq!(run.cx.def_count(), defs);
}

#[test]
fn a_branch_that_index_unification_cannot_settle_is_malformed() {
    // match v { vnil => 0; } on v: Vect(T, add(a, b)): the equation is open,
    // and the branch owes it as a hypothesis, which it does not have.
    let (mut run, term) = stuck_on_vect(true);
    assert_eq!(run.try_enter(term, 0).err(), Some(CoreError::Malformed));
}

#[test]
fn a_branch_of_a_program_with_no_eq_owes_no_hypothesis() {
    // The same `match` where the program has no `Eq`: no hypothesis can be
    // stated, so the branch owes none and opens with its equation left open.
    let (mut run, term) = stuck_on_vect(false);
    let entered = run.enter(term, 0, &[]);
    assert!(entered.hypotheses.is_empty());
    assert_eq!(entered.scrutinee, None);
    run.leave(entered);
}

/// `match v { vnil => 0; }` with no hypothesis on the branch, under
/// `[T, a, b, v]` with `v: Vect(T, add(a, b))`, in a prelude with or without
/// `Eq`.
fn stuck_on_vect(eq: bool) -> (Run, TermId) {
    let mut p = if eq { with_eq().p } else { Prelude::new(true) };
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let head = p.b.type_con(vect.type_con);
    // Under [T, a, b]: `T` is index 2, `a` is index 1 and `b` is index 0.
    let a_in_ty = p.b.var(1);
    let b_in_ty = p.b.var(0);
    let sum = p.call(p.add, &[a_in_ty, b_in_ty]);
    let t_in_ty = p.b.var(2);
    let v_ty = p.b.app(head, &[t_in_ty, sum]);
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let term =
        p.b.match_on(scrutinee, vect.type_con, nat_ty, &[(vect.vnil, body)]);

    let mut run = Run::of(p);
    run.bind("T", sort);
    run.bind("a", nat_ty);
    run.bind("b", nat_ty);
    run.bind("v", v_ty);
    (run, term)
}

#[test]
fn a_branch_that_index_unification_cannot_settle_opens_with_its_hypothesis() {
    // match v { vnil with (h: Eq(Nat, add(a, b), zero)) => 0; } on
    // v: Vect(T, add(a, b)): the open equation is what the hypothesis holds,
    // and the scrutinee is not refined to `vnil`.
    let mut w = with_eq();
    let vect = declare_vect(&mut w.p);
    let nat_ty = w.p.nat_ty;
    let sort = w.p.b.sort();
    let head = w.p.b.type_con(vect.type_con);
    let a_in_ty = w.p.b.var(1);
    let b_in_ty = w.p.b.var(0);
    let sum = w.p.call(w.p.add, &[a_in_ty, b_in_ty]);
    let t_in_ty = w.p.b.var(2);
    let v_ty = w.p.b.app(head, &[t_in_ty, sum]);
    let scrutinee = w.p.b.var(0);
    let body = w.p.b.ctor(w.p.zero);
    let term =
        w.p.b
            .match_on(scrutinee, vect.type_con, nat_ty, &[(vect.vnil, body)]);
    // Under [T, a, b, v]: `a` is index 2 and `b` is index 1.
    let a_in_h = w.p.b.var(2);
    let b_in_h = w.p.b.var(1);
    let sum_in_h = w.p.call(w.p.add, &[a_in_h, b_in_h]);
    let zero = w.p.b.ctor(w.p.zero);
    let h_ty = w.eq_of(nat_ty, sum_in_h, zero);
    let h = w.p.b.erased("h", h_ty);
    let term = w.p.b.with_hypotheses(term, 0, &[h]);

    let mut run = Run::of(w.p);
    run.bind("T", sort);
    run.bind("a", nat_ty);
    run.bind("b", nat_ty);
    run.bind("v", v_ty);
    let entered = run.enter(term, 0, &["h"]);
    assert!(entered.fields.is_empty());
    assert_eq!(entered.hypotheses.len(), 1);
    assert_eq!(entered.scrutinee, None);
    let Some(&h) = entered.hypotheses.first() else {
        panic!("the branch lost its hypothesis");
    };
    let h_use = run.at(h);
    assert_eq!(run.type_text(h_use), "Eq(Nat, add(a, b), 0)");
    run.leave(entered);
}

/// `Two = type (i: Nat, j: Nat) { mk(k: Nat): Two(succ(k), zero) }` and
/// `match x { mk(k) with hypotheses => 0 }` on `x: Two(add(a, b), c)` under
/// `[a, b, c, x]`: the first equation is open and the second, `c = zero`,
/// has two sides of one type. Each hypothesis is made under
/// `[a, b, c, x, k]` and the ones before it. Whether the branch opens.
fn two_indices_open(make: impl FnOnce(&mut WithEq) -> Vec<Binder>) -> Result<(), CoreError> {
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let i = w.p.b.written(Written::None, "i", nat_ty);
    let j = w.p.b.written(Written::None, "j", nat_ty);
    let two = w.p.b.declare_type("Two", &[], &[i, j]);
    let k = w.p.b.written(Written::None, "k", nat_ty);
    let k_in_result = w.p.b.var(0);
    let succ_k = w.p.successor(k_in_result);
    let zero = w.p.b.ctor(w.p.zero);
    let mk = w.p.b.declare_ctor(two, "mk", &[k], &[succ_k, zero]);
    // Under [a, b, c]: `a` is index 2, `b` index 1, `c` index 0.
    let a = w.p.b.var(2);
    let b = w.p.b.var(1);
    let sum = w.p.call(w.p.add, &[a, b]);
    let c = w.p.b.var(0);
    let head = w.p.b.type_con(two);
    let x_ty = w.p.b.app(head, &[sum, c]);
    let hypotheses = make(&mut w);
    let scrutinee = w.p.b.var(0);
    let body = w.p.b.nat_lit(0);
    let term = w.p.b.match_on(scrutinee, two, nat_ty, &[(mk, body)]);
    let term = w.p.b.with_hypotheses(term, 0, &hypotheses);
    let mut run = Run::of(w.p);
    run.bind("a", nat_ty);
    run.bind("b", nat_ty);
    run.bind("c", nat_ty);
    run.bind("x", x_ty);
    let entered = run.try_enter(term, 0)?;
    assert_eq!(entered.scrutinee, None);
    run.leave(entered);
    Ok(())
}

/// `Eq(Nat, add(a, b), succ(k))` under `[a, b, c, x, k]` and `above` more
/// binders.
fn sum_is_succ_k(w: &mut WithEq, above: u32) -> TermId {
    let nat_ty = w.p.nat_ty;
    let a = w.p.b.var(above + 4);
    let b = w.p.b.var(above + 3);
    let sum = w.p.call(w.p.add, &[a, b]);
    let k = w.p.b.var(above);
    let succ_k = w.p.successor(k);
    w.eq_of(nat_ty, sum, succ_k)
}

/// `Eq(Nat, c, zero)` under `[a, b, c, x, k]` and `above` more binders.
fn c_is_zero(w: &mut WithEq, above: u32) -> TermId {
    let nat_ty = w.p.nat_ty;
    let c = w.p.b.var(above + 2);
    let zero = w.p.b.ctor(w.p.zero);
    w.eq_of(nat_ty, c, zero)
}

#[test]
fn a_stuck_branch_owes_the_open_equation_and_every_one_after_it() {
    // Both, in order.
    assert_eq!(
        two_indices_open(|w| {
            let first = sum_is_succ_k(w, 0);
            let second = c_is_zero(w, 1);
            vec![w.p.b.erased("h", first), w.p.b.erased("k", second)]
        }),
        Ok(())
    );
    // The first alone leaves one out.
    assert_eq!(
        two_indices_open(|w| {
            let first = sum_is_succ_k(w, 0);
            vec![w.p.b.erased("h", first)]
        }),
        Err(CoreError::Malformed)
    );
    // In the other order.
    assert_eq!(
        two_indices_open(|w| {
            let second = c_is_zero(w, 0);
            let first = sum_is_succ_k(w, 1);
            vec![w.p.b.erased("k", second), w.p.b.erased("h", first)]
        }),
        Err(CoreError::Malformed)
    );
    // The open one with its sides the other way round: the scrutinee is not
    // refined there, so the two are not the same.
    assert_eq!(
        two_indices_open(|w| {
            let nat_ty = w.p.nat_ty;
            let k = w.p.b.var(0);
            let succ_k = w.p.successor(k);
            let a = w.p.b.var(4);
            let b = w.p.b.var(3);
            let sum = w.p.call(w.p.add, &[a, b]);
            let first = w.eq_of(nat_ty, succ_k, sum);
            let second = c_is_zero(w, 1);
            vec![w.p.b.erased("h", first), w.p.b.erased("k", second)]
        }),
        Err(CoreError::Malformed)
    );
    // None at all.
    assert_eq!(two_indices_open(|_| Vec::new()), Err(CoreError::Malformed));
}

/// `Tag = type (n: Nat) { tag(k: Nat): Tag(succ(k)) }`, `Pair = type (n: Nat,
/// t: Tag(n)) { mk(m: Nat): Pair(succ(m), tag(m)) }` and `match x { mk(m)
/// with hypotheses => 0 }` on `x: Pair(add(a, b), t)` with
/// `t: Tag(add(a, b))`, under `[a, b, t, x]`. Each hypothesis is made under
/// `[a, b, t, x, m]` and the ones before it. Whether the branch opens.
fn dependent_indices_open(make: impl FnOnce(&mut WithEq) -> Vec<Binder>) -> Result<(), CoreError> {
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let n = w.p.b.written(Written::None, "n", nat_ty);
    let tag = w.p.b.declare_type("Tag", &[], &[n]);
    let k = w.p.b.written(Written::None, "k", nat_ty);
    let k_in_result = w.p.b.var(0);
    let succ_k = w.p.successor(k_in_result);
    let tag_ctor = w.p.b.declare_ctor(tag, "tag", &[k], &[succ_k]);
    let n_again = w.p.b.written(Written::None, "n", nat_ty);
    let tag_head = w.p.b.type_con(tag);
    let n_in_t = w.p.b.var(0);
    let t_ty = w.p.b.app(tag_head, &[n_in_t]);
    let t = w.p.b.written(Written::None, "t", t_ty);
    let pair = w.p.b.declare_type("Pair", &[], &[n_again, t]);
    let m = w.p.b.written(Written::None, "m", nat_ty);
    let m_in_n = w.p.b.var(0);
    let succ_m = w.p.successor(m_in_n);
    let m_in_t = w.p.b.var(0);
    let tag_head = w.p.b.ctor(tag_ctor);
    let tag_m = w.p.b.app(tag_head, &[m_in_t]);
    let mk = w.p.b.declare_ctor(pair, "mk", &[m], &[succ_m, tag_m]);
    // Under [a, b]: `t: Tag(add(a, b))`.
    let a = w.p.b.var(1);
    let b = w.p.b.var(0);
    let sum = w.p.call(w.p.add, &[a, b]);
    let head = w.p.b.type_con(tag);
    let t_ty = w.p.b.app(head, &[sum]);
    // Under [a, b, t]: `x: Pair(add(a, b), t)`.
    let a = w.p.b.var(2);
    let b = w.p.b.var(1);
    let sum = w.p.call(w.p.add, &[a, b]);
    let t_var = w.p.b.var(0);
    let head = w.p.b.type_con(pair);
    let x_ty = w.p.b.app(head, &[sum, t_var]);
    let hypotheses = make(&mut w);
    let scrutinee = w.p.b.var(0);
    let body = w.p.b.nat_lit(0);
    let term = w.p.b.match_on(scrutinee, pair, nat_ty, &[(mk, body)]);
    let term = w.p.b.with_hypotheses(term, 0, &hypotheses);
    let mut run = Run::of(w.p);
    run.bind("a", nat_ty);
    run.bind("b", nat_ty);
    run.bind("t", t_ty);
    run.bind("x", x_ty);
    let entered = run.try_enter(term, 0)?;
    run.leave(entered);
    Ok(())
}

#[test]
fn a_later_equation_of_two_types_is_dropped_with_every_one_after_it() {
    // `t = tag(m)` equates a `Tag(add(a, b))` with a `Tag(succ(m))`, so the
    // branch owes `Eq(Nat, add(a, b), succ(m))` alone (`lang.md` 2.6).
    let first = |w: &mut WithEq| {
        let nat_ty = w.p.nat_ty;
        let a = w.p.b.var(4);
        let b = w.p.b.var(3);
        let sum = w.p.call(w.p.add, &[a, b]);
        let m = w.p.b.var(0);
        let succ_m = w.p.successor(m);
        w.eq_of(nat_ty, sum, succ_m)
    };
    assert_eq!(
        dependent_indices_open(|w| {
            let ty = first(w);
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(())
    );
    // Any second hypothesis is one too many.
    assert_eq!(
        dependent_indices_open(|w| {
            let ty = first(w);
            let nat_ty = w.p.nat_ty;
            let m = w.p.b.var(1);
            let m_again = w.p.b.var(1);
            let second = w.eq_of(nat_ty, m, m_again);
            vec![w.p.b.erased("h", ty), w.p.b.erased("k", second)]
        }),
        Err(CoreError::Malformed)
    );
    // None at all.
    assert_eq!(
        dependent_indices_open(|_| Vec::new()),
        Err(CoreError::Malformed)
    );
}

/// `match v { (len, data) with hypotheses => 0 }` on `v: (len: Nat, data:
/// Vect(Nat, len))`, each hypothesis made under `[v, len, data]` and the ones
/// before it, given the tuple type. Whether the branch opens.
fn tuple_opens(make: impl FnOnce(&mut WithEq, TermId) -> Vec<Binder>) -> Result<(), CoreError> {
    let mut w = with_eq();
    let vect = declare_vect(&mut w.p);
    let tuple_ty = vector_tuple(&mut w.p, &vect);
    let nat_ty = w.p.nat_ty;
    let hypotheses = make(&mut w, tuple_ty);
    let scrutinee = w.p.b.var(0);
    let body = w.p.b.nat_lit(0);
    let arms = [Arm {
        ctor: None,
        names: &["len", "data"],
        body,
    }];
    let term =
        w.p.b
            .match_full(scrutinee, None, "scrutinee", nat_ty, &arms, None);
    let term = w.p.b.with_hypotheses(term, 0, &hypotheses);
    let mut run = Run::of(w.p);
    run.bind("v", tuple_ty);
    let entered = run.try_enter(term, 0)?;
    run.leave(entered);
    Ok(())
}

#[test]
fn a_tuple_branch_owes_the_eq_of_its_tuple() {
    // `Eq((len: Nat, data: Vect(Nat, len)), v, (len, data))`.
    let right = |w: &mut WithEq, tuple_ty: TermId| {
        let v = w.p.b.var(2);
        let len = w.p.b.var(1);
        let data = w.p.b.var(0);
        let tuple = w.p.b.tuple(tuple_ty, &[len, data]);
        w.eq_of(tuple_ty, v, tuple)
    };
    assert_eq!(
        tuple_opens(|w, tuple_ty| {
            let ty = right(w, tuple_ty);
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(())
    );
    // None at all.
    assert_eq!(tuple_opens(|_, _| Vec::new()), Err(CoreError::Malformed));
    // An `Eq` of one of its fields.
    assert_eq!(
        tuple_opens(|w, _| {
            let nat_ty = w.p.nat_ty;
            let len = w.p.b.var(1);
            let zero = w.p.b.ctor(w.p.zero);
            let ty = w.eq_of(nat_ty, len, zero);
            vec![w.p.b.erased("h", ty)]
        }),
        Err(CoreError::Malformed)
    );
}

#[test]
fn the_branch_of_a_tuple_binds_every_field_and_tells_the_scrutinee() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    // Under [v]: `v` is index 0.
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let nat_ty = p.nat_ty;
    let arms = [Arm {
        ctor: None,
        names: &["len", "data"],
        body,
    }];
    let term =
        p.b.match_full(scrutinee, None, "scrutinee", nat_ty, &arms, None);

    let mut run = Run::of(p);
    let v = run.bind("v", tuple_ty);
    assert_eq!(run.type_text(term), "Nat");

    let entered = run.enter(term, 0, &["len", "data"]);
    // `len` is a `Nat`, and `data` is written `1`.
    assert_eq!(
        entered
            .fields
            .iter()
            .map(|field| field.1)
            .collect::<Vec<Class>>(),
        vec![Class::Zero, Class::One]
    );
    assert_eq!(entered.scrutinee, Some(v));
    let Some(&(data, _)) = entered.fields.get(1) else {
        panic!("the branch bound no second field");
    };
    // The type of the second field is under the first.
    let use_data = run.at(data);
    assert_eq!(run.type_text(use_data), "Vect(Nat, len)");
    // The scrutinee is the tuple of its fields in this branch.
    let use_v = run.at(v);
    let value = run.value(use_v);
    assert_eq!(run.show_with(&value, QuoteMode::Unfolded), "(len, data)");
    run.leave(entered);
}

#[test]
fn a_match_on_something_with_no_constructors_is_malformed() {
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let a = p.b.written(Written::None, "a", nat_ty);
    let fun_ty = p.b.pi(&[a], nat_ty);
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let term =
        p.b.match_on(scrutinee, p.nat, nat_ty, &[(p.zero, body), (p.succ, body)]);
    let mut run = Run::of(p);
    run.bind("f", fun_ty);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::Malformed));
}

#[test]
fn a_match_that_names_another_type_than_the_scrutinee_is_malformed() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    // The scrutinee is a `Nat` and the `match` says it is a `Vect`.
    let term =
        p.b.match_on(scrutinee, vect.type_con, nat_ty, &[(vect.vnil, body)]);
    let mut run = Run::of(p);
    run.bind("n", nat_ty);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::Malformed));
}

#[test]
fn a_match_that_names_a_type_for_a_tuple_is_refused_by_both_entry_points() {
    // A tuple scrutinee, a tuple branch, and a `match` that says the scrutinee
    // belongs to `Nat`. Typing the `match` and going into its branch have to
    // agree, so both are `Malformed`.
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let nat_ty = p.nat_ty;
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let arms = [Arm {
        ctor: None,
        names: &["len", "data"],
        body,
    }];
    let term =
        p.b.match_full(scrutinee, Some(p.nat), "scrutinee", nat_ty, &arms, None);
    let mut run = Run::of(p);
    run.bind("v", tuple_ty);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::Malformed));
    assert_eq!(run.try_enter(term, 0).err(), Some(CoreError::Malformed));
}

#[test]
fn the_names_of_a_tuple_branch_have_to_agree_with_the_telescope() {
    // For a tuple branch the names are the count, so a branch that
    // names one field of a tuple of two would be read under one binder.
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let nat_ty = p.nat_ty;
    let short = [Arm {
        ctor: None,
        names: &["len"],
        body,
    }];
    let too_few =
        p.b.match_full(scrutinee, None, "scrutinee", nat_ty, &short, None);
    let long = [Arm {
        ctor: None,
        names: &["len", "data", "extra"],
        body,
    }];
    let too_many =
        p.b.match_full(scrutinee, None, "scrutinee", nat_ty, &long, None);
    let mut run = Run::of(p);
    run.bind("v", tuple_ty);
    assert_eq!(run.try_enter(too_few, 0).err(), Some(CoreError::Malformed));
    assert_eq!(run.try_enter(too_many, 0).err(), Some(CoreError::Malformed));
}

#[test]
fn a_constructor_branch_may_name_fewer_fields_but_never_more() {
    // The body of a constructor's branch stands under the fields the
    // constructor declares, whatever the names say, so a term the checker made
    // may name fewer and the declared name stands in.
    let mut on = on_nat();
    let entered = on.run.enter(on.term, 1, &["k"]);
    assert_eq!(entered.fields.len(), 1);
    on.run.leave(entered);

    // More names than the constructor has fields is a term that cannot be.
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let head = p.b.type_con(vect.type_con);
    let t_in_ty = p.b.var(1);
    let n_in_ty = p.b.var(0);
    let v_ty = p.b.app(head, &[t_in_ty, n_in_ty]);
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    // `vnil` has no field at all.
    let arms = [Arm {
        ctor: Some(vect.vnil),
        names: &["nope"],
        body,
    }];
    let term =
        p.b.match_full(scrutinee, Some(vect.type_con), "s", nat_ty, &arms, None);
    let mut run = Run::of(p);
    run.bind("T", sort);
    run.bind("n", nat_ty);
    run.bind("v", v_ty);
    assert_eq!(run.try_enter(term, 0).err(), Some(CoreError::Malformed));
}

#[test]
fn going_into_a_branch_stops_at_the_depth_limit() {
    let OnVect { mut run, term, .. } = on_vect();
    let locals = run.locals.len();
    let defs = run.cx.def_count();
    // At the limit it gives up at the door.
    assert_eq!(
        run.try_enter_at(term, 1, MAX_DEPTH).err(),
        Some(CoreError::TooDeep)
    );
    // Just under it, the depth is carried on into the work the branch does:
    // evaluating the type of a field and unifying the indices.
    assert_eq!(
        run.try_enter_at(term, 1, MAX_DEPTH.saturating_sub(1)).err(),
        Some(CoreError::TooDeep)
    );
    // Nothing is left pushed on either path.
    assert_eq!(run.locals.len(), locals);
    assert_eq!(run.cx.def_count(), defs);
    // At depth zero the same branch opens.
    let entered = run.enter(term, 1, &["k", "head", "tail"]);
    run.leave(entered);
}

// ---- the hypotheses of a branch ----------------------------------------------

/// The prelude with `Eq` as the builtin, and a `* type Word` with one
/// constructor of no field: a value that runs and may be used any number of
/// times.
struct WithEq {
    p: Prelude,
    eq: TypeConId,
    refl: CtorId,
    word: TypeConId,
}

fn with_eq() -> WithEq {
    let mut p = Prelude::new(true);
    // Eq = type Eq(T: Type, left: T, right: T) { refl: Eq(T, left, left); };
    let sort = p.b.sort();
    let t_param = p.b.erased("T", sort);
    let t_var = p.b.var(0);
    let left = p.b.erased("left", t_var);
    let t_again = p.b.var(1);
    let right = p.b.erased("right", t_again);
    let eq = p.b.declare_type("Eq", &[t_param, left], &[right]);
    let left_in_result = p.b.var(0);
    let refl = p.b.declare_ctor(eq, "refl", &[], &[left_in_result]);
    p.b.signature.builtins_mut().eq = Some(eq);
    let word = p.b.declare_type_of("Word", &[], &[], Some(Class::Many));
    p.b.declare_ctor(word, "word", &[], &[]);
    WithEq { p, eq, refl, word }
}

impl WithEq {
    /// `Eq(T, left, right)`.
    fn eq_of(&mut self, of: TermId, left: TermId, right: TermId) -> TermId {
        let head = self.p.b.type_con(self.eq);
        self.p.b.app(head, &[of, left, right])
    }

    /// `Eq(Nat, n, succ(m))` under `[n, m]` and `depth` more binders.
    fn n_is_succ_m(&mut self, depth: u32) -> TermId {
        let nat_ty = self.p.nat_ty;
        let n = self.p.b.var(depth.saturating_add(1));
        let m = self.p.b.var(depth);
        let succ_m = self.p.successor(m);
        self.eq_of(nat_ty, n, succ_m)
    }

    /// `match n { zero => zero_body, succ(m) with hypotheses => body }` with
    /// motive `motive`, under `[.., n]`.
    fn on_n(
        &mut self,
        motive: TermId,
        zero_body: Option<TermId>,
        body: TermId,
        hypotheses: &[Binder],
    ) -> TermId {
        let n = self.p.b.var(0);
        let (zero, succ, nat) = (self.p.zero, self.p.succ, self.p.nat);
        let mut arms = Vec::new();
        if let Some(zero_body) = zero_body {
            arms.push((zero, zero_body));
        }
        arms.push((succ, body));
        let at = arms.len().saturating_sub(1);
        let term = self.p.b.match_on(n, nat, motive, &arms);
        self.p.b.with_hypotheses(term, at, hypotheses)
    }
}

#[test]
fn a_hypothesis_is_bound_after_the_fields_at_its_eq() {
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    // `h: Eq(Nat, n, succ(m))` under [n, m]: the one hypothesis the branch
    // of `succ` owes (`lang.md` 2.6).
    let h_ty = w.n_is_succ_m(0);
    let h = w.p.b.erased("h", h_ty);
    // The body is `h` itself, where the motive asks for its `Eq`.
    let body = w.p.b.var(0);
    let zero_body = w.p.b.nat_lit(0);
    let motive = w.n_is_succ_m(0);
    let term = w.on_n(motive, Some(zero_body), body, &[h]);

    let mut run = Run::of(w.p);
    run.bind("n", nat_ty);
    let entered = run.enter(term, 1, &["m", "h"]);
    assert_eq!(entered.fields.len(), 1);
    assert_eq!(entered.hypotheses.len(), 1);
    let (Some(&(m, _)), Some(&h)) = (entered.fields.first(), entered.hypotheses.first()) else {
        panic!("the branch lost a binder");
    };
    // The hypothesis stands right after the fields.
    assert_eq!(h.0, m.0 + 1);
    // It is a variable: it has no definition, and nothing runs it.
    assert!(run.locals.definition(h).is_none());
    let h_use = run.at(h);
    assert_eq!(run.type_text(h_use), "Eq(Nat, n, succ(m))");
    // The body is typed under it.
    assert_eq!(
        run.type_text_under_defs(body_of(&run, term, 1)),
        "Eq(Nat, succ(m), succ(m))"
    );
    run.leave(entered);
    assert_eq!(run.locals.len(), 1);
}

/// Whether the branch of `succ` in `match n { zero => 0, succ(m) => m }`
/// under `[n]` opens with these hypotheses, each made under `[n, m]` and the
/// ones before it.
fn succ_branch_opens(make: impl FnOnce(&mut WithEq) -> Vec<Binder>) -> Result<(), CoreError> {
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let hypotheses = make(&mut w);
    let body = w.p.b.var(u32::try_from(hypotheses.len()).unwrap_or(0));
    let zero_body = w.p.b.nat_lit(0);
    let term = w.on_n(nat_ty, Some(zero_body), body, &hypotheses);
    let mut run = Run::of(w.p);
    run.bind("n", nat_ty);
    let (locals, defs) = (run.locals.len(), run.cx.def_count());
    let entered = run.try_enter(term, 1);
    if let Ok(entered) = entered {
        run.leave(entered);
        return Ok(());
    }
    // Nothing is left pushed on the error path.
    assert_eq!(run.locals.len(), locals);
    assert_eq!(run.cx.def_count(), defs);
    entered.map(|_| ())
}

#[test]
fn a_solved_branch_owes_exactly_the_eq_of_its_constructor() {
    // `Eq(Nat, n, succ(m))` is what the branch owes.
    assert_eq!(
        succ_branch_opens(|w| {
            let ty = w.n_is_succ_m(0);
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(())
    );
    // None at all, when the program has an `Eq`.
    assert_eq!(succ_branch_opens(|_| Vec::new()), Err(CoreError::Malformed));
    // The same one twice.
    assert_eq!(
        succ_branch_opens(|w| {
            let one = w.n_is_succ_m(0);
            let two = w.n_is_succ_m(1);
            vec![w.p.b.erased("h", one), w.p.b.erased("k", two)]
        }),
        Err(CoreError::Malformed)
    );
    // The name the branch refines on its left side: `n` is `succ(m)` there,
    // so the two read the same.
    assert_eq!(
        succ_branch_opens(|w| {
            let nat_ty = w.p.nat_ty;
            let m = w.p.b.var(0);
            let succ_m = w.p.successor(m);
            let m_again = w.p.b.var(0);
            let succ_again = w.p.successor(m_again);
            let ty = w.eq_of(nat_ty, succ_m, succ_again);
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(())
    );
    // Another constructor on its right side.
    assert_eq!(
        succ_branch_opens(|w| {
            let nat_ty = w.p.nat_ty;
            let n = w.p.b.var(1);
            let zero = w.p.b.ctor(w.p.zero);
            let ty = w.eq_of(nat_ty, n, zero);
            vec![w.p.b.erased("h", ty)]
        }),
        Err(CoreError::Malformed)
    );
}

/// The body of the branch at `at` of a `match`.
fn body_of(run: &Run, term: TermId, at: usize) -> TermId {
    let (_, branches) = run.parts(term);
    match branches.get(at) {
        Some(branch) => branch.body,
        None => panic!("the match has no branch there"),
    }
}

#[test]
fn a_hypothesis_whose_type_is_not_a_type_or_not_an_eq_is_refused() {
    for which in 0..2 {
        let mut w = with_eq();
        let nat_ty = w.p.nat_ty;
        // `h: m`, a number, or `h: Nat`, a type that is no `Eq`.
        let ty = match which {
            0 => w.p.b.var(0),
            _ => w.p.b.type_con(w.p.nat),
        };
        let h = w.p.b.erased("h", ty);
        let body = w.p.b.var(1);
        let zero_body = w.p.b.nat_lit(0);
        let term = w.on_n(nat_ty, Some(zero_body), body, &[h]);
        let mut run = Run::of(w.p);
        run.bind("n", nat_ty);
        let (locals, defs) = (run.locals.len(), run.cx.def_count());
        assert_eq!(run.try_enter(term, 1).err(), Some(CoreError::Malformed));
        // Nothing is left pushed.
        assert_eq!(run.locals.len(), locals);
        assert_eq!(run.cx.def_count(), defs);
    }
}

#[test]
fn a_constructor_that_reaches_a_branch_gives_each_hypothesis_refl() {
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let h_ty = w.n_is_succ_m(0);
    let h = w.p.b.erased("h", h_ty);
    // The body is the hypothesis: under [n, m, h], `h`.
    let body = w.p.b.var(0);
    let zero_body = w.p.b.nat_lit(0);
    let term = w.on_n(nat_ty, Some(zero_body), body, &[h]);
    let three = w.p.b.nat_lit(3);
    let (refl, nat) = (w.refl, w.p.nat);
    let cx = w.p.b.take_cx();
    let n = ok(eval(&cx, &lus_core::value::Env::empty(), three));
    let taken = ok(eval(&cx, &lus_core::value::Env::empty().push(n), term));
    // `refl(Nat, 3)`: the constructor applied to the two parameters of the
    // `Eq`, its type and its left side.
    let Value::Ctor(ctor, args) = taken else {
        panic!("the branch did not give its proof");
    };
    assert_eq!(ctor, refl);
    assert_eq!(args.len(), 2);
    assert!(matches!(args.first(), Some(Value::TypeCon(id, _)) if *id == nat));
    assert!(matches!(args.get(1), Some(Value::Nat(value)) if *value == 3u32.into()));
}

#[test]
fn a_branch_whose_hypothesis_is_no_eq_is_not_taken_by_evaluation() {
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let h = w.p.b.erased("h", nat_ty);
    let body = w.p.b.var(1);
    let zero_body = w.p.b.nat_lit(0);
    let term = w.on_n(nat_ty, Some(zero_body), body, &[h]);
    let three = w.p.b.nat_lit(3);
    let cx = w.p.b.take_cx();
    let n = ok(eval(&cx, &lus_core::value::Env::empty(), three));
    let taken = eval(&cx, &lus_core::value::Env::empty().push(n), term);
    assert_eq!(taken.err(), Some(CoreError::Malformed));
}

/// `function (w: Word, 0 n: Nat) -> Word { match n { succ(m) with (h:
/// Eq(Nat, n, succ(m))) => body } }`, counted by the usage pass. The one
/// branch takes the erased `n` apart where one constructor is written, which
/// reads nothing (`lang.md` 1.3, rule 5).
fn usage_of(make_body: impl FnOnce(&mut WithEq) -> TermId) -> Vec<CheckCode> {
    let mut w = with_eq();
    let word_ty = w.p.b.type_con(w.word);
    let nat_ty = w.p.nat_ty;
    let body = make_body(&mut w);
    let h_ty = w.n_is_succ_m(0);
    let h = w.p.b.erased("h", h_ty);
    let word_again = w.p.b.type_con(w.word);
    let term = w.on_n(word_again, None, body, &[h]);
    let w_binder = w.p.b.binder(Mark::Many, "w", word_ty);
    let n_binder = w.p.b.erased("n", nat_ty);
    let lam = w.p.b.lam(&[w_binder, n_binder], term);
    let mut run = Run::of(w.p);
    let mut info = CheckInfo::default();
    let errors = ok(check_body(&mut run.cx, &mut run.levels, &mut info, lam));
    errors.iter().map(|error| error.error.code).collect()
}

#[test]
fn a_body_that_ignores_its_hypothesis_owes_nothing_for_it() {
    // Under [w, n, m, h] the body is `w`.
    let codes = usage_of(|w| w.p.b.var(3));
    assert!(codes.is_empty(), "{codes:?}");
}

#[test]
fn a_hypothesis_is_used_in_an_erased_position_and_not_at_runtime() {
    // `pick(h, w)` with `pick: function (0 e: Eq(Nat, zero, zero), w: Word)
    // -> Word`: the hypothesis stands where the parameter is erased.
    let codes = usage_of(|w| {
        let nat_ty = w.p.nat_ty;
        let zero = w.p.b.nat_lit(0);
        let zero_again = w.p.b.nat_lit(0);
        let e_ty = w.eq_of(nat_ty, zero, zero_again);
        let e = w.p.b.erased("e", e_ty);
        let word_ty = w.p.b.type_con(w.word);
        let x = w.p.b.binder(Mark::Many, "x", word_ty);
        let result = w.p.b.type_con(w.word);
        let pick_ty = w.p.b.pi(&[e, x], result);
        let pick = w.p.b.declare("pick", pick_ty);
        let h = w.p.b.var(0);
        let word = w.p.b.var(3);
        w.p.call(pick, &[h, word])
    });
    assert!(codes.is_empty(), "{codes:?}");
    // The hypothesis itself where the program runs is a use of what is
    // erased.
    let codes = usage_of(|w| w.p.b.var(0));
    assert_eq!(codes, vec![CheckCode::Usage]);
}

// ---- the classes the other passes read ---------------------------------------

/// The declared types of the machine the class tests are written against, and
/// a callee whose binders stand at every kind of class.
struct Machine {
    /// `u64 : * Type`, an extern.
    num: TermId,
    /// `Heap : 1 Type`, an axiom.
    heap: TermId,
    /// `pick : function (T: Type, x: T, y: 0 T, z: 1 u64) -> T`.
    pick: GlobalId,
}

fn machine(p: &mut Prelude) -> Machine {
    let many = p.b.sort_of(SortClass::Many);
    let num_id =
        p.b.declare_global("u64", many, None, Unfold::Transparent, GlobalKind::Extern);
    let num = p.b.global(num_id);
    let one = p.b.sort_of(SortClass::One);
    let heap_id =
        p.b.declare_global("Heap", one, None, Unfold::Transparent, GlobalKind::Extern);
    let heap = p.b.global(heap_id);
    let sort = p.b.sort();
    let t = p.b.written(Written::None, "T", sort);
    // Under [T]: `T` is index 0; under [T, x]: index 1.
    let t_in_x = p.b.var(0);
    let x = p.b.written(Written::None, "x", t_in_x);
    let t_in_y = p.b.var(1);
    let y = p.b.written(Written::Ghost, "y", t_in_y);
    let z = p.b.written(Written::Once, "z", num);
    // Under [T, x, y, z]: `T` is index 3.
    let result = p.b.var(3);
    let ty = p.b.pi(&[t, x, y, z], result);
    let pick = p.b.declare("pick", ty);
    Machine { num, heap, pick }
}

#[test]
fn the_binders_of_a_callee_have_the_class_of_their_instance() {
    let mut p = Prelude::new(true);
    let m = machine(&mut p);
    let vect = declare_vect(&mut p);
    let pick = p.b.global(m.pick);
    let add = p.b.global(p.add);
    let vcons = p.b.ctor(vect.vcons);
    let zero = p.b.ctor(p.zero);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let mut run = Run::of(p);
    let num = run.value(m.num);
    let heap = run.value(m.heap);
    let nat = run.value(nat_ty);
    let any = Value::U64(0);

    // `x: T` is the class of what `T` is at the call; `y` is written `0` and
    // `z` is written `1`, whatever the call gives.
    let ty = run.ty(pick);
    let at = |run: &Run, first: &Value| {
        let args = [first.clone(), any.clone(), any.clone(), any.clone()];
        ok(callee_binders(&run.cx, &run.locals, &ty, &args))
    };
    assert_eq!(
        at(&run, &num),
        vec![Class::Zero, Class::Many, Class::Zero, Class::One]
    );
    assert_eq!(
        at(&run, &heap),
        vec![Class::Zero, Class::One, Class::Zero, Class::One]
    );
    assert_eq!(
        at(&run, &nat),
        vec![Class::Zero, Class::Zero, Class::Zero, Class::One]
    );
    // A type variable of bare `Type` is not known, and counts as `1`.
    let s = run.bind("S", sort);
    let s_value = Value::var(s);
    assert_eq!(
        at(&run, &s_value),
        vec![Class::Zero, Class::One, Class::Zero, Class::One]
    );

    // `add` takes two `Nat`, which are of class `0`.
    let ty = run.ty(add);
    assert_eq!(
        ok(callee_binders(
            &run.cx,
            &run.locals,
            &ty,
            &[any.clone(), any.clone()]
        )),
        vec![Class::Zero, Class::Zero]
    );

    // The parameters of a constructor's type come first, and they are erased.
    // `head: A` is the class of `A` at the call, and so is `tail`, whose
    // type holds `A`.
    let ty = run.ty(vcons);
    let args = [num.clone(), any.clone(), any.clone(), any.clone()];
    assert_eq!(
        ok(callee_binders(&run.cx, &run.locals, &ty, &args)),
        vec![Class::Zero, Class::Zero, Class::Many, Class::Many]
    );

    // Something that is no function has no binders, and a call with the
    // wrong number of arguments is an arity error.
    let ty = run.ty(zero);
    assert_eq!(
        callee_binders(&run.cx, &run.locals, &ty, &[]).err(),
        Some(CoreError::Malformed)
    );
    let ty = run.ty(pick);
    assert_eq!(
        callee_binders(&run.cx, &run.locals, &ty, &[num]).err(),
        Some(CoreError::Arity)
    );
}

#[test]
fn a_type_variable_has_the_class_its_sort_says() {
    let mut p = Prelude::new(true);
    let any = p.b.sort();
    let many = p.b.sort_of(SortClass::Many);
    let one = p.b.sort_of(SortClass::One);
    let zero = p.b.sort_of(SortClass::Zero);
    let mut run = Run::of(p);
    let classes: Vec<Class> = [any, many, one, zero]
        .iter()
        .enumerate()
        .map(|(at, sort)| {
            let level = run.bind(&format!("T{at}"), *sort);
            let ty = run.at(level);
            run.class(Written::None, ty)
        })
        .collect();
    assert_eq!(
        classes,
        vec![Class::One, Class::Many, Class::One, Class::Zero]
    );
}

#[test]
fn what_is_written_on_a_binder_comes_before_the_class_of_its_type() {
    let mut p = Prelude::new(true);
    let m = machine(&mut p);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let mut run = Run::of(p);
    assert_eq!(run.class(Written::None, m.num), Class::Many);
    assert_eq!(run.class(Written::Ghost, m.num), Class::Zero);
    assert_eq!(run.class(Written::Once, m.num), Class::One);
    assert_eq!(run.class(Written::None, m.heap), Class::One);
    assert_eq!(run.class(Written::Ghost, m.heap), Class::Zero);
    assert_eq!(run.class(Written::None, nat_ty), Class::Zero);
    // A type is of class `0`: it never exists at runtime.
    assert_eq!(run.class(Written::None, sort), Class::Zero);
}

#[test]
fn a_variable_above_the_scope_is_read_with_the_type_given_for_it() {
    let mut p = Prelude::new(true);
    let many = p.b.sort_of(SortClass::Many);
    let mut run = Run::of(p);
    let sort = run.value(many);
    let above = Value::var(run.locals.depth());
    assert_eq!(
        ok(class_above(
            &run.cx,
            &run.locals,
            std::slice::from_ref(&sort),
            Written::None,
            &above
        )),
        Class::Many
    );
    // With no type for it, the class is not known, and counts as `1`.
    assert_eq!(
        ok(class_at(&run.cx, &run.locals, Written::None, &above)),
        Class::One
    );
}

#[test]
fn the_type_of_a_field_comes_with_what_is_written_on_it() {
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let mut run = Run::of(p);
    let level = run.bind("v", tuple_ty);
    let base = Value::var(level);
    let Some(ty) = run.locals.ty(level).cloned() else {
        panic!("the binder lost its type");
    };

    let (written, first) = ok(field_type(&run.cx, &base, &ty, 0));
    assert_eq!(written, Written::None);
    assert_eq!(run.show(&first), "Nat");
    assert_eq!(
        ok(class_at(&run.cx, &run.locals, written, &first)),
        Class::Zero
    );
    let (written, second) = ok(field_type(&run.cx, &base, &ty, 1));
    assert_eq!(written, Written::Once);
    assert_eq!(run.show(&second), "Vect(Nat, v.len)");
    assert_eq!(
        ok(class_at(&run.cx, &run.locals, written, &second)),
        Class::One
    );
    assert_eq!(
        field_type(&run.cx, &base, &ty, 2).err(),
        Some(CoreError::Malformed)
    );
    // A field of something that is neither a tuple nor a record.
    assert_eq!(
        field_type(&run.cx, &base, &Value::U64(1), 0).err(),
        Some(CoreError::Malformed)
    );
}

/// `match q { pair(first, second) => zero; }` on `q: Pair(A, B)` for the two
/// types a test gives, and the classes of the fields the branch binds.
fn pair_fields(pick: fn(&Machine, &Prelude) -> (TermId, TermId)) -> Vec<Class> {
    let mut p = Prelude::new(true);
    let m = machine(&mut p);
    let (first, second) = pick(&m, &p);
    let head = p.b.type_con(p.pair);
    let q_ty = p.b.app(head, &[first, second]);
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let nat_ty = p.nat_ty;
    let term =
        p.b.match_on(scrutinee, p.pair, nat_ty, &[(p.pair_of, body)]);
    let mut run = Run::of(p);
    run.bind("q", q_ty);
    let entered = run.enter(term, 0, &["first", "second"]);
    let classes = entered.fields.iter().map(|field| field.1).collect();
    run.leave(entered);
    classes
}

#[test]
fn the_fields_of_a_branch_have_the_class_of_the_instance() {
    assert_eq!(
        pair_fields(|m, _| (m.num, m.heap)),
        vec![Class::Many, Class::One]
    );
    assert_eq!(
        pair_fields(|m, p| (p.nat_ty, m.num)),
        vec![Class::Zero, Class::Many]
    );
}

#[test]
fn a_field_whose_type_holds_an_unknown_parameter_counts_as_owned() {
    // `vcons(k: Nat, head: A, tail: Vect(A, k))` at `Vect(T, n)` with
    // `T: Type`: `k` is `0`, and `head` and `tail` are what `T` is, which is
    // not known.
    let OnVect { mut run, term, .. } = on_vect();
    let entered = run.enter(term, 1, &["k", "head", "tail"]);
    let classes: Vec<Class> = entered.fields.iter().map(|field| field.1).collect();
    assert_eq!(classes, vec![Class::Zero, Class::One, Class::One]);
    run.leave(entered);
}

// ---- the scope of a function ------------------------------------------------

/// What a pass that walks into a function does: each binder of its telescope
/// at the class of its type where it stands, and for a `Fix` the self name
/// after them. It gives the levels it pushed, the self name last, and the
/// class of each binder of the telescope.
fn open_function(run: &mut Run, term: TermId) -> (Vec<Lvl>, Vec<Class>) {
    let (telescope, itself) = match run.cx.store().term(term) {
        Some(Term::Lam(telescope, _)) => (telescope, false),
        Some(Term::Fix(id)) => {
            let Some(data) = run.cx.store().fix_data(id) else {
                panic!("the store lost the local function");
            };
            (data.telescope, true)
        }
        _ => panic!("that term is no function"),
    };
    let Some(binders) = run.cx.store().telescope(telescope).map(<[Binder]>::to_vec) else {
        panic!("the store lost the telescope");
    };
    let mut levels = Vec::with_capacity(binders.len());
    let mut classes = Vec::with_capacity(binders.len());
    for binder in &binders {
        let env = run.locals.env().clone();
        let ty = ok(eval(&run.cx, &env, binder.ty));
        classes.push(ok(class_at(&run.cx, &run.locals, binder.written, &ty)));
        levels.push(run.push(binder.name, ty));
    }
    if itself {
        let ty = run.ty(term);
        let name = run.p.b.name("itself");
        levels.push(run.push(name, ty));
    }
    (levels, classes)
}

#[test]
fn each_binder_of_a_lambda_has_the_class_of_its_type() {
    let mut p = Prelude::new(true);
    let m = machine(&mut p);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let a = p.b.written(Written::None, "A", sort);
    let b = p.b.written(Written::Once, "b", m.num);
    let c = p.b.written(Written::None, "c", m.num);
    let d = p.b.written(Written::None, "d", nat_ty);
    let body = p.b.var(0);
    let lam = p.b.lam(&[a, b, c, d], body);
    let mut run = Run::of(p);
    let (levels, classes) = open_function(&mut run, lam);
    assert_eq!(levels.len(), 4);
    assert_eq!(
        classes,
        vec![Class::Zero, Class::One, Class::Many, Class::Zero]
    );
}

#[test]
fn each_binder_of_a_local_function_has_the_class_of_its_type() {
    let mut p = Prelude::new(true);
    let m = machine(&mut p);
    let nat_ty = p.nat_ty;
    let a = p.b.written(Written::None, "a", m.heap);
    let b = p.b.written(Written::Ghost, "b", m.num);
    // Inside the body the scope is [a, b, again]: the function is index 0.
    let body = p.b.var(2);
    let fix = p.b.fix_of_kind(
        "again",
        FixKind::Loop,
        &[a, b],
        nat_ty,
        body,
        Unfold::Transparent,
    );
    let mut run = Run::of(p);
    let (levels, classes) = open_function(&mut run, fix);
    // The self name comes after the binders.
    assert_eq!(levels, vec![Lvl(0), Lvl(1), Lvl(2)]);
    assert_eq!(classes, vec![Class::One, Class::Zero]);
    let first = run.at(Lvl(0));
    assert_eq!(run.type_text(first), "Heap");
}

#[test]
fn the_scope_keeps_the_type_of_each_field_of_a_branch() {
    // The fields of `vcons` are in the scope with the types the branch gives
    // them, and the scrutinee took a local definition, not a binder.
    let OnVect { mut run, term, n } = on_vect();
    let entered = run.enter(term, 1, &["k", "head", "tail"]);
    let texts: Vec<String> = entered
        .fields
        .iter()
        .map(|(level, _)| {
            let used = run.at(*level);
            run.type_text(used)
        })
        .collect();
    assert_eq!(texts, vec!["Nat", "T", "Vect(T, k)"]);
    assert_eq!(entered.scrutinee.map(|level| level.0), Some(n.0 + 1));
    assert!(run.locals.definition(n).is_none());
    run.leave(entered);
}

#[test]
fn a_path_asks_for_a_constructor_that_refines_no_index() {
    // type Weird(A: Type)(n: Nat) { wrap(* x: A) -> Weird(A, zero); }
    // It has one constructor, and that constructor says `n` is `zero`, which a
    // projection cannot give back. The elaborator declines the same
    // path, so nothing written today loses a field it could read.
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let a_param = p.b.erased("A", sort);
    let n_index = p.b.written(Written::None, "n", nat_ty);
    let weird = p.b.declare_type("Weird", &[a_param], &[n_index]);
    // Under [A]: `A` is index 0.
    let a_in_x = p.b.var(0);
    let x = p.b.written(Written::None, "x", a_in_x);
    let zero = p.b.ctor(p.zero);
    p.b.declare_ctor(weird, "wrap", &[x], &[zero]);

    let head = p.b.type_con(weird);
    let nat = p.b.type_con(p.nat);
    let five = p.b.nat_lit(5);
    let w_ty = p.b.app(head, &[nat, five]);
    let mut run = Run::of(p);
    let level = run.bind("w", w_ty);
    let base = Value::var(level);
    let Some(ty) = run.locals.ty(level).cloned() else {
        panic!("the binder lost its type");
    };
    assert_eq!(
        field_type(&run.cx, &base, &ty, 0).err(),
        Some(CoreError::Malformed)
    );
    let term = run.at(level);
    let name = run.p.b.name("x");
    let proj = run
        .cx
        .store_mut()
        .add(Term::Proj(term, 0, name), Origin::CHECKER);
    assert_eq!(run.try_ty(proj).err(), Some(CoreError::Malformed));
}

// ---- the depth limit --------------------------------------------------------

#[test]
fn a_term_nested_past_the_limit_is_too_deep_and_not_a_crash() {
    let answer = lus_testkit::with_big_stack(|| {
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;
        let value = p.b.nat_lit(1);
        let mut term = p.b.nat_lit(0);
        for _ in 0..MAX_DEPTH.saturating_add(20) {
            term = p.b.let_in("x", nat_ty, value, term);
        }
        let mut run = Run::of(p);
        run.try_ty(term).err()
    });
    assert_eq!(answer, Some(CoreError::TooDeep));
}

// ---- twins in the scope ------------------------------------------------------

/// `Boxed = type { Boxed(a: 0 Place, p: Ptr(u64, heap, whole, a), p_in: 0
/// Cell(u64)) }` with `p_in` the twin of `p.val`, then `b: Boxed` in scope and
/// `match b { Boxed(a, p, p_in) { p.val } }`: the term of the match, its body
/// and the context with `b` bound.
fn boxed_twin() -> (Cx, LevelGraph, Locals, TermId, TermId) {
    let mut m = Memory::new();
    let boxed = m.b.declare_type("Boxed", &[], &[]);
    let a = m.b.erased("a", m.place_ty);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = m.b.binder(Mark::Many, "p", ptr);
    let cell = m.cell_of(m.u64_ty);
    let pointer = m.b.cell(0);
    let p_in = m.b.twin("p_in", cell, Place::Val(pointer));
    let ctor = m.b.declare_ctor(boxed, "Boxed", &[a, p, p_in], &[]);
    let ty = m.b.type_con(boxed);
    // In the body `p` is the second field of three.
    let pointer = m.b.cell(1);
    let body = m.b.val(pointer);
    let scrutinee = m.b.var(0);
    let motive = m.cell_of(m.u64_ty);
    let term = m.b.match_on(scrutinee, boxed, motive, &[(ctor, body)]);
    let levels = m.b.level_graph();
    let cx = m.b.take_cx();
    let mut locals = Locals::new();
    let env = locals.env().clone();
    let ty = ok(eval(&cx, &env, ty));
    locals.push_bound(ty);
    (cx, levels, locals, term, body)
}

#[test]
fn a_field_that_is_a_twin_is_the_content_of_its_place_in_the_branch() {
    let (mut cx, mut levels, mut locals, term, body) = boxed_twin();
    let Some(Term::Match(id)) = cx.store().term(term) else {
        panic!("that term is no match");
    };
    let Some(data) = cx.store().match_data(id) else {
        panic!("the store lost the match");
    };
    let Some(branch) = cx.store().branches(data.branches).first().copied() else {
        panic!("the match has no branch");
    };
    let entered = ok(enter_branch(
        &mut cx,
        &mut levels,
        &mut locals,
        data,
        branch,
    ));
    let env = locals.env().clone();
    // `p.val` is `p_in`, the third field, at level 3.
    let found = ok(eval(&cx, &env, body));
    assert!(
        matches!(&found, Value::Rigid(Head::Var(level), spine) if level.0 == 3 && spine.is_empty())
    );
    leave_branch(&mut cx, &mut locals, entered);
}

#[test]
fn the_match_on_a_value_that_holds_a_twin_has_the_type_of_its_motive() {
    let (mut cx, mut levels, mut locals, term, _) = boxed_twin();
    let found = ok(type_of(&mut cx, &mut levels, &mut locals, term));
    assert!(matches!(found, Value::TypeCon(..)));
}

// ---- concrete places ----------------------------------------------------------

/// Under [a, x, p] where `a: Place`, `x: u64` and `p: Ptr(u64, heap, whole,
/// a)`: the context to type place terms in, and the terms `build` made.
fn place_scope(
    build: impl FnOnce(&mut Memory) -> Vec<TermId>,
) -> (Cx, LevelGraph, Locals, Vec<TermId>) {
    let mut m = Memory::new();
    let alloc = m.b.var(1);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let terms = build(&mut m);
    let levels = m.b.level_graph();
    let cx = m.b.take_cx();
    let mut locals = Locals::new();
    let place_ty = ok(eval(&cx, &locals.env().clone(), m.place_ty));
    locals.push_bound(place_ty);
    let u64_ty = ok(eval(&cx, &locals.env().clone(), m.u64_ty));
    locals.push_bound(u64_ty);
    let ptr_ty = ok(eval(&cx, &locals.env().clone(), ptr));
    locals.push_bound(ptr_ty);
    (cx, levels, locals, terms)
}

#[test]
fn a_concrete_place_that_names_a_cell_in_scope_is_a_term_of_place() {
    let (mut cx, mut levels, mut locals, terms) = place_scope(|m| {
        let x = m.b.cell(1);
        let p = m.b.cell(0);
        let pointee = m.b.val_place(p);
        vec![m.b.place_term(x), m.b.place_term(pointee)]
    });
    for term in terms {
        let found = ok(type_of(&mut cx, &mut levels, &mut locals, term));
        let place = cx.signature().builtins().place;
        assert!(
            matches!(found, Value::Rigid(Head::Global(id), _) if Some(id) == place),
            "a place is a term of `Place`"
        );
    }
}

#[test]
fn a_concrete_place_that_names_no_cell_is_refused() {
    // `x` holds no pointer, so it has no `val`; a variable of type `Place`
    // is no cell; and a variable past the scope is not in it.
    let (mut cx, mut levels, mut locals, terms) = place_scope(|m| {
        let x = m.b.cell(1);
        let no_pointee = m.b.val_place(x);
        let a = m.b.abstract_place(2);
        let far = m.b.cell(9);
        vec![
            m.b.place_term(no_pointee),
            m.b.place_term(a),
            m.b.place_term(far),
        ]
    });
    for term in terms {
        assert!(type_of(&mut cx, &mut levels, &mut locals, term).is_err());
    }
}

// ---- places, in the spelling of places -------------------------------------------

/// The context whose binders have the types `types`, each a term under the
/// binders before it, with the terms the caller built in `m` meanwhile.
fn scope_of_types(mut m: Memory, types: &[TermId]) -> (Cx, LevelGraph, Locals, Memory) {
    let levels = m.b.level_graph();
    let cx = m.b.take_cx();
    let mut locals = Locals::new();
    for ty in types {
        let value = ok(eval(&cx, &locals.env().clone(), *ty));
        locals.push_bound(value);
    }
    (cx, levels, locals, m)
}

/// Whether the term is of the type `Place`.
fn is_place(cx: &Cx, found: &Value) -> bool {
    let place = cx.signature().builtins().place;
    matches!(found, Value::Rigid(Head::Global(id), _) if Some(*id) == place)
}

/// A `match` on the list `l` of the scope `[x, y, l]` whose branches are the
/// concrete places `nil` and `cons`, each an index under its own fields: none
/// for `.Nil` and two for `.Cons`.
fn a_match_giving(m: &mut Memory, nil: u32, cons: u32) -> TermId {
    let l = m.b.var(0);
    let nil_cell = m.b.cell(nil);
    let cons_cell = m.b.cell(cons);
    let for_nil = m.b.place_term(nil_cell);
    let for_cons = m.b.place_term(cons_cell);
    m.b.match_on(
        l,
        m.list,
        m.place_ty,
        &[(m.nil, for_nil), (m.cons, for_cons)],
    )
}

/// The scope `[x: u64, y: u64, l: List(u64)]` and the terms `build` made.
fn list_scope(
    build: impl FnOnce(&mut Memory) -> Vec<TermId>,
) -> (Cx, LevelGraph, Locals, Vec<TermId>) {
    let mut m = Memory::new();
    let list = m.list_of(m.u64_ty);
    let types = [m.u64_ty, m.u64_ty, list];
    let terms = build(&mut m);
    let (cx, levels, locals, _) = scope_of_types(m, &types);
    (cx, levels, locals, terms)
}

#[test]
fn a_place_given_by_a_match_of_places_is_a_term_of_place() {
    // Each branch names a cell in scope under its own fields: `x` for `.Nil`,
    // and for `.Cons` its `head` (the second binder out) and `y`.
    let (mut cx, mut levels, mut locals, terms) = list_scope(|m| {
        let of_x = a_match_giving(m, 2, 1);
        let of_y = a_match_giving(m, 1, 3);
        let mut found = Vec::new();
        for branches in [of_x, of_y] {
            let given = m.b.place(Place::Term(branches));
            found.push(m.b.place_term(given));
            found.push(branches);
        }
        found
    });
    for term in terms {
        let found = ok(type_of(&mut cx, &mut levels, &mut locals, term));
        assert!(is_place(&cx, &found), "a place a term gives is a `Place`");
    }
}

#[test]
fn a_place_given_by_a_match_that_names_no_cell_in_a_branch_is_refused() {
    // `.Nil` binds no field, so the fourth binder out is past the scope
    // there; and `.Cons` names a cell that does not exist at all.
    let (mut cx, mut levels, mut locals, terms) = list_scope(|m| {
        let in_nil = a_match_giving(m, 3, 3);
        let in_cons = a_match_giving(m, 2, 9);
        let mut found = Vec::new();
        for branches in [in_nil, in_cons] {
            let given = m.b.place(Place::Term(branches));
            found.push(m.b.place_term(given));
        }
        found
    });
    for term in terms {
        assert!(type_of(&mut cx, &mut levels, &mut locals, term).is_err());
    }
}

#[test]
fn a_place_given_by_a_term_that_is_not_of_type_place_is_refused() {
    let (mut cx, mut levels, mut locals, terms) = list_scope(|m| {
        // A number, and a `match` whose branches are numbers.
        let number = m.b.u64_lit(4);
        let l = m.b.var(0);
        let one = m.b.u64_lit(1);
        let two = m.b.u64_lit(2);
        let numbers =
            m.b.match_on(l, m.list, m.u64_ty, &[(m.nil, one), (m.cons, two)]);
        let mut found = Vec::new();
        for term in [number, numbers] {
            let given = m.b.place(Place::Term(term));
            found.push(m.b.place_term(given));
        }
        found
    });
    for term in terms {
        assert!(type_of(&mut cx, &mut levels, &mut locals, term).is_err());
    }
}

#[test]
fn a_lend_type_over_a_place_a_term_gives_is_a_type() {
    let (mut cx, mut levels, mut locals, terms) = list_scope(|m| {
        let branches = a_match_giving(m, 2, 3);
        let given = m.b.place(Place::Term(branches));
        let reader = m.b.ref_ty(m.u64_ty, given);
        // A branch that names no cell makes the type ill-formed.
        let broken = a_match_giving(m, 7, 3);
        let given = m.b.place(Place::Term(broken));
        let refused = m.b.ref_ty(m.u64_ty, given);
        vec![reader, refused]
    });
    let ok_type = ok(type_of(&mut cx, &mut levels, &mut locals, terms[0]));
    assert!(matches!(ok_type, Value::Sort(..)));
    assert!(type_of(&mut cx, &mut levels, &mut locals, terms[1]).is_err());
}

#[test]
fn the_place_of_static_data_is_a_term_of_place_and_types_a_frozen_reader() {
    let (mut cx, mut levels, mut locals, terms) = list_scope(|m| {
        let fixed = m.b.place(Place::Static);
        let frozen = m.b.ref_ty(m.u64_ty, fixed);
        let three = m.b.nat_lit(3);
        let array = m.b.array(m.u64_ty, three);
        let of_array = m.b.ref_ty(array, fixed);
        vec![m.b.place_term(fixed), frozen, of_array]
    });
    let found = ok(type_of(&mut cx, &mut levels, &mut locals, terms[0]));
    assert!(is_place(&cx, &found));
    for ty in &terms[1..] {
        let found = ok(type_of(&mut cx, &mut levels, &mut locals, *ty));
        assert!(matches!(found, Value::Sort(..)));
    }
}

#[test]
fn static_data_is_no_cell_to_read_lend_or_point_into() {
    // Nothing is known of what it holds, so a lend of it, a read of it and
    // a `deref` of it are refused.
    let (mut cx, mut levels, mut locals, terms) = list_scope(|m| {
        let fixed = m.b.place(Place::Static);
        let lend = m.b.lend(lus_core::term::LendKind::Ref, fixed);
        let read = m.b.read(fixed);
        let into = m.b.val_place(fixed);
        let content = m.b.val(fixed);
        let inside = m.b.place_term(into);
        vec![lend, read, content, inside]
    });
    for term in terms {
        assert!(type_of(&mut cx, &mut levels, &mut locals, term).is_err());
    }
}

/// The scope `[x: u64, r: Ref u64 x, rr: Ref (Ref u64 x) r]`: a lend of a lend,
/// and the terms `build` made.
fn lend_scope(
    build: impl FnOnce(&mut Memory) -> Vec<TermId>,
) -> (Cx, LevelGraph, Locals, Vec<TermId>) {
    let mut m = Memory::new();
    let x = m.b.cell(0);
    let r_type = m.b.ref_ty(m.u64_ty, x);
    // Under `[x, r]`, `x` is one binder out and `r` is the innermost.
    let x_out = m.b.cell(1);
    let of_x = m.b.ref_ty(m.u64_ty, x_out);
    let r = m.b.cell(0);
    let rr_type = m.b.ref_ty(of_x, r);
    let types = [m.u64_ty, r_type, rr_type];
    let terms = build(&mut m);
    let (cx, levels, locals, _) = scope_of_types(m, &types);
    (cx, levels, locals, terms)
}

#[test]
fn a_lend_of_a_lend_points_to_the_variable_that_holds_the_lend() {
    // In the scope [x, r, rr]: `rr.deref` is the cell of `r`, which holds a
    // `Ref u64`, and `rr.deref.deref` is the cell of `x`, which holds a
    // `u64`. The value `ref r` lends the variable `r`.
    let (mut cx, mut levels, mut locals, terms) = lend_scope(|m| {
        let rr = m.b.cell(0);
        let once = m.b.val(rr);
        let rr_again = m.b.cell(0);
        let through = m.b.val_place(rr_again);
        let twice = m.b.val(through);
        let r = m.b.cell(1);
        let of_r = m.b.lend(lus_core::term::LendKind::Ref, r);
        vec![once, twice, of_r]
    });
    let content = cx.signature().builtins().content;
    let held: Vec<Value> = terms
        .iter()
        .map(|term| ok(type_of(&mut cx, &mut levels, &mut locals, *term)))
        .collect();
    // `Content(Ref u64 x)`, then `Content(u64)`.
    let Value::TypeCon(id, args) = &held[0] else {
        panic!("the content of a cell is a `Content`");
    };
    assert_eq!(Some(*id), content);
    assert!(matches!(
        args.first(),
        Some(Value::Lent(lus_core::term::LendKind::Ref, _))
    ));
    let Value::TypeCon(id, args) = &held[1] else {
        panic!("the content of a cell is a `Content`");
    };
    assert_eq!(Some(*id), content);
    assert!(!matches!(args.first(), Some(Value::Lent(..))));
    // `ref r` is a reader of the variable `r`, whose content is a reader.
    let Value::Lent(lus_core::term::LendKind::Ref, parts) = &held[2] else {
        panic!("a lend has the type of a lend");
    };
    assert!(matches!(
        parts.0,
        Value::Lent(lus_core::term::LendKind::Ref, _)
    ));
    assert!(matches!(parts.1, lus_core::value::PlaceValue::Cell(Lvl(1))));
}

#[test]
fn a_cell_that_holds_no_pointer_and_no_lend_has_no_deref() {
    let (mut cx, mut levels, mut locals, terms) = lend_scope(|m| {
        // `x` holds a `u64`.
        let x = m.b.cell(2);
        let content = m.b.val(x);
        // Past the lend of a lend, `rr.deref.deref.deref` reaches a `u64`.
        let rr = m.b.cell(0);
        let once = m.b.val_place(rr);
        let twice = m.b.val_place(once);
        let thrice = m.b.val(twice);
        vec![content, thrice]
    });
    for term in terms {
        assert!(type_of(&mut cx, &mut levels, &mut locals, term).is_err());
    }
}

// ---- the type a cell holds, and its twins ---------------------------------------

/// The memory fixture with `Eq(T, left, right)` and its `refl`, and `Unit`.
struct Cells {
    m: Memory,
    eq: TypeConId,
    refl: CtorId,
}

fn cells() -> Cells {
    let mut m = Memory::new();
    let sort = m.b.sort();
    let t_param = m.b.erased("T", sort);
    let t_var = m.b.var(0);
    let left = m.b.erased("left", t_var);
    let t_again = m.b.var(1);
    let right = m.b.erased("right", t_again);
    let eq = m.b.declare_type("Eq", &[t_param, left], &[right]);
    let left_in_result = m.b.var(0);
    let refl = m.b.declare_ctor(eq, "refl", &[], &[left_in_result]);
    m.b.signature.builtins_mut().eq = Some(eq);
    let unit = m.b.declare_type_of("Unit", &[], &[], Some(Class::Many));
    let _ = m.b.declare_ctor(unit, "unit", &[], &[]);
    m.b.signature.builtins_mut().unit = Some(unit);
    Cells { m, eq, refl }
}

impl Cells {
    /// `Eq(u64, left, right)`.
    fn eq_u64(&mut self, left: TermId, right: TermId) -> TermId {
        let head = self.m.b.type_con(self.eq);
        let u64_ty = self.m.u64_ty;
        self.m.b.app(head, &[u64_ty, left, right])
    }

    /// `(a: u64, h: 0 Eq(u64, a, right))`, where `right` is a term under `a`.
    fn pair_with_proof(&mut self, right: TermId) -> TermId {
        let a = self.m.b.binder(Mark::Many, "a", self.m.u64_ty);
        let left = self.m.b.var(0);
        let proof = self.eq_u64(left, right);
        let h = self.m.b.written(Written::Ghost, "h", proof);
        self.m.b.tuple_ty(&[a, h])
    }

    /// `a: Place, p: Ptr(elem, heap, whole, a)`, `elem` a term under `a`.
    fn pointer(&mut self, elem: TermId) -> Vec<(TermId, Option<Place>)> {
        let alloc = self.m.b.var(0);
        let ptr = self.m.ptr_of(elem, self.m.heap, alloc);
        vec![(self.m.place_ty, None), (ptr, None)]
    }
}

/// The context of `scope`, each binder a twin of its place when it names
/// one, as a function brings its parameters in.
fn twin_scope(c: Cells, scope: &[(TermId, Option<Place>)]) -> (Cx, LevelGraph, Locals) {
    let mut m = c.m;
    let levels = m.b.level_graph();
    let cx = m.b.take_cx();
    let mut locals = Locals::new();
    for (ty, twin) in scope {
        let value = ok(eval(&cx, &locals.env().clone(), *ty));
        ok(locals.push_bound_twin(&cx, value, *twin, 0));
    }
    (cx, levels, locals)
}

/// Whether two types convert under the scope.
fn converts(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: &Locals,
    one: &Value,
    other: &Value,
) -> bool {
    let at = lus_core::conv::ConvAt {
        depth: locals.depth(),
        mode: lus_core::conv::ConvMode::Full,
        origin: Origin::CHECKER,
    };
    ok(lus_core::conv::convert(
        cx,
        levels,
        at,
        one,
        other,
        &mut lus_core::conv::NoSolving,
    ))
    .is_equal()
}

#[test]
fn a_read_after_a_write_of_another_type_has_the_type_written_and_proves_no_more() {
    // function (a: 0 Place, p: Ptr((a: u64, h: 0 Eq(u64, a, 0)))) {
    //     twin p.val = .Init((5, refl)) at `(a: u64, h: 0 Eq(u64, a, a))`;
    //     (read p.val).h
    // }
    // The cell holds the type written, which has the layout declared, so the
    // proof read back is `Eq(u64, 5, 5)` and never `Eq(u64, 5, 0)`.
    let mut c = cells();
    let zero = c.m.b.u64_lit(0);
    let declared = c.pair_with_proof(zero);
    let scope = c.pointer(declared);
    let same_a = c.m.b.var(0);
    let written = c.pair_with_proof(same_a);
    let five = c.m.b.u64_lit(5);
    let refl = c.m.b.ctor(c.refl);
    let u64_ty = c.m.u64_ty;
    let five_again = c.m.b.u64_lit(5);
    let proof = c.m.b.app(refl, &[u64_ty, five_again]);
    let pair = c.m.b.tuple(written, &[five, proof]);
    let full = c.m.init_of(written, pair);
    let content = c.m.cell_of(written);
    let p = c.m.b.cell(0);
    let p_after = c.m.b.cell(1);
    let pointee = c.m.b.val_place(p_after);
    let read = c.m.b.read(pointee);
    let field = c.m.b.proj(read, 1, "h");
    let term = c.m.b.twin_let(Place::Val(p), content, full, field);
    let (five, zero) = (c.m.b.u64_lit(5), c.m.b.u64_lit(0));
    let proved = c.eq_u64(five, zero);
    let (five, five_again) = (c.m.b.u64_lit(5), c.m.b.u64_lit(5));
    let honest = c.eq_u64(five, five_again);
    let (mut cx, mut levels, mut locals) = twin_scope(c, &scope);
    let found = ok(type_of(&mut cx, &mut levels, &mut locals, term));
    let env = locals.env().clone();
    let proved = ok(eval(&cx, &env, proved));
    let honest = ok(eval(&cx, &env, honest));
    assert!(converts(&mut cx, &mut levels, &locals, &found, &honest));
    assert!(!converts(&mut cx, &mut levels, &locals, &found, &proved));
}

/// The globals a bound and an apartness are read with: `nat` of a `u64`,
/// `Lt` and `Not`, each declared with no body and set as the builtin.
struct Facts {
    nat: GlobalId,
    lt: GlobalId,
    not: GlobalId,
}

impl Cells {
    fn facts(&mut self) -> Facts {
        let i = self.m.b.binder(Mark::Many, "i", self.m.u64_ty);
        let nat_ty = self.m.nat_ty;
        let ty = self.m.b.pi(&[i], nat_ty);
        let nat = self.m.b.declare("nat", ty);
        let m = self.m.b.binder(Mark::Many, "m", nat_ty);
        let n = self.m.b.binder(Mark::Many, "n", nat_ty);
        let sort = self.m.b.sort();
        let ty = self.m.b.pi(&[m, n], sort);
        let lt = self.m.b.declare("Lt", ty);
        let sort = self.m.b.sort();
        let fact = self.m.b.binder(Mark::Many, "P", sort);
        let sort = self.m.b.sort();
        let ty = self.m.b.pi(&[fact], sort);
        let not = self.m.b.declare("Not", ty);
        let builtins = self.m.b.signature.builtins_mut();
        builtins.nat_of_u64 = Some(nat);
        builtins.lt = Some(lt);
        builtins.not = Some(not);
        Facts { nat, lt, not }
    }

    /// `nat(i)`.
    fn nat_of(&mut self, facts: &Facts, index: TermId) -> TermId {
        let nat = self.m.b.global(facts.nat);
        self.m.b.app(nat, &[index])
    }

    /// `Lt(nat(i), n)`.
    fn lt_nat(&mut self, facts: &Facts, index: TermId, len: TermId) -> TermId {
        let number = self.nat_of(facts, index);
        let lt = self.m.b.global(facts.lt);
        self.m.b.app(lt, &[number, len])
    }

    /// `Not(Eq(Nat, nat(i), nat(j)))`.
    fn apart(&mut self, facts: &Facts, i: TermId, j: TermId) -> TermId {
        let (one, other) = (self.nat_of(facts, i), self.nat_of(facts, j));
        let head = self.m.b.type_con(self.eq);
        let nat_ty = self.m.nat_ty;
        let same = self.m.b.app(head, &[nat_ty, one, other]);
        let not = self.m.b.global(facts.not);
        self.m.b.app(not, &[same])
    }
}

/// `a: Place, p: Ptr([u64; 4], heap, whole, a), i: u64`, and a read of
/// `p.val[index]`, where `index` is built under that scope.
fn read_of_an_element(index: impl FnOnce(&mut Cells) -> TermId) -> Result<Value, CoreError> {
    let mut c = cells();
    c.facts();
    let four = c.m.b.nat_lit(4);
    let array = c.m.b.array(c.m.u64_ty, four);
    let mut scope = c.pointer(array);
    scope.push((c.m.u64_ty, None));
    let index = index(&mut c);
    let p = c.m.b.cell(1);
    let pointee = c.m.b.val_place(p);
    let at = c.m.b.index_place(pointee, index);
    let read = c.m.b.read(at);
    let (mut cx, mut levels, mut locals) = twin_scope(c, &scope);
    type_of(&mut cx, &mut levels, &mut locals, read)
}

#[test]
fn a_read_at_a_closed_index_past_the_length_is_refused() {
    let past = read_of_an_element(|c| c.m.b.u64_lit(7));
    assert_eq!(past.err(), Some(CoreError::Malformed));
    let past = read_of_an_element(|c| c.m.b.nat_lit(4));
    assert_eq!(past.err(), Some(CoreError::Malformed));
    let inside = read_of_an_element(|c| c.m.b.u64_lit(3));
    assert!(inside.is_ok());
}

#[test]
fn a_read_at_a_variable_index_with_no_bound_in_scope_is_refused() {
    let found = read_of_an_element(|c| c.m.b.var(0));
    assert_eq!(found.err(), Some(CoreError::Malformed));
}

#[test]
fn a_read_and_a_write_at_a_variable_index_with_its_bound_in_scope_are_accepted() {
    // a: Place, p: Ptr([u64; 4]), i: u64, in_bounds: Lt(nat(i), 4), and
    // `p.val[i]` read, then written.
    let mut c = cells();
    let facts = c.facts();
    let four = c.m.b.nat_lit(4);
    let array = c.m.b.array(c.m.u64_ty, four);
    let mut scope = c.pointer(array);
    scope.push((c.m.u64_ty, None));
    let (i, four) = (c.m.b.var(0), c.m.b.nat_lit(4));
    let bound = c.lt_nat(&facts, i, four);
    scope.push((bound, None));
    let at = |c: &mut Cells| {
        let p = c.m.b.cell(2);
        let pointee = c.m.b.val_place(p);
        let i = c.m.b.var(1);
        c.m.b.index_place(pointee, i)
    };
    let read = at(&mut c);
    let read = c.m.b.read(read);
    let written = at(&mut c);
    let seven = c.m.b.u64_lit(7);
    let write = c.m.b.write(written, seven);
    let (mut cx, mut levels, mut locals) = twin_scope(c, &scope);
    assert!(type_of(&mut cx, &mut levels, &mut locals, read).is_ok());
    assert!(type_of(&mut cx, &mut levels, &mut locals, write).is_ok());
}

/// `a: Place, p: Ptr([u64; 4]), i: u64, j: u64`, with `apart:
/// Not(Eq(Nat, nat(i), nat(j)))` after them when `with_apart`, and twins of
/// `p.val[first]` then of `p.val[second]`, each index built under the scope.
fn two_element_twins(
    with_apart: bool,
    first: impl Fn(&mut Cells) -> TermId,
    second: impl Fn(&mut Cells) -> TermId,
) -> Result<Value, CoreError> {
    let mut c = cells();
    let facts = c.facts();
    let four = c.m.b.nat_lit(4);
    let array = c.m.b.array(c.m.u64_ty, four);
    let mut scope = c.pointer(array);
    scope.push((c.m.u64_ty, None));
    scope.push((c.m.u64_ty, None));
    if with_apart {
        let (i, j) = (c.m.b.var(1), c.m.b.var(0));
        let apart = c.apart(&facts, i, j);
        scope.push((apart, None));
    }
    let pointer = if with_apart { 3 } else { 2 };
    let element = |c: &mut Cells, index: TermId, under: u32| {
        let p = c.m.b.cell(pointer + under);
        let pointee = c.m.b.val_place(p);
        Place::Index(pointee, index)
    };
    let u64_ty = c.m.u64_ty;
    let body = c.m.b.u64_lit(0);
    let index = second(&mut c);
    let shifted = shift(&mut c, index);
    let place = element(&mut c, shifted, 1);
    let content = c.m.cell_of(u64_ty);
    let seven = c.m.b.u64_lit(7);
    let full = c.m.init_of(u64_ty, seven);
    let inner = c.m.b.twin_let(place, content, full, body);
    let index = first(&mut c);
    let place = element(&mut c, index, 0);
    let content = c.m.cell_of(u64_ty);
    let five = c.m.b.u64_lit(5);
    let full = c.m.init_of(u64_ty, five);
    let term = c.m.b.twin_let(place, content, full, inner);
    let (mut cx, mut levels, mut locals) = twin_scope(c, &scope);
    type_of(&mut cx, &mut levels, &mut locals, term)
}

/// An index built under the scope, read one binder deeper: a variable
/// moves out by one, and a literal stays.
fn shift(c: &mut Cells, index: TermId) -> TermId {
    match c.m.b.store.term(index) {
        Some(Term::Var(ix)) => c.m.b.var(ix.0 + 1),
        _ => index,
    }
}

/// `i` and `j` in the scope of [`two_element_twins`].
fn index_i(with_apart: bool) -> impl Fn(&mut Cells) -> TermId {
    move |c| c.m.b.var(if with_apart { 2 } else { 1 })
}

fn index_j(with_apart: bool) -> impl Fn(&mut Cells) -> TermId {
    move |c| c.m.b.var(if with_apart { 1 } else { 0 })
}

#[test]
fn twins_of_two_cells_of_one_array_are_made_where_their_indices_are_decided_apart() {
    assert!(two_element_twins(true, index_i(true), index_j(true)).is_ok());
    // Two closed numbers that differ are apart, and one index twice is one cell.
    assert!(two_element_twins(false, |c| c.m.b.u64_lit(0), |c| c.m.b.u64_lit(1)).is_ok());
    assert!(two_element_twins(false, index_i(false), index_i(false)).is_ok());
}

#[test]
fn twins_of_two_cells_of_one_array_are_refused_where_nothing_decides_them_apart() {
    let found = two_element_twins(false, index_i(false), index_j(false));
    assert_eq!(found.err(), Some(CoreError::Malformed));
    let found = two_element_twins(false, |c| c.m.b.u64_lit(2), |c| c.m.b.u64_lit(2));
    assert!(found.is_ok(), "one closed index twice is one cell");
}

/// A write of `value` into `p.val`, with `p: Ptr([u64; 2])`.
fn write_of_an_array(value: impl FnOnce(&mut Cells) -> TermId) -> Result<Value, CoreError> {
    let mut c = cells();
    let two = c.m.b.nat_lit(2);
    let array = c.m.b.array(c.m.u64_ty, two);
    let scope = c.pointer(array);
    let value = value(&mut c);
    let p = c.m.b.cell(0);
    let pointee = c.m.b.val_place(p);
    let write = c.m.b.write(pointee, value);
    let (mut cx, mut levels, mut locals) = twin_scope(c, &scope);
    type_of(&mut cx, &mut levels, &mut locals, write)
}

fn numbers(c: &mut Cells, count: u64) -> TermId {
    let items: Vec<TermId> = (0..count).map(|n| c.m.b.u64_lit(n)).collect();
    let u64_ty = c.m.u64_ty;
    c.m.b.list(u64_ty, &items)
}

fn repeated(c: &mut Cells, count: u64) -> TermId {
    let (u64_ty, seven, count) = (c.m.u64_ty, c.m.b.u64_lit(7), c.m.b.nat_lit(count));
    c.m.b.repeat(u64_ty, seven, count)
}

#[test]
fn a_list_literal_of_the_length_of_an_array_is_one() {
    assert!(write_of_an_array(|c| numbers(c, 2)).is_ok());
    assert!(write_of_an_array(|c| repeated(c, 2)).is_ok());
}

#[test]
fn a_list_literal_of_another_length_is_no_array() {
    let found = write_of_an_array(|c| numbers(c, 3));
    assert_eq!(found.err(), Some(CoreError::Malformed));
    let found = write_of_an_array(|c| repeated(c, 1));
    assert_eq!(found.err(), Some(CoreError::Malformed));
}

fn empty_cells(c: &mut Cells, count: usize) -> TermId {
    let cell = c.m.cell_of(c.m.u64_ty);
    let items: Vec<TermId> = (0..count).map(|_| c.m.uninit_of(c.m.u64_ty)).collect();
    c.m.b.list(cell, &items)
}

/// The type of the list of the one item `item`, written at the element
/// type `Array(u64, 2)`, under one variable of type `List(Content(u64))`:
/// the item is checked against the array.
fn as_an_array_of_two(item: impl FnOnce(&mut Cells) -> TermId) -> Result<Value, CoreError> {
    let mut c = cells();
    let two = c.m.b.nat_lit(2);
    let array = c.m.b.array(c.m.u64_ty, two);
    let cell = c.m.cell_of(c.m.u64_ty);
    let cells = c.m.list_of(cell);
    let item = item(&mut c);
    let list = c.m.b.list(array, &[item]);
    let (mut cx, mut levels, mut locals) = twin_scope(c, &[(cells, None)]);
    type_of(&mut cx, &mut levels, &mut locals, list)
}

#[test]
fn a_list_of_contents_is_an_array_only_at_its_length() {
    // `lang.md` 2.10: an erased `Array(T, n)` is a `List(Content(T))` of
    // length `n`.
    assert_eq!(as_an_array_of_two(|c| empty_cells(c, 2)).err(), None);
    let found = as_an_array_of_two(|c| empty_cells(c, 3));
    assert_eq!(found.err(), Some(CoreError::Malformed));
    let found = as_an_array_of_two(|c| empty_cells(c, 0));
    assert_eq!(found.err(), Some(CoreError::Malformed));
    // The items written out are counted, whatever they end in.
    let two_more = |c: &mut Cells, tail: TermId| {
        let cell = c.m.cell_of(c.m.u64_ty);
        let empty = c.m.uninit_of(c.m.u64_ty);
        let cons = c.m.b.ctor(c.m.cons);
        let one = c.m.b.app(cons, &[cell, empty, tail]);
        let cons = c.m.b.ctor(c.m.cons);
        c.m.b.app(cons, &[cell, empty, one])
    };
    let found = as_an_array_of_two(|c| {
        let cell = c.m.cell_of(c.m.u64_ty);
        let nil = c.m.b.ctor(c.m.nil);
        let nil = c.m.b.app(nil, &[cell]);
        two_more(c, nil)
    });
    assert_eq!(found.err(), None);
    // A list whose length nothing decides is no array, and neither is one
    // that is two items longer.
    let found = as_an_array_of_two(|c| c.m.b.var(0));
    assert_eq!(found.err(), Some(CoreError::Malformed));
    let found = as_an_array_of_two(|c| {
        let tail = c.m.b.var(0);
        two_more(c, tail)
    });
    assert_eq!(found.err(), Some(CoreError::Malformed));
}

/// Whether the two tuple types, each closed, have one layout.
fn one_layout(build: impl FnOnce(&mut Cells) -> (TermId, TermId)) -> bool {
    let mut c = cells();
    let (one, other) = build(&mut c);
    let (mut cx, mut levels, mut locals) = twin_scope(c, &[]);
    let env = locals.env().clone();
    let one = ok(eval(&cx, &env, one));
    let other = ok(eval(&cx, &env, other));
    ok(lus_core::check::typing::same_layout(
        &mut cx,
        &mut levels,
        &mut locals,
        &one,
        &other,
    ))
}

#[test]
fn an_erased_field_and_a_runtime_field_are_never_one_layout() {
    // `(a: 0 u64, b: u64)` holds one word and `(a: u64, b: u64)` two.
    assert!(!one_layout(|c| {
        let a = c.m.b.written(Written::Ghost, "a", c.m.u64_ty);
        let b = c.m.b.binder(Mark::Many, "b", c.m.u64_ty);
        let ghost = c.m.b.tuple_ty(&[a, b]);
        let a = c.m.b.binder(Mark::Many, "a", c.m.u64_ty);
        let b = c.m.b.binder(Mark::Many, "b", c.m.u64_ty);
        (ghost, c.m.b.tuple_ty(&[a, b]))
    }));
    // `(a: u64, h: 0 Nat, b: u64)` and `(a: u64, b: u64)` are two words each:
    // the erased field is removed before the fields are compared.
    assert!(one_layout(|c| {
        let a = c.m.b.binder(Mark::Many, "a", c.m.u64_ty);
        let h = c.m.b.written(Written::Ghost, "h", c.m.nat_ty);
        let b = c.m.b.binder(Mark::Many, "b", c.m.u64_ty);
        let with_proof = c.m.b.tuple_ty(&[a, h, b]);
        let a = c.m.b.binder(Mark::Many, "a", c.m.u64_ty);
        let b = c.m.b.binder(Mark::Many, "b", c.m.u64_ty);
        (with_proof, c.m.b.tuple_ty(&[a, b]))
    }));
}

#[test]
fn an_erased_family_of_types_is_part_of_the_layout() {
    // `Wrap(F: 0 function (Nat) -> Type)`: `Wrap(F)` and `Wrap(G)` hold what
    // `F` and `G` pick, so they have one layout only when `F` and `G` are one.
    let family = |c: &mut Cells| {
        let n = c.m.b.binder(Mark::Many, "n", c.m.nat_ty);
        let sort = c.m.b.sort();
        c.m.b.pi(&[n], sort)
    };
    let wrap_of = |c: &mut Cells, pick: &[&str]| {
        let ty = family(c);
        let f = c.m.b.erased("F", ty);
        let wrap = c.m.b.declare_type("Wrap", &[f], &[]);
        let picked: Vec<TermId> = pick
            .iter()
            .map(|name| {
                let ty = family(c);
                let id = c.m.b.declare(name, ty);
                c.m.b.global(id)
            })
            .collect();
        let head = c.m.b.type_con(wrap);
        let one = c.m.b.app(head, &picked[..1]);
        let head = c.m.b.type_con(wrap);
        let other = c.m.b.app(head, &picked[picked.len() - 1..]);
        (one, other)
    };
    assert!(!one_layout(|c| wrap_of(c, &["F", "G"])));
    assert!(one_layout(|c| wrap_of(c, &["F"])));
}

#[test]
fn a_twin_keyed_at_static_data_is_refused() {
    // Static data names no cell, so nothing stands for its content.
    let mut c = cells();
    let content = c.m.cell_of(c.m.u64_ty);
    let (cx, _, mut locals) = twin_scope(c, &[]);
    let ty = ok(eval(&cx, &locals.env().clone(), content));
    let pushed = locals.push_bound_twin(&cx, ty, Some(Place::Static), 0);
    assert_eq!(pushed.err(), Some(CoreError::Malformed));
}
