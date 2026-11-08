//! Typing of core terms, on terms made by hand with
//! `lus_core::testing`.
//!
//! A type is shown by quoting it and printing it under the names of the scope,
//! so that each test reads like the program it stands for. `Folded` keeps
//! every call as it was written; `Unfolded` forces at every node, which is how
//! a test sees what a branch taught the context.
//!
//! The classes the passes read here are those of `lang.md` 1.3, rule 2: `Natural`
//! is `ghost`, a `u64` declared `free Type` is `free`, a `Heap` declared `linear Type` is
//! `linear`, and a variable of bare `Type` is not known and counts as `linear`.

use lus_core::check::CheckCode;
use lus_core::check::typing::{Entered, Locals, callee_binders, enter_branch, enter_branch_at};
use lus_core::check::typing::{class_above, class_at, field_type, leave_branch, type_of};
use lus_core::check::usage::check_body;
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::nat::BigUint;
use lus_core::print::{PrintOptions, print_open_term};
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::{Arm, Memory, Prelude};
use lus_core::value::Value;
use lus_term::check::CheckInfo;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, CtorId, GlobalId, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_term::integer::IntegerType;
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::Written;
use lus_term::term::{Binder, BranchData, FixKind, MatchData, Range, SortClass, Term, Unfold};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The prelude moved into a context, with a scope that typing and the printer
/// read together: one name for each binder.
struct Run<'r> {
    p: Prelude,
    cx: Cx<'r>,
    levels: LevelGraph,
    locals: Locals<'r>,
    scope: Vec<Name>,
}

impl<'r> Run<'r> {
    fn of(mut p: Prelude, region: &'r Region) -> Run<'r> {
        let levels = p.b.level_graph();
        let cx = p.b.take_cx(region);
        Run {
            p,
            cx,
            levels,
            locals: Locals::new(region),
            scope: Vec::new(),
        }
    }

    /// The type of a term, or a test that fails.
    fn ty(&mut self, term: TermId) -> Value<'r> {
        ok(self.try_ty(term))
    }

    /// The type of a term, whatever the answer.
    fn try_ty(&mut self, term: TermId) -> Result<Value<'r>, CoreError> {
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

    fn show(&mut self, value: &Value<'r>) -> String {
        self.show_with(value, QuoteMode::Folded)
    }

    fn show_with(&mut self, value: &Value<'r>, mode: QuoteMode) -> String {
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
        let env = *self.locals.env();
        let value = ok(eval(&self.cx, &env, ty));
        self.bind_value(text, value)
    }

    /// The same, with the type as a value.
    fn bind_value(&mut self, text: &str, ty: Value<'r>) -> Lvl {
        let name = self.p.b.name(text);
        self.push(name, ty)
    }

    /// The same, with the name as the core carries it.
    fn push(&mut self, name: Name, ty: Value<'r>) -> Lvl {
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
    fn value(&mut self, term: TermId) -> Value<'r> {
        let env = *self.locals.env();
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

    /// The same, whatever the answer, through the entry that starts the count.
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

/// `Vect(A: Type)` indexed by a `Natural`, with `vnil` and `vcons`: a type whose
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

    // vcons(k: Natural, head: A, tail: Vect(A, k)) : Vect(A, succ(k))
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

/// A tuple type `(free count: Natural, linear data: Vect(Natural, count))`: the type of its second
/// field mentions its first.
fn vector_tuple(p: &mut Prelude, vect: &Vect) -> TermId {
    let nat_ty = p.nat_ty;
    let len = p.b.written(Written::None, "count", nat_ty);
    let head = p.b.type_con(vect.type_con);
    let nat = p.b.type_con(p.nat);
    // Under [len]: `count` is index 0.
    let len_in_ty = p.b.var(0);
    let data_ty = p.b.app(head, &[nat, len_in_ty]);
    let data = p.b.written(Written::Once, "data", data_ty);
    p.b.tuple_ty(&[len, data])
}

// ---- one rule for each form -------------------------------------------------

/// The value form of a `constant` is read by its items where the term says an
/// array: the term carries the proof of the length, which only 3.1 may
/// decide (`lang.md` 2.15, 3.4), so `[1, 2]` stands for an `Array(Natural, n)`.
#[test]
fn the_value_form_of_a_const_array_is_read_by_its_items() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let n_var = p.b.var(0);
    let array_ty = p.b.array(nat_ty, n_var);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let form = p.b.list(nat_ty, &[one, two]);
    let mut run = Run::of(p, &region);
    run.bind("n", nat_ty);
    let table = run.bind("table", array_ty);
    let written = run.at(table);
    let term = run
        .cx
        .store_mut()
        .add(Term::Const(written, form), Origin::CHECKER);
    assert_eq!(run.type_text(term), "Array(Natural, n)");
}

#[test]
fn a_variable_that_no_binder_holds_is_an_error() {
    let region = Region::new();
    let p = Prelude::new(true);
    let mut run = Run::of(p, &region);
    let term = run
        .cx
        .store_mut()
        .add(Term::Var(lus_term::ids::Ix(0)), Origin::CHECKER);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::BadId));
}

#[test]
fn a_type_former_is_a_function_of_its_parameters_and_its_indices() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat = p.b.type_con(p.nat);
    let term = p.b.type_con(vect.type_con);
    let mut run = Run::of(p, &region);
    // `Natural` takes neither, so it is a sort on its own.
    assert_eq!(run.type_text(nat), "Type");
    assert_eq!(
        run.type_text(term),
        "function (A: ghost Type, n: Natural) -> Type"
    );
}

#[test]
fn a_constructor_takes_the_parameters_of_its_type_and_then_its_fields() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let vnil = p.b.ctor(vect.vnil);
    let vcons = p.b.ctor(vect.vcons);
    let zero = p.b.ctor(p.zero);
    let mut run = Run::of(p, &region);
    // The parameters are erased and implicit, and the result is the type
    // applied to them and to the constructor's own indices.
    assert_eq!(
        run.type_text(vnil),
        "function (A: ghost Type) -> Vect(A, 0)"
    );
    assert_eq!(
        run.type_text(vcons),
        "function (A: ghost Type, k: Natural, head: A, tail: Vect(A, k)) -> Vect(A, successor(k))"
    );
    // A constructor with no parameter and no field is not a function at all.
    assert_eq!(run.type_text(zero), "Natural");
}

#[test]
fn the_indices_of_a_constructor_may_repeat_a_parameter() {
    let region = Region::new();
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
    let eq = p.b.declare_type("Equal", &[a_param, a_value], &[b_index]);
    let a_in_result = p.b.var(0);
    let refl = p.b.declare_ctor(eq, "refl", &[], &[a_in_result]);
    let term = p.b.ctor(refl);
    let mut run = Run::of(p, &region);
    assert_eq!(
        run.type_text(term),
        "function (A: ghost Type, a: ghost A) -> Equal(A, a, a)"
    );
}

#[test]
fn a_constructor_the_signature_does_not_hold_is_an_error() {
    let region = Region::new();
    let p = Prelude::new(true);
    let mut run = Run::of(p, &region);
    let term = run
        .cx
        .store_mut()
        .add(Term::own_ctor(CtorId::new(99)), Origin::CHECKER);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::BadId));
}

#[test]
fn a_call_gives_the_result_under_the_arguments_it_was_given() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    // replicate: function (A: Type, * n: Natural, * value: A) -> Vect(A, n)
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
    let mut run = Run::of(p, &region);
    // The result mentions `n`, so it is the argument that was passed.
    assert_eq!(run.type_text(call), "Vect(Natural, 3)");
}

#[test]
fn a_call_of_something_that_is_no_function_is_malformed() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let zero = p.b.ctor(p.zero);
    let one = p.b.nat_lit(1);
    let call = p.b.app(zero, &[one]);
    let mut run = Run::of(p, &region);
    assert_eq!(run.try_ty(call).err(), Some(CoreError::Malformed));
}

#[test]
fn a_call_with_the_wrong_number_of_arguments_is_an_arity_error() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let one = p.b.nat_lit(1);
    let call = p.call(p.add, &[one]);
    let mut run = Run::of(p, &region);
    assert_eq!(run.try_ty(call).err(), Some(CoreError::Arity));
}

#[test]
fn a_lambda_is_the_function_type_of_its_telescope() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let a = p.b.written(Written::None, "a", nat_ty);
    let b = p.b.written(Written::Once, "b", nat_ty);
    // The body is the second parameter, so the result type is `Natural`.
    let body = p.b.var(0);
    let lam = p.b.lam(&[a, b], body);
    let mut run = Run::of(p, &region);
    assert_eq!(
        run.type_text(lam),
        "function (a: Natural, b: linear Natural) -> Natural"
    );
}

#[test]
fn the_result_of_a_lambda_may_mention_its_own_parameters() {
    let region = Region::new();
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
    let mut run = Run::of(p, &region);
    assert_eq!(
        run.type_text(lam),
        "function (A: ghost Type, n: Natural, items: Vect(A, n)) -> Vect(A, n)"
    );
}

#[test]
fn a_let_is_transparent_in_its_body() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let three = p.b.nat_lit(3);
    // let n: Natural = 3; let items: Vect(Natural, n) = vnil(Natural); items;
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
    let mut run = Run::of(p, &region);
    // The type of the body is the declared type of `items`, with `n` in force.
    assert_eq!(run.type_text(term), "Vect(Natural, 3)");
}

#[test]
fn a_tuple_carries_the_type_it_was_written_with() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let zero = p.b.ctor(p.zero);
    let vnil = p.b.ctor(vect.vnil);
    let nat = p.b.type_con(p.nat);
    let empty = p.b.app(vnil, &[nat]);
    let tuple = p.b.tuple(tuple_ty, &[zero, empty]);
    let mut run = Run::of(p, &region);
    // The printer names the tuple so that the type it writes is valid
    // Luminus: the second field is read through that name.
    assert_eq!(
        run.type_text(tuple),
        "(count: Natural, data: linear Vect(Natural, count))"
    );
    // A tuple type is a type.
    assert_eq!(run.type_text(tuple_ty), "Type");
}

#[test]
fn a_projection_reads_a_field_under_the_fields_before_it() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let mut run = Run::of(p, &region);
    let level = run.bind("v", tuple_ty);
    let base = run.at(level);
    let len = run.p.b.name("count");
    let first = run
        .cx
        .store_mut()
        .add(Term::Proj(base, 0, len), Origin::CHECKER);
    let data = run.p.b.name("data");
    let second = run
        .cx
        .store_mut()
        .add(Term::Proj(base, 1, data), Origin::CHECKER);
    assert_eq!(run.type_text(first), "Natural");
    // The type of the second field mentions the first, as a projection.
    assert_eq!(run.type_text(second), "Vect(Natural, v.count)");

    // A field past the last one is a term that cannot be.
    let past = run
        .cx
        .store_mut()
        .add(Term::Proj(base, 7, data), Origin::CHECKER);
    assert_eq!(run.try_ty(past).err(), Some(CoreError::Malformed));
}

#[test]
fn a_projection_of_a_type_with_one_constructor_stands_under_its_parameters() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let pair = p.b.type_con(p.pair);
    let nat = p.b.type_con(p.nat);
    let sort = p.b.sort();
    let pair_ty = p.b.app(pair, &[nat, sort]);
    let mut run = Run::of(p, &region);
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
    assert_eq!(run.type_text(first), "Natural");
    assert_eq!(run.type_text(second), "Type");
}

#[test]
fn a_projection_of_a_type_with_more_than_one_constructor_is_malformed() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let name = p.b.name("first");
    let term = p.b.add(Term::Proj(three, 0, name));
    let mut run = Run::of(p, &region);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::Malformed));
}

#[test]
fn a_local_function_is_the_function_type_of_its_telescope() {
    let region = Region::new();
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
    let mut run = Run::of(p, &region);
    assert_eq!(
        run.type_text(fix),
        "function (a: Natural, b: Natural) -> Natural"
    );
    assert_eq!(run.type_text(call), "Natural");

    // The self name inside the body has the type of the function itself: the
    // body stands under the binders and then under the function.
    let pi = run.ty(fix);
    run.bind("x", nat_ty);
    run.bind("y", nat_ty);
    let itself = run.bind_value("again", pi);
    let term = run.at(itself);
    assert_eq!(
        run.type_text(term),
        "function (a: Natural, b: Natural) -> Natural"
    );
}

#[test]
fn a_function_of_no_parameter_has_a_function_type_and_its_call_the_result() {
    let region = Region::new();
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
    let mut run = Run::of(p, &region);
    assert_eq!(run.type_text(lam), "function () -> Natural");
    assert_eq!(run.type_text(call), "Natural");
    assert_eq!(run.type_text(fix), "function () -> Natural");
    assert_eq!(run.type_text(fix_call), "Natural");
    assert_eq!(run.type_text(looped), "Natural");
}

#[test]
fn a_literal_has_the_type_it_carries_or_the_checker_knows() {
    let region = Region::new();
    // `FixedInteger` of `fixed_integers.lus` and `external Text: Type;` of `effects.lus`:
    // a literal of an integer type is of `FixedInteger` at its keys, and a string
    // is of `Text` behind `Pointer` of `memory.lus`.
    let mut p = Prelude::new(true);
    p.b.integers();
    let sort = p.b.sort();
    let str_type = p.b.declare("Text", sort);
    let sort = p.b.sort();
    let pointee = p.b.erased("T", sort);
    let sort = p.b.sort();
    let ref_ty = p.b.pi(&[pointee], sort);
    let ref_type = p.b.declare_global(
        "Pointer",
        ref_ty,
        None,
        Unfold::Transparent,
        GlobalKind::Extern,
    );
    p.b.signature
        .builtins_mut()
        .set(Known::EffectsText, Found::Global(str_type));
    p.b.signature
        .builtins_mut()
        .set(Known::MemoryPointer, Found::Global(ref_type));
    let three = p.b.nat_lit(3);
    let word = p.b.u64_lit(7);
    let text = p.b.str_lit("hello");
    let mut run = Run::of(p, &region);
    assert_eq!(run.type_text(three), "Natural");
    assert_eq!(run.type_text(word), "FixedInteger(Unsigned, Bits64)");
    // A string literal is the address of its bytes (`lang.md` 2.11).
    assert_eq!(run.type_text(text), "Pointer(Text)");
}

#[test]
fn a_literal_whose_type_the_checker_does_not_know_is_an_error() {
    let region = Region::new();
    let mut p = Prelude::new(false);
    let three = p.b.nat_lit(3);
    let word = p.b.u64_lit(7);
    let text = p.b.str_lit("hello");
    let mut run = Run::of(p, &region);
    assert_eq!(run.try_ty(three).err(), Some(CoreError::BadId));
    assert_eq!(run.try_ty(word).err(), Some(CoreError::BadId));
    assert_eq!(run.try_ty(text).err(), Some(CoreError::BadId));
}

#[test]
fn a_metavariable_has_no_type_in_core() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let meta = p.b.meta(0);
    let mut run = Run::of(p, &region);
    assert_eq!(run.try_ty(meta).err(), Some(CoreError::BadId));
}

// ---- `match` ----------------------------------------------------------------

/// `match n { zero => 0; successor(k) => k; }` on a variable `n: Natural`, with
/// `T: Type` and `v: Vect(T, n)` in scope around it. The scope is [T, n, v].
struct OnNat<'r> {
    run: Run<'r>,
    /// The `match`, whose motive is `Natural`.
    term: TermId,
    /// The level of `v`.
    v: Lvl,
    /// The level of `n`.
    n: Lvl,
}

fn on_nat(region: &Region) -> OnNat<'_> {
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

    let mut run = Run::of(p, region);
    run.bind("T", sort);
    let n = run.bind("n", nat_ty);
    let v = run.bind("v", v_ty);
    OnNat { run, term, v, n }
}

#[test]
fn a_match_has_the_type_of_its_motive_at_the_scrutinee() {
    let region = Region::new();
    let mut on = on_nat(&region);
    assert_eq!(on.run.type_text(on.term), "Natural");
}

#[test]
fn a_branch_reads_a_variable_at_the_type_the_refinement_gives_it() {
    let region = Region::new();
    let mut on = on_nat(&region);
    // Outside the branch the type of `v` mentions `n`.
    let outside = on.run.at(on.v);
    assert_eq!(on.run.type_text(outside), "Vect(T, n)");

    let entered = on.run.enter(on.term, 1, &["k"]);
    assert_eq!(entered.fields.len(), 1);
    // `k` is a `Natural`, which is of class `ghost` (`lang.md` 1.3, rule 2).
    assert_eq!(
        entered.fields.first().map(|field| field.1),
        Some(Class::Zero)
    );
    assert_eq!(entered.scrutinee, Some(on.n));
    // The scrutinee is `successor(k)` in this branch, so `v` is read at that type.
    let inside = on.run.at(on.v);
    assert_eq!(on.run.type_text_under_defs(inside), "Vect(T, successor(k))");
    // Folded, the type is still written with the name the context gave it.
    assert_eq!(on.run.type_text(inside), "Vect(T, n)");

    on.run.leave(entered);
    let outside = on.run.at(on.v);
    assert_eq!(on.run.type_text_under_defs(outside), "Vect(T, n)");
}

#[test]
fn the_branch_of_a_constructor_with_no_field_still_tells_the_scrutinee() {
    let region = Region::new();
    let mut on = on_nat(&region);
    let entered = on.run.enter(on.term, 0, &[]);
    assert!(entered.fields.is_empty());
    let inside = on.run.at(on.v);
    // The branch says the scrutinee is its constructor applied to its fields,
    // as the elaborator did, so it is `zero` and not the number
    // `ghost` that evaluation would have made of it.
    assert_eq!(on.run.type_text_under_defs(inside), "Vect(T, zero)");
    on.run.leave(entered);
}

#[test]
fn entering_and_leaving_a_branch_leaves_everything_as_it_was() {
    let region = Region::new();
    let mut on = on_nat(&region);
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
    // `n` is `successor(k)` and `k` is `successor(j)`, so `v` is read at both.
    let inside = on.run.at(on.v);
    assert_eq!(
        on.run.type_text_under_defs(inside),
        "Vect(T, successor(successor(j)))"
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

/// `match x { zero => x; successor(_) => x; }` on the variable at a level, with the
/// motive `Natural`. It is built where the scope now stands.
fn match_on_nat(run: &mut Run, level: Lvl) -> TermId {
    let scrutinee = run.at(level);
    let (nat, zero, succ, nat_ty) = (run.p.nat, run.p.zero, run.p.succ, run.p.nat_ty);
    let body = run
        .cx
        .store_mut()
        .add(Term::Var(lus_term::ids::Ix(0)), Origin::CHECKER);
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
        on_a_binding: false,
        place: None,
        of: None,
        respects: None,
        invert: None,
    });
    run.cx.store_mut().add(Term::Match(id), Origin::CHECKER)
}

/// `match v { vnil => 0; vcons(k, head, tail) => 0; }` on `v: Vect(T, n)`,
/// with `T: Type` and `n: Natural` in scope around it. The scope is [T, n, v].
struct OnVect<'r> {
    run: Run<'r>,
    /// The `match`, whose motive is `Natural`.
    term: TermId,
    /// The level of `n`, which the branch of `vcons` refines.
    n: Lvl,
}

fn on_vect(region: &Region) -> OnVect<'_> {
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

    let mut run = Run::of(p, region);
    run.bind("T", sort);
    let n = run.bind("n", nat_ty);
    run.bind("v", v_ty);
    OnVect { run, term, n }
}

#[test]
fn a_branch_learns_what_index_unification_says() {
    let region = Region::new();
    // The equation between the result index and `n` is what gives `n` a value.
    let OnVect { mut run, term, n } = on_vect(&region);

    let entered = run.enter(term, 1, &["k", "head", "tail"]);
    assert_eq!(entered.fields.len(), 3);
    let Some(&(tail, _)) = entered.fields.get(2) else {
        panic!("the branch bound no third field");
    };
    // `n` is still a `Natural`, and it now stands for `successor(k)`.
    let use_n = run.at(n);
    assert_eq!(run.type_text(use_n), "Natural");
    let value = run.value(use_n);
    assert_eq!(run.show_with(&value, QuoteMode::Unfolded), "successor(k)");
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
fn a_branch_that_index_unification_rules_out_cannot_be_reached() {
    let region = Region::new();
    // match v { vnil => 0; } on v: Vect(T, succ(m)): `zero = successor(m)` is `No`.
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

    let mut run = Run::of(p, &region);
    run.bind("T", sort);
    run.bind("m", nat_ty);
    run.bind("v", v_ty);
    let locals = run.locals.len();
    let defs = run.cx.def_count();
    assert_eq!(run.try_enter(term, 0).err(), Some(CoreError::Unreachable));
    // Nothing is left pushed on the error path.
    assert_eq!(run.locals.len(), locals);
    assert_eq!(run.cx.def_count(), defs);
}

/// `match v { vnil => 0; vcons(k, head, tail) with hypotheses => 0 }` on
/// `v: Vect(T, natural_sum(1, 2))` under `[T, v]`: the copy, for `a = 1` and
/// `b = 2`, of a body checked on `Vect(T, natural_sum(a, b))`, where `natural_sum(a, b) =
/// succ(k)` stayed open. Each hypothesis is made under `[T, v, k, head,
/// tail]` and the ones before it. What entering the branch at `at` gives:
/// the scrutinee it refines.
fn copy_of_vect(
    at: usize,
    make: impl FnOnce(&mut WithEq, &Vect) -> Vec<Binder>,
) -> Result<Option<Lvl>, CoreError> {
    let region = Region::new();
    let mut w = with_eq();
    let vect = declare_vect(&mut w.p);
    let nat_ty = w.p.nat_ty;
    let sort = w.p.b.sort();
    // Under [T]: `T` is index 0.
    let t_in_ty = w.p.b.var(0);
    let v_ty = vect_of_sum(&mut w, &vect, t_in_ty);
    let hypotheses = make(&mut w, &vect);
    let scrutinee = w.p.b.var(0);
    let nil_body = w.p.b.nat_lit(0);
    let cons_body = w.p.b.nat_lit(0);
    let term = w.p.b.match_on(
        scrutinee,
        vect.type_con,
        nat_ty,
        &[(vect.vnil, nil_body), (vect.vcons, cons_body)],
    );
    let term = w.p.b.with_hypotheses(term, 1, &hypotheses);
    let mut run = Run::of(w.p, &region);
    run.bind("T", sort);
    run.bind("v", v_ty);
    let (locals, defs) = (run.locals.len(), run.cx.def_count());
    match run.try_enter(term, at) {
        Ok(entered) => {
            let refined = entered.scrutinee;
            run.leave(entered);
            Ok(refined)
        }
        Err(error) => {
            // Nothing is left pushed on the error path.
            assert_eq!(run.locals.len(), locals);
            assert_eq!(run.cx.def_count(), defs);
            Err(error)
        }
    }
}

/// `natural_sum(1, 2)`.
fn one_and_two(w: &mut WithEq) -> TermId {
    let one = w.p.b.nat_lit(1);
    let two = w.p.b.nat_lit(2);
    w.p.call(w.p.add, &[one, two])
}

/// `Vect(t, natural_sum(1, 2))`.
fn vect_of_sum(w: &mut WithEq, vect: &Vect, t: TermId) -> TermId {
    let sum = one_and_two(w);
    let head = w.p.b.type_con(vect.type_con);
    w.p.b.app(head, &[t, sum])
}

/// `Equal(Natural, natural_sum(1, 2), right)`, `right` made where the equation stands.
fn sum_is(w: &mut WithEq, right: impl FnOnce(&mut WithEq) -> TermId) -> TermId {
    let nat_ty = w.p.nat_ty;
    let sum = one_and_two(w);
    let right = right(w);
    w.eq_of(nat_ty, sum, right)
}

/// `successor(k)` under `[T, v, k, head, tail]`.
fn succ_k(w: &mut WithEq) -> TermId {
    let k = w.p.b.var(2);
    w.p.successor(k)
}

#[test]
fn a_copy_where_an_open_equation_now_holds_keeps_its_written_hypothesis() {
    let v = Some(Lvl(1));
    // The body's hypothesis `Equal(Natural, natural_sum(1, 2), successor(k))`: under the values
    // the unification now solves it, `k` is `2`, and its two sides convert
    // (`lang.md` 2.6, 2.15). The scrutinee is the constructor in the branch.
    assert_eq!(
        copy_of_vect(1, |w, _| {
            let ty = sum_is(w, succ_k);
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(v)
    );
    // What a body checked with the values owes is taken as before:
    // `Equal(Vect(T, natural_sum(1, 2)), v, vcons(T, k, head, tail))`, under `above`
    // more binders.
    let owed = |w: &mut WithEq, vect: &Vect, above: u32| {
        let t = w.p.b.var(above + 4);
        let v_ty = vect_of_sum(w, vect, t);
        let v = w.p.b.var(above + 3);
        let ctor = w.p.b.ctor(vect.vcons);
        let t = w.p.b.var(above + 4);
        let k = w.p.b.var(above + 2);
        let head = w.p.b.var(above + 1);
        let tail = w.p.b.var(above);
        let applied = w.p.b.app(ctor, &[t, k, head, tail]);
        w.eq_of(v_ty, v, applied)
    };
    assert_eq!(
        copy_of_vect(1, |w, vect| {
            let ty = owed(w, vect, 0);
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(v)
    );
    // The equation that held, then what is owed.
    assert_eq!(
        copy_of_vect(1, |w, vect| {
            let held = sum_is(w, succ_k);
            let ty = owed(w, vect, 1);
            vec![w.p.b.erased("h", held), w.p.b.erased("g", ty)]
        }),
        Ok(v)
    );
    // An equation whose sides do not convert: `natural_sum(1, 2)` is `3`, not `k`,
    // which is `2`.
    assert_eq!(
        copy_of_vect(1, |w, _| {
            let ty = sum_is(w, |w| w.p.b.var(2));
            vec![w.p.b.erased("h", ty)]
        }),
        Err(CoreError::Malformed)
    );
    // Two sides that convert but are no values of the type the `Equal` names.
    assert_eq!(
        copy_of_vect(1, |w, _| {
            let word_ty = w.p.b.type_con(w.word);
            let three = w.p.b.nat_lit(3);
            let k = succ_k(w);
            let ty = w.eq_of(word_ty, three, k);
            vec![w.p.b.erased("h", ty)]
        }),
        Err(CoreError::Malformed)
    );
    // What is owed, then an equation that holds: one too many.
    assert_eq!(
        copy_of_vect(1, |w, vect| {
            let ty = owed(w, vect, 0);
            let nat_ty = w.p.nat_ty;
            let k = w.p.b.var(3);
            let k_again = w.p.b.var(3);
            let held = w.eq_of(nat_ty, k, k_again);
            vec![w.p.b.erased("h", ty), w.p.b.erased("g", held)]
        }),
        Err(CoreError::Malformed)
    );
    // None at all.
    assert_eq!(
        copy_of_vect(1, |_, _| Vec::new()),
        Err(CoreError::Malformed)
    );
}

#[test]
fn a_copy_where_the_indices_rule_a_branch_out_cannot_reach_it() {
    // `zero = natural_sum(1, 2)` is `No`: `vnil` is never what reaches the branch,
    // and the copy cannot reach it (`lang.md` 2.6, 2.15).
    assert_eq!(
        copy_of_vect(0, |_, _| Vec::new()),
        Err(CoreError::Unreachable)
    );
}

/// `Pair = type { pair(x: Natural, y: Natural) }`, `P = type (p: Pair) { mk(m: Natural,
/// k: Natural): P(pair(succ(m), succ(k))) }` and `match x { mk(m, k) with
/// hypotheses => 0 }` on `x: P(pair(first, add(c, d)))` under `[c, d, x]`:
/// the copy of a body checked on `x: P(f(c, d))`, for a key `f` whose value
/// gives that pair. The body kept `f(c, d) = pair(successor(m), successor(k))` open,
/// and the copy splits it. `first` is made under `[c, d]`, each hypothesis
/// under `[c, d, x, m, k]` and the ones before it. What entering the
/// branch gives: the scrutinee it refines.
fn copy_of_pair(
    first: impl FnOnce(&mut WithEq) -> TermId,
    make: impl FnOnce(&mut WithEq, &Paired) -> Vec<Binder>,
) -> Result<Option<Lvl>, CoreError> {
    let region = Region::new();
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let x_field = w.p.b.written(Written::None, "x", nat_ty);
    let y_field = w.p.b.written(Written::None, "y", nat_ty);
    let pair_type = w.p.b.declare_type("Pair", &[], &[]);
    let pair =
        w.p.b
            .declare_ctor(pair_type, "pair", &[x_field, y_field], &[]);
    let pair_ty = w.p.b.type_con(pair_type);
    let p_index = w.p.b.written(Written::None, "p", pair_ty);
    let p_type = w.p.b.declare_type("P", &[], &[p_index]);
    let m = w.p.b.written(Written::None, "m", nat_ty);
    let k = w.p.b.written(Written::None, "k", nat_ty);
    // Under [m, k]: `m` is index 1 and `k` index 0.
    let m_in_result = w.p.b.var(1);
    let succ_m = w.p.successor(m_in_result);
    let k_in_result = w.p.b.var(0);
    let succ_k = w.p.successor(k_in_result);
    let head = w.p.b.ctor(pair);
    let index = w.p.b.app(head, &[succ_m, succ_k]);
    let mk = w.p.b.declare_ctor(p_type, "mk", &[m, k], &[index]);
    let paired = Paired { pair, pair_ty };
    // Under [c, d]: `c` is index 1 and `d` index 0.
    let first = first(&mut w);
    let c = w.p.b.var(1);
    let d = w.p.b.var(0);
    let sum = w.p.call(w.p.add, &[c, d]);
    let head = w.p.b.ctor(pair);
    let given = w.p.b.app(head, &[first, sum]);
    let p_head = w.p.b.type_con(p_type);
    let x_ty = w.p.b.app(p_head, &[given]);
    let hypotheses = make(&mut w, &paired);
    let scrutinee = w.p.b.var(0);
    let body = w.p.b.nat_lit(0);
    let term = w.p.b.match_on(scrutinee, p_type, nat_ty, &[(mk, body)]);
    let term = w.p.b.with_hypotheses(term, 0, &hypotheses);
    let mut run = Run::of(w.p, &region);
    run.bind("c", nat_ty);
    run.bind("d", nat_ty);
    run.bind("x", x_ty);
    let (locals, defs) = (run.locals.len(), run.cx.def_count());
    match run.try_enter(term, 0) {
        Ok(entered) => {
            let refined = entered.scrutinee;
            run.leave(entered);
            Ok(refined)
        }
        Err(error) => {
            // Nothing is left pushed on the error path.
            assert_eq!(run.locals.len(), locals);
            assert_eq!(run.cx.def_count(), defs);
            Err(error)
        }
    }
}

/// What a hypothesis of [`copy_of_pair`] names.
struct Paired {
    pair: CtorId,
    pair_ty: TermId,
}

/// `Equal(Natural, natural_sum(c, d), right)` under `[c, d, x, m, k]` and `above` more
/// binders, `right` made there.
fn sum_of_c_and_d_is(
    w: &mut WithEq,
    above: u32,
    right: impl FnOnce(&mut WithEq) -> TermId,
) -> TermId {
    let nat_ty = w.p.nat_ty;
    let c = w.p.b.var(above + 4);
    let d = w.p.b.var(above + 3);
    let sum = w.p.call(w.p.add, &[c, d]);
    let right = right(w);
    w.eq_of(nat_ty, sum, right)
}

/// `Equal(Pair, pair(first, natural_sum(c, d)), pair(successor(m), right))` under
/// `[c, d, x, m, k]`, `first` and `right` made there.
fn pair_is(
    w: &mut WithEq,
    paired: &Paired,
    first: impl FnOnce(&mut WithEq) -> TermId,
    right: impl FnOnce(&mut WithEq) -> TermId,
) -> TermId {
    let first = first(w);
    let c = w.p.b.var(4);
    let d = w.p.b.var(3);
    let sum = w.p.call(w.p.add, &[c, d]);
    let head = w.p.b.ctor(paired.pair);
    let given = w.p.b.app(head, &[first, sum]);
    let m = w.p.b.var(1);
    let succ_m = w.p.successor(m);
    let right = right(w);
    let head = w.p.b.ctor(paired.pair);
    let taken = w.p.b.app(head, &[succ_m, right]);
    w.eq_of(paired.pair_ty, given, taken)
}

/// `successor(k)` under `[c, d, x, m, k]` and `above` more binders.
fn succ_of_k(w: &mut WithEq, above: u32) -> TermId {
    let k = w.p.b.var(above);
    w.p.successor(k)
}

#[test]
fn a_copy_that_fixes_one_part_of_an_index_owes_the_part_left_open() {
    // Under the value `pair(3, natural_sum(c, d))`, unification splits the index,
    // solves `m` as `2` and stops at `natural_sum(c, d) = successor(k)`, which the
    // branch now owes (`lang.md` 2.6, 2.15). The scrutinee is not refined.
    let three = |w: &mut WithEq| w.p.b.nat_lit(3);
    // The body's hypothesis, read as the unification reads it: the part
    // `3 = successor(m)` holds and the part left open is what is owed.
    assert_eq!(
        copy_of_pair(three, |w, paired| {
            let ty = pair_is(w, paired, |w| w.p.b.nat_lit(3), |w| succ_of_k(w, 0));
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(None)
    );
    // What a body checked with the value owes is taken as before.
    assert_eq!(
        copy_of_pair(three, |w, _| {
            let ty = sum_of_c_and_d_is(w, 0, |w| succ_of_k(w, 0));
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(None)
    );
    // The part left open has to be what is owed: `natural_sum(c, d) = k` is not.
    assert_eq!(
        copy_of_pair(three, |w, paired| {
            let ty = pair_is(w, paired, |w| w.p.b.nat_lit(3), |w| w.p.b.var(0));
            vec![w.p.b.erased("h", ty)]
        }),
        Err(CoreError::Malformed)
    );
    // A part that does not hold stops the reading there: `zero = successor(m)`
    // is kept, and is not what is owed.
    assert_eq!(
        copy_of_pair(three, |w, paired| {
            let ty = pair_is(w, paired, |w| w.p.b.ctor(w.p.zero), |w| succ_of_k(w, 0));
            vec![w.p.b.erased("h", ty)]
        }),
        Err(CoreError::Malformed)
    );
    // The body's hypothesis, then what is owed: the second is one too many.
    assert_eq!(
        copy_of_pair(three, |w, paired| {
            let ty = pair_is(w, paired, |w| w.p.b.nat_lit(3), |w| succ_of_k(w, 0));
            let owed = sum_of_c_and_d_is(w, 1, |w| succ_of_k(w, 1));
            vec![w.p.b.erased("h", ty), w.p.b.erased("g", owed)]
        }),
        Err(CoreError::Malformed)
    );
}

#[test]
fn a_copy_whose_index_rules_out_one_part_cannot_reach_the_branch() {
    // Under the value `pair(zero, natural_sum(c, d))`, the part `zero = successor(m)`
    // is `No`, whatever the other part is.
    assert_eq!(
        copy_of_pair(
            |w| w.p.b.ctor(w.p.zero),
            |w, paired| {
                let ty = pair_is(w, paired, |w| w.p.b.ctor(w.p.zero), |w| succ_of_k(w, 0));
                vec![w.p.b.erased("h", ty)]
            }
        ),
        Err(CoreError::Unreachable)
    );
}

#[test]
fn a_branch_that_index_unification_cannot_settle_is_malformed() {
    let region = Region::new();
    // match v { vnil => 0; } on v: Vect(T, add(a, b)): the equation is open,
    // and the branch owes it as a hypothesis, which it does not have.
    let (mut run, term) = stuck_on_vect(&region, true);
    assert_eq!(run.try_enter(term, 0).err(), Some(CoreError::Malformed));
}

#[test]
fn a_branch_of_a_program_with_no_eq_owes_no_hypothesis() {
    let region = Region::new();
    // The same `match` where the program has no `Equal`: no hypothesis can be
    // stated, so the branch owes none and opens with its equation left open.
    let (mut run, term) = stuck_on_vect(&region, false);
    let entered = run.enter(term, 0, &[]);
    assert!(entered.hypotheses.is_empty());
    assert_eq!(entered.scrutinee, None);
    run.leave(entered);
}

/// `match v { vnil => 0; }` with no hypothesis on the branch, under
/// `[T, a, b, v]` with `v: Vect(T, natural_sum(a, b))`, in a prelude with or without
/// `Equal`.
fn stuck_on_vect(region: &Region, eq: bool) -> (Run<'_>, TermId) {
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

    let mut run = Run::of(p, region);
    run.bind("T", sort);
    run.bind("a", nat_ty);
    run.bind("b", nat_ty);
    run.bind("v", v_ty);
    (run, term)
}

#[test]
fn a_branch_that_index_unification_cannot_settle_opens_with_its_hypothesis() {
    let region = Region::new();
    // match v { vnil with (h: Eq(Natural, add(a, b), zero)) => 0; } on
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

    let mut run = Run::of(w.p, &region);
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
    assert_eq!(run.type_text(h_use), "Equal(Natural, natural_sum(a, b), 0)");
    run.leave(entered);
}

/// `Two = type (i: Natural, j: Natural) { mk(k: Natural): Two(successor(k), zero) }` and
/// `match x { mk(k) with hypotheses => 0 }` on `x: Two(natural_sum(a, b), c)` under
/// `[a, b, c, x]`: the first equation is open and the second, `c = zero`,
/// has two sides of one type. Each hypothesis is made under
/// `[a, b, c, x, k]` and the ones before it. Whether the branch opens.
fn two_indices_open(make: impl FnOnce(&mut WithEq) -> Vec<Binder>) -> Result<(), CoreError> {
    let region = Region::new();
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
    let mut run = Run::of(w.p, &region);
    run.bind("a", nat_ty);
    run.bind("b", nat_ty);
    run.bind("c", nat_ty);
    run.bind("x", x_ty);
    let entered = run.try_enter(term, 0)?;
    assert_eq!(entered.scrutinee, None);
    run.leave(entered);
    Ok(())
}

/// `Equal(Natural, natural_sum(a, b), successor(k))` under `[a, b, c, x, k]` and `above` more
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

/// `Equal(Natural, c, zero)` under `[a, b, c, x, k]` and `above` more binders.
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

/// `Tag = type (n: Natural) { tag(k: Natural): Tag(successor(k)) }`, `Pair = type (n: Natural,
/// t: Tag(n)) { mk(m: Natural): Pair(succ(m), tag(m)) }` and `match x { mk(m)
/// with hypotheses => 0 }` on `x: Pair(add(a, b), t)` with
/// `t: Tag(natural_sum(a, b))`, under `[a, b, t, x]`. Each hypothesis is made under
/// `[a, b, t, x, m]` and the ones before it. Whether the branch opens.
fn dependent_indices_open(make: impl FnOnce(&mut WithEq) -> Vec<Binder>) -> Result<(), CoreError> {
    let region = Region::new();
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
    // Under [a, b]: `t: Tag(natural_sum(a, b))`.
    let a = w.p.b.var(1);
    let b = w.p.b.var(0);
    let sum = w.p.call(w.p.add, &[a, b]);
    let head = w.p.b.type_con(tag);
    let t_ty = w.p.b.app(head, &[sum]);
    // Under [a, b, t]: `x: Pair(natural_sum(a, b), t)`.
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
    let mut run = Run::of(w.p, &region);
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
    // `t = tag(m)` equates a `Tag(natural_sum(a, b))` with a `Tag(successor(m))`, so the
    // branch owes `Equal(Natural, natural_sum(a, b), successor(m))` alone (`lang.md` 2.6).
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

/// `match v { (count, data) with hypotheses => 0 }` on `v: (count: Natural, data:
/// Vect(Natural, len))`, each hypothesis made under `[v, len, data]` and the ones
/// before it, given the tuple type. Whether the branch opens.
fn tuple_opens(make: impl FnOnce(&mut WithEq, TermId) -> Vec<Binder>) -> Result<(), CoreError> {
    let region = Region::new();
    let mut w = with_eq();
    let vect = declare_vect(&mut w.p);
    let tuple_ty = vector_tuple(&mut w.p, &vect);
    let nat_ty = w.p.nat_ty;
    let hypotheses = make(&mut w, tuple_ty);
    let scrutinee = w.p.b.var(0);
    let body = w.p.b.nat_lit(0);
    let arms = [Arm {
        ctor: None,
        names: &["count", "data"],
        body,
    }];
    let term =
        w.p.b
            .match_full(scrutinee, None, "scrutinee", nat_ty, &arms, None);
    let term = w.p.b.with_hypotheses(term, 0, &hypotheses);
    let mut run = Run::of(w.p, &region);
    run.bind("v", tuple_ty);
    let entered = run.try_enter(term, 0)?;
    run.leave(entered);
    Ok(())
}

#[test]
fn a_tuple_branch_owes_the_eq_of_its_tuple() {
    // `Equal((count: Natural, data: Vect(Natural, count)), v, (count, data))`.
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
    // An `Equal` of one of its fields.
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    // Under [v]: `v` is index 0.
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let nat_ty = p.nat_ty;
    let arms = [Arm {
        ctor: None,
        names: &["count", "data"],
        body,
    }];
    let term =
        p.b.match_full(scrutinee, None, "scrutinee", nat_ty, &arms, None);

    let mut run = Run::of(p, &region);
    let v = run.bind("v", tuple_ty);
    assert_eq!(run.type_text(term), "Natural");

    let entered = run.enter(term, 0, &["count", "data"]);
    // `count` is a `Natural`, and `data` is written `linear`.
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
    assert_eq!(run.type_text(use_data), "Vect(Natural, count)");
    // The scrutinee is the tuple of its fields in this branch.
    let use_v = run.at(v);
    let value = run.value(use_v);
    assert_eq!(run.show_with(&value, QuoteMode::Unfolded), "(count, data)");
    run.leave(entered);
}

/// `b = f(x); y = b; match b { zero => 0; successor(k) with (h) => 0 }` under
/// `[f, x]`: the branch `successor(k)` with the hypothesis `h` that `left` makes,
/// under `[f, x, b, y, k]`. The run stands under `[f, x, b, y]`.
fn on_a_binding(
    region: &Region,
    left: impl FnOnce(&mut WithEq) -> TermId,
) -> (Run<'_>, TermId, Lvl, Lvl) {
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let a = w.p.b.written(Written::None, "a", nat_ty);
    let fun_ty = w.p.b.pi(&[a], nat_ty);
    // Under [f, x]: `f` is index 1 and `x` index 0.
    let f = w.p.b.var(1);
    let x = w.p.b.var(0);
    let call = w.p.b.app(f, &[x]);
    // Under [f, x, b]: `b` is index 0.
    let b_for_y = w.p.b.var(0);
    // Under [f, x, b, y]: `b` is index 1.
    let scrutinee = w.p.b.var(1);
    let body = w.p.b.ctor(w.p.zero);
    let term = w.p.b.match_on(
        scrutinee,
        w.p.nat,
        nat_ty,
        &[(w.p.zero, body), (w.p.succ, body)],
    );
    let left = left(&mut w);
    // Under [f, x, b, y, k]: `k` is index 0.
    let k = w.p.b.var(0);
    let succ = w.p.b.ctor(w.p.succ);
    let succ_k = w.p.b.app(succ, &[k]);
    let h_ty = w.eq_of(nat_ty, left, succ_k);
    let h = w.p.b.erased("h", h_ty);
    let term = w.p.b.with_hypotheses(term, 1, &[h]);
    let mut run = Run::of(w.p, region);
    run.bind("f", fun_ty);
    run.bind("x", nat_ty);
    let ty = run.value(nat_ty);
    let value = run.value(call);
    let name = run.p.b.name("b");
    run.scope.push(name);
    let b = run.locals.push_defined(ty, value);
    let value = run.value(b_for_y);
    let name = run.p.b.name("y");
    run.scope.push(name);
    let y = run.locals.push_defined(ty, value);
    (run, term, b, y)
}

/// Inside a branch the binding taken apart is not unfolded: it is the
/// constructor of the branch, and so is every binding that read it, `y`
/// here. Past the branch each is its value again (`lang.md` 2.6, 2.7). The
/// hypothesis speaks of the value `b` had.
#[test]
fn a_binding_taken_apart_is_its_constructor_in_the_whole_branch() {
    let region = Region::new();
    let (mut run, term, b, y) = on_a_binding(&region, |w| {
        // Under [f, x, b, y, k]: `f` is index 4 and `x` index 3.
        let f = w.p.b.var(4);
        let x = w.p.b.var(3);
        w.p.b.app(f, &[x])
    });
    let entered = run.enter(term, 1, &["k", "h"]);
    for level in [b, y] {
        let used = run.at(level);
        let inside = run.value(used);
        assert_eq!(run.show_with(&inside, QuoteMode::Unfolded), "successor(k)");
    }
    run.leave(entered);
    for level in [b, y] {
        let used = run.at(level);
        let after = run.value(used);
        assert_eq!(run.show_with(&after, QuoteMode::Unfolded), "f(x)");
    }
}

/// A hypothesis is checked before the branch refines the scrutinee, so one
/// that names a binding names the value it had: `Equal(b, successor(k))` and
/// `Equal(y, successor(k))`, with `y = b`, are both owed as `Equal(f(x), successor(k))`. In
/// the body each is read as every type there is: through the refinement,
/// `Equal(successor(k), successor(k))`, while one written on the value `f(x)` keeps it
/// (`lang.md` 2.6).
#[test]
fn a_hypothesis_is_checked_before_the_refinement_and_read_through_it() {
    let region = Region::new();
    // Under [f, x, b, y, k]: `f` is index 4, `x` index 3, `b` index 2 and
    // `y` index 1.
    for (index, read) in [
        (None, "Equal(Natural, f(x), successor(k))"),
        (Some(2), "Equal(Natural, successor(k), successor(k))"),
        (Some(1), "Equal(Natural, successor(k), successor(k))"),
    ] {
        let (mut run, term, b, y) = on_a_binding(&region, |w| match index {
            Some(index) => w.p.b.var(index),
            None => {
                let f = w.p.b.var(4);
                let x = w.p.b.var(3);
                w.p.b.app(f, &[x])
            }
        });
        let entered = run.enter(term, 1, &["k", "h"]);
        let Some(&h) = entered.hypotheses.first() else {
            panic!("the branch lost its hypothesis");
        };
        let h_use = run.at(h);
        assert_eq!(run.type_text_under_defs(h_use), read);
        for level in [b, y] {
            let used = run.at(level);
            let inside = run.value(used);
            assert_eq!(run.show_with(&inside, QuoteMode::Unfolded), "successor(k)");
        }
        run.leave(entered);
    }
}

#[test]
fn a_match_on_something_with_no_constructors_is_malformed() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let a = p.b.written(Written::None, "a", nat_ty);
    let fun_ty = p.b.pi(&[a], nat_ty);
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let term =
        p.b.match_on(scrutinee, p.nat, nat_ty, &[(p.zero, body), (p.succ, body)]);
    let mut run = Run::of(p, &region);
    run.bind("f", fun_ty);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::Malformed));
}

#[test]
fn a_match_that_names_another_type_than_the_scrutinee_is_malformed() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let nat_ty = p.nat_ty;
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    // The scrutinee is a `Natural` and the `match` says it is a `Vect`.
    let term =
        p.b.match_on(scrutinee, vect.type_con, nat_ty, &[(vect.vnil, body)]);
    let mut run = Run::of(p, &region);
    run.bind("n", nat_ty);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::Malformed));
}

#[test]
fn a_match_that_names_a_type_for_a_tuple_is_refused_by_both_entry_points() {
    let region = Region::new();
    // A tuple scrutinee, a tuple branch, and a `match` that says the scrutinee
    // belongs to `Natural`. Typing the `match` and going into its branch have to
    // agree, so both are `Malformed`.
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let nat_ty = p.nat_ty;
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let arms = [Arm {
        ctor: None,
        names: &["count", "data"],
        body,
    }];
    let term =
        p.b.match_full(scrutinee, Some(p.nat), "scrutinee", nat_ty, &arms, None);
    let mut run = Run::of(p, &region);
    run.bind("v", tuple_ty);
    assert_eq!(run.try_ty(term).err(), Some(CoreError::Malformed));
    assert_eq!(run.try_enter(term, 0).err(), Some(CoreError::Malformed));
}

#[test]
fn the_names_of_a_tuple_branch_have_to_agree_with_the_telescope() {
    let region = Region::new();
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
        names: &["count"],
        body,
    }];
    let too_few =
        p.b.match_full(scrutinee, None, "scrutinee", nat_ty, &short, None);
    let long = [Arm {
        ctor: None,
        names: &["count", "data", "extra"],
        body,
    }];
    let too_many =
        p.b.match_full(scrutinee, None, "scrutinee", nat_ty, &long, None);
    let mut run = Run::of(p, &region);
    run.bind("v", tuple_ty);
    assert_eq!(run.try_enter(too_few, 0).err(), Some(CoreError::Malformed));
    assert_eq!(run.try_enter(too_many, 0).err(), Some(CoreError::Malformed));
}

#[test]
fn a_constructor_branch_may_name_fewer_fields_but_never_more() {
    let region = Region::new();
    // The body of a constructor's branch stands under the fields the
    // constructor declares, whatever the names say, so a term the checker made
    // may name fewer and the declared name stands in.
    let mut on = on_nat(&region);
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
    let mut run = Run::of(p, &region);
    run.bind("T", sort);
    run.bind("n", nat_ty);
    run.bind("v", v_ty);
    assert_eq!(run.try_enter(term, 0).err(), Some(CoreError::Malformed));
}

#[test]
fn going_into_a_branch_stops_at_the_depth_limit() {
    let region = Region::new();
    let OnVect { mut run, term, .. } = on_vect(&region);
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

/// The prelude with `Equal` as the builtin, and a `free type Word` with one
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
    let eq = p.b.declare_type("Equal", &[t_param, left], &[right]);
    let left_in_result = p.b.var(0);
    let refl = p.b.declare_ctor(eq, "refl", &[], &[left_in_result]);
    p.b.signature
        .builtins_mut()
        .set(Known::PreludeEqual, Found::Type(eq));
    let word = p.b.declare_type_of("Word", &[], &[], Some(Class::Many));
    p.b.declare_ctor(word, "word", &[], &[]);
    WithEq { p, eq, refl, word }
}

impl WithEq {
    /// `Equal(T, left, right)`.
    fn eq_of(&mut self, of: TermId, left: TermId, right: TermId) -> TermId {
        let head = self.p.b.type_con(self.eq);
        self.p.b.app(head, &[of, left, right])
    }

    /// `Equal(Natural, n, successor(m))` under `[n, m]` and `depth` more binders.
    fn n_is_succ_m(&mut self, depth: u32) -> TermId {
        let nat_ty = self.p.nat_ty;
        let n = self.p.b.var(depth.saturating_add(1));
        let m = self.p.b.var(depth);
        let succ_m = self.p.successor(m);
        self.eq_of(nat_ty, n, succ_m)
    }

    /// `match n { zero => zero_body, successor(m) with hypotheses => body }` with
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
    let region = Region::new();
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    // `h: Equal(Natural, n, successor(m))` under [n, m]: the one hypothesis the branch
    // of `successor` owes (`lang.md` 2.6).
    let h_ty = w.n_is_succ_m(0);
    let h = w.p.b.erased("h", h_ty);
    // The body is `h` itself, where the motive asks for its `Equal`.
    let body = w.p.b.var(0);
    let zero_body = w.p.b.nat_lit(0);
    let motive = w.n_is_succ_m(0);
    let term = w.on_n(motive, Some(zero_body), body, &[h]);

    let mut run = Run::of(w.p, &region);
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
    assert_eq!(run.type_text(h_use), "Equal(Natural, n, successor(m))");
    // The body is typed under it.
    assert_eq!(
        run.type_text_under_defs(body_of(&run, term, 1)),
        "Equal(Natural, successor(m), successor(m))"
    );
    run.leave(entered);
    assert_eq!(run.locals.len(), 1);
}

/// Whether the branch of `successor` in `match n { zero => 0, successor(m) => m }`
/// under `[n]` opens with these hypotheses, each made under `[n, m]` and the
/// ones before it.
fn succ_branch_opens(make: impl FnOnce(&mut WithEq) -> Vec<Binder>) -> Result<(), CoreError> {
    let region = Region::new();
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let hypotheses = make(&mut w);
    let body = w.p.b.var(u32::try_from(hypotheses.len()).unwrap_or(0));
    let zero_body = w.p.b.nat_lit(0);
    let term = w.on_n(nat_ty, Some(zero_body), body, &hypotheses);
    let mut run = Run::of(w.p, &region);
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
    // `Equal(Natural, n, successor(m))` is what the branch owes.
    assert_eq!(
        succ_branch_opens(|w| {
            let ty = w.n_is_succ_m(0);
            vec![w.p.b.erased("h", ty)]
        }),
        Ok(())
    );
    // None at all, when the program has an `Equal`.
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
    // The constructor on its left side: the hypothesis is read before the
    // branch refines `n`, so it owes `Equal(n, successor(m))`, and
    // `Equal(successor(m), successor(m))` says nothing of `n` (`lang.md` 2.6).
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
        Err(CoreError::Malformed)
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
    let region = Region::new();
    for which in 0..2 {
        let mut w = with_eq();
        let nat_ty = w.p.nat_ty;
        // `h: m`, a number, or `h: Natural`, a type that is no `Equal`.
        let ty = match which {
            0 => w.p.b.var(0),
            _ => w.p.b.type_con(w.p.nat),
        };
        let h = w.p.b.erased("h", ty);
        let body = w.p.b.var(1);
        let zero_body = w.p.b.nat_lit(0);
        let term = w.on_n(nat_ty, Some(zero_body), body, &[h]);
        let mut run = Run::of(w.p, &region);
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
    let region = Region::new();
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
    let cx = w.p.b.take_cx(&region);
    let n = ok(eval(&cx, &lus_core::value::Env::empty(), three));
    let taken = ok(eval(
        &cx,
        &lus_core::value::Env::empty().push(&region, n),
        term,
    ));
    // `refl(Natural, 3)`: the constructor applied to the two parameters of the
    // `Equal`, its type and its left side.
    let Value::Ctor(ctor, args, ..) = taken else {
        panic!("the branch did not give its proof");
    };
    assert_eq!(ctor, refl);
    assert_eq!(args.len(), 2);
    assert!(matches!(args.first(), Some(Value::TypeCon(id, _, ..)) if *id == nat));
    assert!(matches!(args.get(1), Some(Value::Nat(value)) if **value == BigUint::from(3u32)));
}

#[test]
fn a_branch_whose_hypothesis_is_no_eq_is_not_taken_by_evaluation() {
    let region = Region::new();
    let mut w = with_eq();
    let nat_ty = w.p.nat_ty;
    let h = w.p.b.erased("h", nat_ty);
    let body = w.p.b.var(1);
    let zero_body = w.p.b.nat_lit(0);
    let term = w.on_n(nat_ty, Some(zero_body), body, &[h]);
    let three = w.p.b.nat_lit(3);
    let cx = w.p.b.take_cx(&region);
    let n = ok(eval(&cx, &lus_core::value::Env::empty(), three));
    let taken = eval(&cx, &lus_core::value::Env::empty().push(&region, n), term);
    assert_eq!(taken.err(), Some(CoreError::Malformed));
}

/// `function (w: Word, 0 n: Natural) -> Word { match n { successor(m) with (h:
/// Eq(Natural, n, succ(m))) => body } }`, counted by the usage pass. The one
/// branch takes the erased `n` apart where one constructor is written, which
/// reads nothing (`lang.md` 1.3, rule 5).
fn usage_of(make_body: impl FnOnce(&mut WithEq) -> TermId) -> Vec<CheckCode> {
    let region = Region::new();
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
    let mut run = Run::of(w.p, &region);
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
    // `pick(h, w)` with `pick: function (ghost e: Equal(Natural, zero, zero), w: Word)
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
    /// `u64 : free Type`, an extern.
    num: TermId,
    /// `Heap : linear Type`, an axiom.
    heap: TermId,
    /// `pick : function (T: Type, x: T, y: ghost T, z: linear u64) -> T`.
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

/// The classes of the binders of a callee of type `ty`, called with `first`
/// and then `any` for each argument after it.
fn callee_classes<'r>(
    run: &Run<'r>,
    ty: &Value<'r>,
    first: Value<'r>,
    any: Value<'r>,
) -> Vec<Class> {
    let args = [first, any, any, any];
    ok(callee_binders(&run.cx, &run.locals, ty, &args))
}

#[test]
fn the_binders_of_a_callee_have_the_class_of_their_instance() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let m = machine(&mut p);
    let vect = declare_vect(&mut p);
    let pick = p.b.global(m.pick);
    let add = p.b.global(p.add);
    let vcons = p.b.ctor(vect.vcons);
    let zero = p.b.ctor(p.zero);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let mut run = Run::of(p, &region);
    let num = run.value(m.num);
    let heap = run.value(m.heap);
    let nat = run.value(nat_ty);
    let any = Value::integer(IntegerType::U64, 0);

    // `x: T` is the class of what `T` is at the call; `y` is written `ghost` and
    // `z` is written `linear`, whatever the call gives.
    let ty = run.ty(pick);
    assert_eq!(
        callee_classes(&run, &ty, num, any),
        vec![Class::Zero, Class::Many, Class::Zero, Class::One]
    );
    assert_eq!(
        callee_classes(&run, &ty, heap, any),
        vec![Class::Zero, Class::One, Class::Zero, Class::One]
    );
    assert_eq!(
        callee_classes(&run, &ty, nat, any),
        vec![Class::Zero, Class::Zero, Class::Zero, Class::One]
    );
    // A type variable of bare `Type` is not known, and counts as `linear`.
    let s = run.bind("S", sort);
    let s_value = Value::var(s);
    assert_eq!(
        callee_classes(&run, &ty, s_value, any),
        vec![Class::Zero, Class::One, Class::Zero, Class::One]
    );

    // `natural_sum` takes two `Natural`, which are of class `ghost`.
    let ty = run.ty(add);
    assert_eq!(
        ok(callee_binders(&run.cx, &run.locals, &ty, &[any, any])),
        vec![Class::Zero, Class::Zero]
    );

    // The parameters of a constructor's type come first, and they are erased.
    // `head: A` is the class of `A` at the call, and so is `tail`, whose
    // type holds `A`.
    let ty = run.ty(vcons);
    let args = [num, any, any, any];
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    let any = p.b.sort();
    let many = p.b.sort_of(SortClass::Many);
    let one = p.b.sort_of(SortClass::One);
    let zero = p.b.sort_of(SortClass::Zero);
    let mut run = Run::of(p, &region);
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    let m = machine(&mut p);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let mut run = Run::of(p, &region);
    assert_eq!(run.class(Written::None, m.num), Class::Many);
    assert_eq!(run.class(Written::Ghost, m.num), Class::Zero);
    assert_eq!(run.class(Written::Once, m.num), Class::One);
    assert_eq!(run.class(Written::None, m.heap), Class::One);
    assert_eq!(run.class(Written::Ghost, m.heap), Class::Zero);
    assert_eq!(run.class(Written::None, nat_ty), Class::Zero);
    // A type is of class `ghost`: it never exists at runtime.
    assert_eq!(run.class(Written::None, sort), Class::Zero);
}

#[test]
fn a_variable_above_the_scope_is_read_with_the_type_given_for_it() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let many = p.b.sort_of(SortClass::Many);
    let mut run = Run::of(p, &region);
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
    // With no type for it, the class is not known, and counts as `linear`.
    assert_eq!(
        ok(class_at(&run.cx, &run.locals, Written::None, &above)),
        Class::One
    );
}

#[test]
fn the_type_of_a_field_comes_with_what_is_written_on_it() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let vect = declare_vect(&mut p);
    let tuple_ty = vector_tuple(&mut p, &vect);
    let mut run = Run::of(p, &region);
    let level = run.bind("v", tuple_ty);
    let base = Value::var(level);
    let Some(ty) = run.locals.ty(level).copied() else {
        panic!("the binder lost its type");
    };

    let (written, first) = ok(field_type(&run.cx, &base, &ty, 0));
    assert_eq!(written, Written::None);
    assert_eq!(run.show(&first), "Natural");
    assert_eq!(
        ok(class_at(&run.cx, &run.locals, written, &first)),
        Class::Zero
    );
    let (written, second) = ok(field_type(&run.cx, &base, &ty, 1));
    assert_eq!(written, Written::Once);
    assert_eq!(run.show(&second), "Vect(Natural, v.count)");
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
        field_type(&run.cx, &base, &Value::integer(IntegerType::U64, 1), 0).err(),
        Some(CoreError::Malformed)
    );
}

/// `match q { pair(first, second) => zero; }` on `q: Pair(A, B)` for the two
/// types a test gives, and the classes of the fields the branch binds.
fn pair_fields(pick: fn(&Machine, &Prelude) -> (TermId, TermId)) -> Vec<Class> {
    let region = Region::new();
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
    let mut run = Run::of(p, &region);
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

/// The classes of the fields of a branch on `h: Holds`, where `Holds` is a
/// `type` of the class `class` written in front, with a field `token` of a
/// declared `tracked Type` and a field `n: u64`.
fn holds_fields(class: Class) -> Vec<Class> {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let m = machine(&mut p);
    let tracked = p.b.sort_of(SortClass::Tracked);
    let token_id = p.b.declare_global(
        "Token",
        tracked,
        None,
        Unfold::Transparent,
        GlobalKind::Extern,
    );
    let token = p.b.global(token_id);
    let holds = p.b.declare_type_of("Holds", &[], &[], Some(class));
    let token_field = p.b.written(Written::None, "token", token);
    let n_field = p.b.written(Written::None, "n", m.num);
    let make =
        p.b.declare_ctor(holds, "make", &[token_field, n_field], &[]);
    let h_ty = p.b.type_con(holds);
    let scrutinee = p.b.var(0);
    let body = p.b.ctor(p.zero);
    let nat_ty = p.nat_ty;
    let term = p.b.match_on(scrutinee, holds, nat_ty, &[(make, body)]);
    let mut run = Run::of(p, &region);
    run.bind("h", h_ty);
    let entered = run.enter(term, 0, &["token", "n"]);
    let classes = entered.fields.iter().map(|field| field.1).collect();
    run.leave(entered);
    classes
}

/// A value out of the program holds its fields lower, by the table of
/// `lang.md` 2.4: in a `tracked type` a field of class `free` is held at `ghost`
/// and a token `tracked`; in a `ghost type` every field is held at `ghost`.
#[test]
fn the_fields_of_a_branch_on_a_value_out_of_the_program_are_held_lower() {
    assert_eq!(
        holds_fields(Class::Tracked),
        vec![Class::Tracked, Class::Zero]
    );
    assert_eq!(holds_fields(Class::Zero), vec![Class::Zero, Class::Zero]);
}

#[test]
fn a_field_whose_type_holds_an_unknown_parameter_counts_as_owned() {
    let region = Region::new();
    // `vcons(k: Natural, head: A, tail: Vect(A, k))` at `Vect(T, n)` with
    // `T: Type`: `k` is `ghost`, and `head` and `tail` are what `T` is, which is
    // not known.
    let OnVect { mut run, term, .. } = on_vect(&region);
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
        let env = *run.locals.env();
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
    let region = Region::new();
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
    let mut run = Run::of(p, &region);
    let (levels, classes) = open_function(&mut run, lam);
    assert_eq!(levels.len(), 4);
    assert_eq!(
        classes,
        vec![Class::Zero, Class::One, Class::Many, Class::Zero]
    );
}

#[test]
fn each_binder_of_a_local_function_has_the_class_of_its_type() {
    let region = Region::new();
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
    let mut run = Run::of(p, &region);
    let (levels, classes) = open_function(&mut run, fix);
    // The self name comes after the binders.
    assert_eq!(levels, vec![Lvl(0), Lvl(1), Lvl(2)]);
    assert_eq!(classes, vec![Class::One, Class::Zero]);
    let first = run.at(Lvl(0));
    assert_eq!(run.type_text(first), "Heap");
}

#[test]
fn the_scope_keeps_the_type_of_each_field_of_a_branch() {
    let region = Region::new();
    // The fields of `vcons` are in the scope with the types the branch gives
    // them, and the scrutinee took a local definition, not a binder.
    let OnVect { mut run, term, n } = on_vect(&region);
    let entered = run.enter(term, 1, &["k", "head", "tail"]);
    let texts: Vec<String> = entered
        .fields
        .iter()
        .map(|(level, _)| {
            let used = run.at(*level);
            run.type_text(used)
        })
        .collect();
    assert_eq!(texts, vec!["Natural", "T", "Vect(T, k)"]);
    assert_eq!(entered.scrutinee.map(|level| level.0), Some(n.0 + 1));
    assert!(run.locals.definition(n).is_none());
    run.leave(entered);
}

#[test]
fn a_path_reads_a_field_of_a_constructor_that_refines_an_index() {
    let region = Region::new();
    // type Weird(A: Type)(n: Natural) { wrap(free x: A) -> Weird(A, zero); }
    // Its one constructor says `n` is `zero`. The type of `x` names the
    // parameter `A` and no index, so the path reads the field at the `A` the
    // type of `w` gives, whatever its index (`lang.md` 2.10).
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
    let mut run = Run::of(p, &region);
    let level = run.bind("w", w_ty);
    let base = Value::var(level);
    let Some(ty) = run.locals.ty(level).copied() else {
        panic!("the binder lost its type");
    };
    let (_, field) = ok(field_type(&run.cx, &base, &ty, 0));
    assert_eq!(run.show(&field), "Natural");
    let term = run.at(level);
    let name = run.p.b.name("x");
    let proj = run
        .cx
        .store_mut()
        .add(Term::Proj(term, 0, name), Origin::CHECKER);
    assert_eq!(run.type_text(proj), "Natural");
}

// ---- the depth limit --------------------------------------------------------

#[test]
fn a_term_nested_past_the_limit_is_too_deep_and_not_a_crash() {
    let answer = lus_testkit::with_big_stack(|| {
        let region = Region::new();
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;
        let value = p.b.nat_lit(1);
        let mut term = p.b.nat_lit(0);
        for _ in 0..MAX_DEPTH.saturating_add(20) {
            term = p.b.let_in("x", nat_ty, value, term);
        }
        let mut run = Run::of(p, &region);
        run.try_ty(term).err()
    });
    assert_eq!(answer, Some(CoreError::TooDeep));
}

// ---- arrays, lists of contents and layouts ---------------------------------

/// The memory fixture with `Equal(T, left, right)` and its `refl`, and `Unit`.
struct Cells {
    m: Memory,
}

fn cells() -> Cells {
    let mut m = Memory::new();
    let sort = m.b.sort();
    let t_param = m.b.erased("T", sort);
    let t_var = m.b.var(0);
    let left = m.b.erased("left", t_var);
    let t_again = m.b.var(1);
    let right = m.b.erased("right", t_again);
    let eq = m.b.declare_type("Equal", &[t_param, left], &[right]);
    let left_in_result = m.b.var(0);
    let _ = m.b.declare_ctor(eq, "refl", &[], &[left_in_result]);
    m.b.signature
        .builtins_mut()
        .set(Known::PreludeEqual, Found::Type(eq));
    let unit = m.b.declare_type_of("Unit", &[], &[], Some(Class::Many));
    let _ = m.b.declare_ctor(unit, "unit", &[], &[]);
    m.b.signature
        .builtins_mut()
        .set(Known::PreludeUnit, Found::Type(unit));
    Cells { m }
}

/// The context of `scope`, as a function brings its parameters in.
fn scope_of<'r>(
    region: &'r Region,
    c: Cells,
    scope: &[TermId],
) -> (Cx<'r>, LevelGraph, Locals<'r>) {
    let mut m = c.m;
    let levels = m.b.level_graph();
    let cx = m.b.take_cx(region);
    let mut locals = Locals::new(region);
    for ty in scope {
        let value = ok(eval(&cx, locals.env(), *ty));
        locals.push_bound(value);
    }
    (cx, levels, locals)
}

fn empty_cells(c: &mut Cells, count: usize) -> TermId {
    let cell = c.m.cell_of(c.m.u64_ty);
    let items: Vec<TermId> = (0..count).map(|_| c.m.uninit_of(c.m.u64_ty)).collect();
    c.m.b.list(cell, &items)
}

/// The type of the list of the one item `item`, written at the element
/// type `Array(u64, 2)`, under one variable of type `List(Content(u64))`:
/// the item is checked against the array.
fn as_an_array_of_two(
    region: &Region,
    item: impl FnOnce(&mut Cells) -> TermId,
) -> Result<Value<'_>, CoreError> {
    let mut c = cells();
    let two = c.m.b.nat_lit(2);
    let array = c.m.b.array(c.m.u64_ty, two);
    let cell = c.m.cell_of(c.m.u64_ty);
    let cells = c.m.list_of(cell);
    let item = item(&mut c);
    let list = c.m.b.list(array, &[item]);
    let (mut cx, mut levels, mut locals) = scope_of(region, c, &[cells]);
    type_of(&mut cx, &mut levels, &mut locals, list)
}

#[test]
fn a_list_of_contents_is_an_array_only_at_its_length() {
    let region = Region::new();
    // `lang.md` 2.10: an erased `Array(T, n)` is a `List(Content(T))` of
    // length `n`.
    assert_eq!(
        as_an_array_of_two(&region, |c| empty_cells(c, 2)).err(),
        None
    );
    let found = as_an_array_of_two(&region, |c| empty_cells(c, 3));
    assert_eq!(found.err(), Some(CoreError::Malformed));
    let found = as_an_array_of_two(&region, |c| empty_cells(c, 0));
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
    let found = as_an_array_of_two(&region, |c| {
        let cell = c.m.cell_of(c.m.u64_ty);
        let nil = c.m.b.ctor(c.m.nil);
        let nil = c.m.b.app(nil, &[cell]);
        two_more(c, nil)
    });
    assert_eq!(found.err(), None);
    // A list whose length nothing decides is no array, and neither is one
    // that is two items longer.
    let found = as_an_array_of_two(&region, |c| c.m.b.var(0));
    assert_eq!(found.err(), Some(CoreError::Malformed));
    let found = as_an_array_of_two(&region, |c| {
        let tail = c.m.b.var(0);
        two_more(c, tail)
    });
    assert_eq!(found.err(), Some(CoreError::Malformed));
}

/// Whether the two tuple types, each closed, have one layout.
fn one_layout(build: impl FnOnce(&mut Cells) -> (TermId, TermId)) -> bool {
    let region = Region::new();
    let mut c = cells();
    let (one, other) = build(&mut c);
    let (mut cx, mut levels, mut locals) = scope_of(&region, c, &[]);
    let env = *locals.env();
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
    // `(a: ghost u64, b: u64)` holds one word and `(a: u64, b: u64)` two.
    assert!(!one_layout(|c| {
        let a = c.m.b.written(Written::Ghost, "a", c.m.u64_ty);
        let b = c.m.b.binder(Mark::Many, "b", c.m.u64_ty);
        let ghost = c.m.b.tuple_ty(&[a, b]);
        let a = c.m.b.binder(Mark::Many, "a", c.m.u64_ty);
        let b = c.m.b.binder(Mark::Many, "b", c.m.u64_ty);
        (ghost, c.m.b.tuple_ty(&[a, b]))
    }));
    // `(a: u64, h: ghost Natural, b: u64)` and `(a: u64, b: u64)` are two words each:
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
    // `Wrap(F: ghost function (Natural) -> Type)`: `Wrap(F)` and `Wrap(G)` hold what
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
