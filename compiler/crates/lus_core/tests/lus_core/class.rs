//! The class of a type (`lang.md` 1.1), on types built by hand with
//! `lus_core::testing`: one test for each rule, and the fixed point of the
//! structural class over recursive and mutually recursive formers.

use lus_core::class::{
    Class4, ClassFormula, Locals, class_held_tracked, class_of, fits, formula, known_class_of,
    misfit, structural,
};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Class, FixId, GlobalId, LevelId, Lvl, Mark, Origin, TermId, TypeConId};
use lus_core::library::{Found, Known};
use lus_core::meta::MetaMode;
use lus_core::region::Region;
use lus_core::signature::GlobalKind;
use lus_core::term::{PiClass, SortClass, Term, Unfold, Written};
use lus_core::testing::{Builder, Tokens};
use lus_core::value::{Env, Head, Spine, Value};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The declarations every test reads: `u64: * Type`, `Heap: 1 Type`,
/// `Region: 0 Type`, `Lt: function (a: u64, b: u64) -> 0 Type`, and `Str: *
/// Type`, which the checker knows by name.
struct Fixture {
    b: Builder,
    u64: TermId,
    heap_ty: TermId,
    region: TermId,
    lt: GlobalId,
    str_type: GlobalId,
}

impl Fixture {
    fn new() -> Fixture {
        let mut b = Builder::new();
        let many = b.sort_of(SortClass::Many);
        let u64_id = b.declare_global("u64", many, None, Unfold::Transparent, GlobalKind::Extern);
        let u64 = b.global(u64_id);
        let one = b.sort_of(SortClass::One);
        let heap_id = b.declare("Heap", one);
        let heap_ty = b.global(heap_id);
        let zero = b.sort_of(SortClass::Zero);
        let region_id = b.declare("Region", zero);
        let region = b.global(region_id);
        let a = b.binder(Mark::Many, "a", u64);
        let second = b.binder(Mark::Many, "b", u64);
        let proof = b.sort_of(SortClass::Zero);
        let lt_ty = b.pi(&[a, second], proof);
        let lt = b.declare("Lt", lt_ty);
        let many = b.sort_of(SortClass::Many);
        let str_type = b.declare_global("Str", many, None, Unfold::Transparent, GlobalKind::Extern);
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::EffectsStr, Found::Global(str_type));
        Fixture {
            b,
            u64,
            heap_ty,
            region,
            lt,
            str_type,
        }
    }

    /// `Lt(x, y)` on two literals: a proposition, of class `0`.
    fn fact(&mut self) -> TermId {
        let head = self.b.global(self.lt);
        let x = self.b.u64_lit(1);
        let y = self.b.u64_lit(2);
        self.b.app(head, &[x, y])
    }

    /// The class of a closed type.
    fn class(self, ty: TermId) -> Class4 {
        let mut b = self.b;
        let region = Region::new();
        let cx = b.take_cx(&region);
        closed_class(&cx, ty)
    }
}

/// The class of a closed type in a context.
fn closed_class(cx: &Cx, ty: TermId) -> Class4 {
    let value = ok(eval(cx, &Env::empty(), ty));
    ok(class_of(cx, Locals::closed(), &value))
}

/// The class of a type that stands under variables of the given types, each
/// type under the variables before it.
fn open_class(cx: &Cx, types: &[TermId], ty: TermId) -> Class4 {
    let mut env = Env::empty();
    let mut values = Vec::new();
    for (level, &written) in types.iter().enumerate() {
        values.push(ok(eval(cx, &env, written)));
        env = env.push(
            cx.region(),
            Value::var(Lvl(u32::try_from(level).unwrap_or(u32::MAX))),
        );
    }
    let value = ok(eval(cx, &env, ty));
    ok(class_of(cx, Locals::Types(&values), &value))
}

/// `type (T: Type) { none; some(value: T); }`.
fn option(b: &mut Builder) -> TypeConId {
    let sort = b.sort();
    let t = b.erased("T", sort);
    let option = b.declare_type("Option", &[t], &[]);
    b.declare_ctor(option, "none", &[], &[]);
    let t_var = b.var(0);
    let value = b.binder(Mark::Many, "value", t_var);
    b.declare_ctor(option, "some", &[value], &[]);
    option
}

// ---- a sort ----------------------------------------------------------------

#[test]
fn a_sort_is_zero_whatever_types_it_admits() {
    for class in [
        SortClass::Any,
        SortClass::Zero,
        SortClass::One,
        SortClass::Many,
        SortClass::Tracked,
    ] {
        let mut f = Fixture::new();
        let sort = f.b.sort_of(class);
        assert_eq!(f.class(sort), Class4::Zero);
    }
}

// ---- a function type ---------------------------------------------------------

#[test]
fn a_function_type_to_an_owned_value_is_many_all_the_same() {
    // A function value is a code address, whatever it returns.
    let mut f = Fixture::new();
    let ty = f.b.pi(&[], f.heap_ty);
    assert_eq!(f.class(ty), Class4::Many);
}

#[test]
fn a_function_type_to_a_proof_or_a_type_is_zero() {
    let mut f = Fixture::new();
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let fact = f.fact();
    let lemma = f.b.pi(&[x], fact);
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let sort = f.b.sort();
    let family = f.b.pi(&[x], sort);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, lemma), Class4::Zero);
    assert_eq!(closed_class(&cx, family), Class4::Zero);
}

#[test]
fn a_function_type_to_a_type_is_zero_whatever_it_takes() {
    // `function (h: Heap) -> Type` is a type former: it only mentions `h`
    // (`lang.md` 1.2). The same binder with a fact for a result runs.
    let mut f = Fixture::new();
    let h = f.b.written(Written::None, "h", f.heap_ty);
    let sort = f.b.sort();
    let family = f.b.pi(&[h], sort);
    let h = f.b.written(Written::None, "h", f.heap_ty);
    let once = f.b.written(Written::Once, "n", f.u64);
    let sort = f.b.sort_of(SortClass::Many);
    let marked = f.b.pi(&[once], sort);
    let lemma = f.b.pi(&[h], f.region);
    // A function that takes a value used once and gives a type former has
    // a result of class `0`, and runs.
    let h = f.b.written(Written::None, "h", f.heap_ty);
    let x = f.b.written(Written::None, "x", f.u64);
    let sort = f.b.sort();
    let inner = f.b.pi(&[x], sort);
    let curried = f.b.pi(&[h], inner);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, family), Class4::Zero);
    assert_eq!(closed_class(&cx, marked), Class4::Zero);
    assert_eq!(closed_class(&cx, lemma), Class4::Many);
    assert_eq!(closed_class(&cx, curried), Class4::Many);
}

#[test]
fn a_closed_type_is_read_past_what_a_branch_defined() {
    // `function (T: Type, x: T) -> Region` takes nothing known to be used
    // once. A branch that defined the first local as `Heap` says nothing of
    // `T` (`lang.md` 2.6).
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let t_var = f.b.var(0);
    let x = f.b.written(Written::None, "x", t_var);
    let ty = f.b.pi(&[t, x], f.region);
    let heap_ty = f.heap_ty;
    let mut b = f.b;
    let region = Region::new();
    let mut cx = b.take_cx(&region);
    let heap = ok(eval(&cx, &Env::empty(), heap_ty));
    let value = ok(eval(&cx, &Env::empty(), ty));
    assert_eq!(
        ok(class_of(&cx, Locals::closed_in(&cx), &value)),
        Class4::Zero
    );
    cx.push_def(Lvl(0), heap);
    assert_eq!(
        ok(class_of(&cx, Locals::closed_in(&cx), &value)),
        Class4::Zero
    );
    assert_eq!(ok(class_of(&cx, Locals::closed(), &value)), Class4::Many);
}

#[test]
fn a_function_type_written_zero_is_zero_whatever_it_returns() {
    let mut f = Fixture::new();
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let ty = f.b.pi_of(&[x], f.u64, PiClass::Zero);
    assert_eq!(f.class(ty), Class4::Zero);
}

#[test]
fn a_function_type_whose_result_is_a_variable_of_a_classed_sort_is_a_function() {
    // `function (T: * Type, x: T) -> T` is a function: `*`, and not the class
    // of `T`, which happens to be `*` too; the same with `T: 1 Type` shows it.
    for (class, expected) in [
        (SortClass::Many, Class4::Many),
        (SortClass::One, Class4::Many),
        (SortClass::Any, Class4::Many),
        (SortClass::Zero, Class4::Zero),
        // A function that gives a token runs.
        (SortClass::Tracked, Class4::Many),
    ] {
        let mut f = Fixture::new();
        let sort = f.b.sort_of(class);
        let t = f.b.erased("T", sort);
        let t_var = f.b.var(0);
        let x = f.b.binder(Mark::Many, "x", t_var);
        let result = f.b.var(1);
        let ty = f.b.pi(&[t, x], result);
        assert_eq!(f.class(ty), expected, "{class:?}");
    }
}

/// The class of the written type `ty` read where the variable of index `0`
/// stands for the closed term `stands`.
fn class_where(cx: &Cx, stands: TermId, ty: TermId) -> Class4 {
    let value = ok(eval(cx, &Env::empty(), stands));
    let read = ok(eval(cx, &Env::empty().push(cx.region(), value), ty));
    ok(class_of(cx, Locals::closed(), &read))
}

#[test]
fn a_function_type_read_again_has_the_class_of_what_its_variable_stands_for() {
    // `function (x: u64) -> T` and `function (1 n: u64) -> T`, with `T` a
    // variable of the environment, each read at several values of `T` in
    // turn, and again: the class of a type is read after substitution
    // (rule 2 of `lang.md` 1.3), so the second reading of one written type
    // at another value is no copy of the first.
    let mut f = Fixture::new();
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let result = f.b.var(1);
    let plain = f.b.pi(&[x], result);
    let n = f.b.written(Written::Once, "n", f.u64);
    let result = f.b.var(1);
    let taking = f.b.pi(&[n], result);
    let sort = f.b.sort();
    let (region, heap_ty) = (f.region, f.heap_ty);
    let mut b = f.b;
    let values = Region::new();
    let cx = b.take_cx(&values);
    for _ in 0..2 {
        assert_eq!(class_where(&cx, region, plain), Class4::Zero);
        assert_eq!(class_where(&cx, heap_ty, plain), Class4::Many);
        // A function whose result is a type is `0` whatever it takes.
        assert_eq!(class_where(&cx, sort, taking), Class4::Zero);
        assert_eq!(class_where(&cx, region, taking), Class4::Many);
    }
}

// ---- a tuple type --------------------------------------------------------------

#[test]
fn a_tuple_type_read_again_has_the_classes_of_what_its_variables_stand_for() {
    // `(a: T, b: u64)`, with `T` a variable of the environment, read at
    // several values of `T` in turn, and again.
    let mut f = Fixture::new();
    let t = f.b.var(0);
    let a = f.b.binder(Mark::Many, "a", t);
    let b_field = f.b.binder(Mark::Many, "b", f.u64);
    let pair = f.b.tuple_ty(&[a, b_field]);
    let (region, heap_ty, u64) = (f.region, f.heap_ty, f.u64);
    let mut b = f.b;
    let values = Region::new();
    let cx = b.take_cx(&values);
    for _ in 0..2 {
        assert_eq!(class_where(&cx, heap_ty, pair), Class4::One);
        assert_eq!(class_where(&cx, region, pair), Class4::Many);
        assert_eq!(class_where(&cx, u64, pair), Class4::Many);
    }
}

#[test]
fn a_tuple_type_whose_class_reads_a_length_is_read_at_each_length() {
    // `(a: [Heap; n])`, with `n` a variable of the environment: no element
    // is copyable, and two hold a value used once (`lang.md` 2.10). The
    // class reads `n` as a number, so no summary answers it.
    let mut f = Fixture::new();
    let n = f.b.var(0);
    let array = f.b.array(f.heap_ty, n);
    let a = f.b.binder(Mark::Many, "a", array);
    let holder = f.b.tuple_ty(&[a]);
    let none = f.b.nat_lit(0);
    let two = f.b.nat_lit(2);
    let mut b = f.b;
    let values = Region::new();
    let cx = b.take_cx(&values);
    for _ in 0..2 {
        assert_eq!(class_where(&cx, none, holder), Class4::Many);
        assert_eq!(class_where(&cx, two, holder), Class4::One);
    }
}

#[test]
fn a_tuple_type_whose_class_applies_a_variable_is_read_at_each_value() {
    // `(a: F(1))`, with `F` a variable of the environment: the field is a
    // type only once `F` is given, and has the class of what it gives.
    let mut f = Fixture::new();
    let head = f.b.var(0);
    let one = f.b.u64_lit(1);
    let applied = f.b.app(head, &[one]);
    let a = f.b.binder(Mark::Many, "a", applied);
    let holder = f.b.tuple_ty(&[a]);
    let n = f.b.binder(Mark::Many, "n", f.u64);
    let to_heap = f.b.lam(&[n], f.heap_ty);
    let n = f.b.binder(Mark::Many, "n", f.u64);
    let to_word = f.b.lam(&[n], f.u64);
    let mut b = f.b;
    let values = Region::new();
    let cx = b.take_cx(&values);
    for _ in 0..2 {
        assert_eq!(class_where(&cx, to_heap, holder), Class4::One);
        assert_eq!(class_where(&cx, to_word, holder), Class4::Many);
    }
}

#[test]
fn a_tuple_type_that_names_a_far_variable_is_read_at_each_value() {
    // `(a: T)` with `T` the variable of index 40, past what the store lists
    // of the variables a term names: it is walked each time.
    let mut f = Fixture::new();
    let far = f.b.var(40);
    let a = f.b.binder(Mark::Many, "a", far);
    let holder = f.b.tuple_ty(&[a]);
    let (heap_ty, u64) = (f.heap_ty, f.u64);
    let mut b = f.b;
    let values = Region::new();
    let cx = b.take_cx(&values);
    let read = |stands: TermId| {
        let value = ok(eval(&cx, &Env::empty(), stands));
        let nothing = (0..40).map(|_| Value::Nat(cx.region().nat(0u32.into())));
        let env = Env::empty()
            .push(cx.region(), value)
            .extend(cx.region(), nothing);
        let read = ok(eval(&cx, &env, holder));
        ok(class_of(&cx, Locals::closed(), &read))
    };
    for _ in 0..2 {
        assert_eq!(read(heap_ty), Class4::One);
        assert_eq!(read(u64), Class4::Many);
    }
}

#[test]
fn a_tuple_type_of_an_unsolved_type_has_its_class_once_it_is_found() {
    // `(a: ?0)`: the type of the field is not found yet, so its class is
    // not known, and what was read of it is not kept.
    let mut f = Fixture::new();
    let unknown = f.b.meta(0);
    let a = f.b.binder(Mark::Many, "a", unknown);
    let holder = f.b.tuple_ty(&[a]);
    let u64 = f.u64;
    let mut b = f.b;
    let values = Region::new();
    let mut cx = b.take_cx(&values);
    let sort = Value::Sort(LevelId::new(0), SortClass::Any);
    let meta = cx
        .metas_mut()
        .fresh(sort, MetaMode::Erased, Origin::CHECKER);
    assert_eq!(closed_class(&cx, holder), Class4::Unknown);
    let solution = ok(eval(&cx, &Env::empty(), u64));
    ok(lus_core::meta::solve_with_value(&mut cx, meta, solution));
    assert_eq!(closed_class(&cx, holder), Class4::Many);
}

#[test]
fn a_tuple_type_read_again_sees_a_name_the_checker_learns() {
    // `(a: Text)` with `Text: Type`: not known, until `Text` is the string
    // type the checker knows by name, which is `*`.
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let text = f.b.declare("Text", sort);
    let text_ty = f.b.global(text);
    let a = f.b.binder(Mark::Many, "a", text_ty);
    let holder = f.b.tuple_ty(&[a]);
    let mut b = f.b;
    let values = Region::new();
    let mut cx = b.take_cx(&values);
    assert_eq!(closed_class(&cx, holder), Class4::Unknown);
    cx.signature_mut()
        .set_builtin(Known::EffectsStr, Found::Global(text));
    assert_eq!(closed_class(&cx, holder), Class4::Many);
}

#[test]
fn a_tuple_type_written_again_where_the_store_went_back_is_read_anew() {
    // `(a: Heap)` is read, the store goes back to before it, and `(a: u64)`
    // is written at the same place: it has its own class.
    let mut f = Fixture::new();
    let heap = f.b.binder(Mark::Many, "a", f.heap_ty);
    let word = f.b.binder(Mark::Many, "a", f.u64);
    let mut b = f.b;
    let values = Region::new();
    let mut cx = b.take_cx(&values);
    let mark = cx.store().mark();
    let telescope = cx.store_mut().add_telescope(&[heap]);
    let first = cx
        .store_mut()
        .add(Term::TupleTy(telescope, None), Origin::CHECKER);
    assert_eq!(closed_class(&cx, first), Class4::One);
    cx.store_mut().rewind(mark);
    let again = cx.store_mut().add_telescope(&[word]);
    let second = cx
        .store_mut()
        .add(Term::TupleTy(again, None), Origin::CHECKER);
    assert_eq!((again, second), (telescope, first));
    assert_eq!(closed_class(&cx, second), Class4::Many);
}

#[test]
fn a_tuple_type_is_the_largest_class_of_its_fields() {
    let mut f = Fixture::new();
    let a = f.b.binder(Mark::Many, "a", f.u64);
    let fact = f.fact();
    let p = f.b.erased("p", fact);
    let data = f.b.tuple_ty(&[a, p]);
    let a = f.b.binder(Mark::Many, "a", f.u64);
    let h = f.b.binder(Mark::One, "h", f.heap_ty);
    let owned = f.b.tuple_ty(&[a, h]);
    let fact = f.fact();
    let p = f.b.erased("p", fact);
    let proof = f.b.tuple_ty(&[p]);
    let empty = f.b.tuple_ty(&[]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, data), Class4::Many);
    assert_eq!(closed_class(&cx, owned), Class4::One);
    assert_eq!(closed_class(&cx, proof), Class4::Zero);
    assert_eq!(closed_class(&cx, empty), Class4::Zero);
}

#[test]
fn a_tuple_type_takes_the_classes_of_unmarked_fields_from_their_types() {
    // `(a: u64, h: Heap)` is `1` through `Heap`, `(a: u64, p: Lt(1, 2))` is
    // `*` and `(p: Lt(1, 2))` is `0`: no field is written `0` or `1`.
    let mut f = Fixture::new();
    let a = f.b.binder(Mark::Many, "a", f.u64);
    let h = f.b.binder(Mark::Many, "h", f.heap_ty);
    let owned = f.b.tuple_ty(&[a, h]);
    let a = f.b.binder(Mark::Many, "a", f.u64);
    let fact = f.fact();
    let p = f.b.binder(Mark::Many, "p", fact);
    let data = f.b.tuple_ty(&[a, p]);
    let fact = f.fact();
    let p = f.b.binder(Mark::Many, "p", fact);
    let proof = f.b.tuple_ty(&[p]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, owned), Class4::One);
    assert_eq!(closed_class(&cx, data), Class4::Many);
    assert_eq!(closed_class(&cx, proof), Class4::Zero);
}

#[test]
fn a_tuple_type_is_the_class_written_in_front_of_it() {
    let mut f = Fixture::new();
    let a = f.b.binder(Mark::Many, "a", f.u64);
    let ty = f.b.tuple_ty_of(&[a], Some(Class::Zero));
    assert_eq!(f.class(ty), Class4::Zero);
}

#[test]
fn a_field_written_zero_adds_nothing_and_one_written_one_adds_one() {
    let mut f = Fixture::new();
    let ghost = f.b.written(Written::Ghost, "a", f.u64);
    let ghostly = f.b.tuple_ty(&[ghost]);
    let once = f.b.written(Written::Once, "a", f.u64);
    let used_once = f.b.tuple_ty(&[once]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, ghostly), Class4::Zero);
    assert_eq!(closed_class(&cx, used_once), Class4::One);
}

#[test]
fn a_field_written_tracked_adds_tracked_only_where_its_type_is_counted() {
    // A mark is read at each instance (`lang.md` 1.2): `(x: tracked u64)`
    // only mentions a copyable value and `(x: tracked Lt(1, 2))` holds a
    // fact, so both are `0`, while `(x: tracked Heap)` owns its `Heap`.
    let mut f = Fixture::new();
    let copyable = f.b.written(Written::Tracked, "x", f.u64);
    let copyable = f.b.tuple_ty(&[copyable]);
    let fact = f.fact();
    let fact = f.b.written(Written::Tracked, "x", fact);
    let fact = f.b.tuple_ty(&[fact]);
    let owned = f.b.written(Written::Tracked, "x", f.heap_ty);
    let owned = f.b.tuple_ty(&[owned]);
    let a = f.b.binder(Mark::Many, "a", f.u64);
    let x = f.b.written(Written::Tracked, "x", f.u64);
    let data = f.b.tuple_ty(&[a, x]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, copyable), Class4::Zero);
    assert_eq!(closed_class(&cx, fact), Class4::Zero);
    assert_eq!(closed_class(&cx, owned), Class4::Tracked);
    assert_eq!(closed_class(&cx, data), Class4::Many);
}

#[test]
fn a_later_field_of_a_tuple_type_may_have_an_earlier_one_as_its_type() {
    // `(T: * Type, x: T)`: `T` is a type, of class `0`, and `x` is `*`.
    let mut f = Fixture::new();
    let sort = f.b.sort_of(SortClass::Many);
    let t = f.b.erased("T", sort);
    let t_var = f.b.var(0);
    let x = f.b.binder(Mark::Many, "x", t_var);
    let ty = f.b.tuple_ty(&[t, x]);
    assert_eq!(f.class(ty), Class4::Many);
}

// ---- a type former --------------------------------------------------------------

#[test]
fn a_type_former_with_a_declared_class_has_it() {
    let mut f = Fixture::new();
    let fd = f.b.declare_type_of("Fd", &[], &[], Some(Class::One));
    let raw = f.b.binder(Mark::Many, "raw", f.u64);
    f.b.declare_ctor(fd, "fd", &[raw], &[]);
    let ty = f.b.type_con(fd);
    assert_eq!(f.class(ty), Class4::One);
}

#[test]
fn option_has_the_class_of_its_argument() {
    let mut f = Fixture::new();
    let option = option(&mut f.b);
    let head = f.b.type_con(option);
    let of_u64 = f.b.app(head, &[f.u64]);
    let head = f.b.type_con(option);
    let of_heap = f.b.app(head, &[f.heap_ty]);
    let fact = f.fact();
    let head = f.b.type_con(option);
    let of_fact = f.b.app(head, &[fact]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(ok(formula(&cx, option)), ClassFormula::Param(0));
    assert_eq!(closed_class(&cx, of_u64), Class4::Many);
    assert_eq!(closed_class(&cx, of_heap), Class4::One);
    assert_eq!(closed_class(&cx, of_fact), Class4::Zero);
    // The formula was computed once and is kept.
    assert_eq!(
        cx.signature().class_formula(option),
        Some(&ClassFormula::Param(0))
    );
}

#[test]
fn a_field_written_one_makes_the_former_one_whatever_its_type() {
    // type W { w(1 x: u64, 0 h: Heap); }: `x` is written `1` and `h` adds
    // nothing, so `W` is `1`, and so is `Option(W)`.
    let mut f = Fixture::new();
    let option = option(&mut f.b);
    let w = f.b.declare_type("W", &[], &[]);
    let x = f.b.written(Written::Once, "x", f.u64);
    let h = f.b.written(Written::Ghost, "h", f.heap_ty);
    f.b.declare_ctor(w, "w", &[x, h], &[]);
    let head = f.b.type_con(option);
    let w_ty = f.b.type_con(w);
    let ty = f.b.app(head, &[w_ty]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(ok(formula(&cx, w)), ClassFormula::Constant(Class::One));
    assert_eq!(closed_class(&cx, ty), Class4::One);
}

#[test]
fn a_field_written_zero_adds_nothing_even_of_an_owned_type() {
    // type G { g(0 h: Heap); }: the only field is erased, so `G` is `0`,
    // and so is `Option(G)`.
    let mut f = Fixture::new();
    let option = option(&mut f.b);
    let g = f.b.declare_type("G", &[], &[]);
    let h = f.b.written(Written::Ghost, "h", f.heap_ty);
    f.b.declare_ctor(g, "g", &[h], &[]);
    let head = f.b.type_con(option);
    let g_ty = f.b.type_con(g);
    let ty = f.b.app(head, &[g_ty]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(ok(formula(&cx, g)), ClassFormula::Constant(Class::Zero));
    assert_eq!(closed_class(&cx, ty), Class4::Zero);
}

/// `type Box(T: <sort>) { box(f: function (x: u64) -> T); }`.
fn boxed(f: &mut Fixture, sort: SortClass) -> TypeConId {
    let sort = f.b.sort_of(sort);
    let t = f.b.erased("T", sort);
    let boxed = f.b.declare_type("Box", &[t], &[]);
    // Under [T]: the field; the result is under [T, x].
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let t_var = f.b.var(1);
    let function = f.b.pi(&[x], t_var);
    let field = f.b.binder(Mark::Many, "f", function);
    f.b.declare_ctor(boxed, "box", &[field], &[]);
    boxed
}

#[test]
fn a_function_field_whose_result_is_a_parameter_runs_only_when_the_argument_does() {
    // `Box(R)` holds a function that returns an `R`: it is `0` when `R` is,
    // and a code address, `*`, at any other argument.
    let mut f = Fixture::new();
    let boxed = boxed(&mut f, SortClass::Any);
    let head = f.b.type_con(boxed);
    let of_region = f.b.app(head, &[f.region]);
    let head = f.b.type_con(boxed);
    let of_u64 = f.b.app(head, &[f.u64]);
    let head = f.b.type_con(boxed);
    let of_heap = f.b.app(head, &[f.heap_ty]);
    let head = f.b.type_con(boxed);
    let r = f.b.var(0);
    let of_var = f.b.app(head, &[r]);
    let zero = f.b.sort_of(SortClass::Zero);
    let many = f.b.sort_of(SortClass::Many);
    let any = f.b.sort();
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(
        ok(formula(&cx, boxed)),
        ClassFormula::Runs(Box::new(ClassFormula::Param(0)))
    );
    assert_eq!(closed_class(&cx, of_region), Class4::Zero);
    assert_eq!(closed_class(&cx, of_u64), Class4::Many);
    assert_eq!(closed_class(&cx, of_heap), Class4::Many);
    // `R: 0 Type` is `0` and `R: * Type` is `*`. `R: Type` is not known,
    // but a function that returns it is a function all the same.
    assert_eq!(open_class(&cx, &[zero], of_var), Class4::Zero);
    assert_eq!(open_class(&cx, &[many], of_var), Class4::Many);
    assert_eq!(open_class(&cx, &[any], of_var), Class4::Many);
}

#[test]
fn a_function_field_whose_result_is_a_parameter_of_zero_type_is_zero() {
    // type P(T: 0 Type) { p(f: function (x: u64) -> T); }: every `T` is `0`,
    // so the function returns a proof and is erased.
    let mut f = Fixture::new();
    let p = boxed(&mut f, SortClass::Zero);
    let head = f.b.type_con(p);
    let of_region = f.b.app(head, &[f.region]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(ok(formula(&cx, p)), ClassFormula::Constant(Class::Zero));
    assert_eq!(closed_class(&cx, of_region), Class4::Zero);
}

#[test]
fn a_parameter_of_a_classed_sort_has_the_class_of_the_sort() {
    // type Cell(T: * Type) { cell(value: T); } is `*` at every argument, and
    // Cell(T: 1 Type) still waits on it: `1 Type` holds `*` types too.
    for (sort, expected) in [
        (SortClass::Many, ClassFormula::Constant(Class::Many)),
        (SortClass::Zero, ClassFormula::Constant(Class::Zero)),
        (SortClass::One, ClassFormula::Param(0)),
        (SortClass::Tracked, ClassFormula::Param(0)),
    ] {
        let mut f = Fixture::new();
        let sort_ty = f.b.sort_of(sort);
        let t = f.b.erased("T", sort_ty);
        let cell = f.b.declare_type("Content", &[t], &[]);
        let t_var = f.b.var(0);
        let value = f.b.binder(Mark::Many, "value", t_var);
        f.b.declare_ctor(cell, "cell", &[value], &[]);
        let mut b = f.b;
        let region = Region::new();
        let cx = b.take_cx(&region);
        assert_eq!(ok(formula(&cx, cell)), expected, "{sort:?}");
    }
}

#[test]
fn a_formula_waits_on_a_parameter_through_another_former() {
    // type Wrap(T: Type) { wrap(inner: Box(T)); } waits on `T` the way `Box`
    // does.
    let mut f = Fixture::new();
    let boxed = boxed(&mut f, SortClass::Any);
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let wrap = f.b.declare_type("Wrap", &[t], &[]);
    let head = f.b.type_con(boxed);
    let t_var = f.b.var(0);
    let box_of = f.b.app(head, &[t_var]);
    let inner = f.b.binder(Mark::Many, "inner", box_of);
    f.b.declare_ctor(wrap, "wrap", &[inner], &[]);
    let head = f.b.type_con(wrap);
    let wrap_region = f.b.app(head, &[f.region]);
    let head = f.b.type_con(wrap);
    let wrap_u64 = f.b.app(head, &[f.u64]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(
        ok(formula(&cx, wrap)),
        ClassFormula::Runs(Box::new(ClassFormula::Param(0)))
    );
    assert_eq!(closed_class(&cx, wrap_region), Class4::Zero);
    assert_eq!(closed_class(&cx, wrap_u64), Class4::Many);
}

#[test]
fn nat_has_no_runtime_field_and_is_zero() {
    // `type Nat { zero; succ(pred: Nat); }`: the recursive field starts at
    // `0` and nothing raises it.
    let mut b = Builder::new();
    let nat = b.declare_type("Nat", &[], &[]);
    b.declare_ctor(nat, "zero", &[], &[]);
    let nat_ty = b.type_con(nat);
    let pred = b.binder(Mark::Many, "pred", nat_ty);
    b.declare_ctor(nat, "succ", &[pred], &[]);
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(
        ok(structural(&cx, nat)),
        ClassFormula::Constant(Class::Zero)
    );
    let ty = Value::TypeCon(nat, region.run(Vec::new()));
    assert_eq!(ok(class_of(&cx, Locals::closed(), &ty)), Class4::Zero);
}

#[test]
fn a_list_is_the_class_of_its_items_unless_it_declares_zero() {
    for declared in [None, Some(Class::Zero)] {
        let mut f = Fixture::new();
        let sort = f.b.sort();
        let t = f.b.erased("T", sort);
        let list = f.b.declare_type_of("List", &[t], &[], declared);
        f.b.declare_ctor(list, "nil", &[], &[]);
        // cons(head: T, tail: List(T)): under [T], then under [T, head].
        let t_var = f.b.var(0);
        let head = f.b.binder(Mark::Many, "head", t_var);
        let list_head = f.b.type_con(list);
        let t_var = f.b.var(1);
        let list_of_t = f.b.app(list_head, &[t_var]);
        let tail = f.b.binder(Mark::Many, "tail", list_of_t);
        f.b.declare_ctor(list, "cons", &[head, tail], &[]);
        let list_head = f.b.type_con(list);
        let of_heap = f.b.app(list_head, &[f.heap_ty]);
        let mut b = f.b;
        let region = Region::new();
        let cx = b.take_cx(&region);
        assert_eq!(ok(structural(&cx, list)), ClassFormula::Param(0));
        let expected = match declared {
            None => Class4::One,
            Some(_) => Class4::Zero,
        };
        assert_eq!(closed_class(&cx, of_heap), expected, "{declared:?}");
    }
}

#[test]
fn a_vector_indexed_by_its_length_is_the_class_of_its_items() {
    // type Vec(T: Type) (n: Nat) {
    //     vnil: Vec(T, zero);
    //     vcons(n: Nat, head: T, tail: Vec(T, n)): Vec(T, succ(n));
    // }
    let mut f = Fixture::new();
    let nat = f.b.declare_type("Nat", &[], &[]);
    let zero = f.b.declare_ctor(nat, "zero", &[], &[]);
    let nat_ty = f.b.type_con(nat);
    let pred = f.b.binder(Mark::Many, "pred", nat_ty);
    let succ = f.b.declare_ctor(nat, "succ", &[pred], &[]);
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let nat_ty = f.b.type_con(nat);
    let n = f.b.erased("n", nat_ty);
    let vec = f.b.declare_type("Vec", &[t], &[n]);
    let zero_term = f.b.ctor(zero);
    f.b.declare_ctor(vec, "vnil", &[], &[zero_term]);
    // Under [T]: n; under [T, n]: head: T; under [T, n, head]: tail: Vec(T, n).
    let nat_ty = f.b.type_con(nat);
    let n = f.b.erased("n", nat_ty);
    let t_var = f.b.var(1);
    let head = f.b.binder(Mark::Many, "head", t_var);
    let vec_head = f.b.type_con(vec);
    let t_var = f.b.var(2);
    let n_var = f.b.var(1);
    let vec_of = f.b.app(vec_head, &[t_var, n_var]);
    let tail = f.b.binder(Mark::Many, "tail", vec_of);
    let succ_head = f.b.ctor(succ);
    let n_var = f.b.var(2);
    let index = f.b.app(succ_head, &[n_var]);
    f.b.declare_ctor(vec, "vcons", &[n, head, tail], &[index]);
    let vec_head = f.b.type_con(vec);
    let three = f.b.nat_lit(3);
    let of_u64 = f.b.app(vec_head, &[f.u64, three]);
    let vec_head = f.b.type_con(vec);
    let one = f.b.nat_lit(1);
    let of_region = f.b.app(vec_head, &[f.region, one]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(ok(formula(&cx, vec)), ClassFormula::Param(0));
    assert_eq!(closed_class(&cx, of_u64), Class4::Many);
    assert_eq!(closed_class(&cx, of_region), Class4::Zero);
}

#[test]
fn mutually_recursive_formers_are_computed_together() {
    // type Tree(T: Type) { node(item: T, kids: Forest(T)); }
    // type Forest(T: Type) { leaves; grove(first: Tree(T), rest: Forest(T)); }
    // `Tree` is declared first and names `Forest` before `Forest` has its
    // constructors; the class of either is asked for only once both have.
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let tree = f.b.declare_type("Tree", &[t], &[]);
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let forest = f.b.declare_type("Forest", &[t], &[]);
    let t_var = f.b.var(0);
    let item = f.b.binder(Mark::Many, "item", t_var);
    let forest_head = f.b.type_con(forest);
    let t_var = f.b.var(1);
    let forest_of = f.b.app(forest_head, &[t_var]);
    let kids = f.b.binder(Mark::Many, "kids", forest_of);
    f.b.declare_ctor(tree, "node", &[item, kids], &[]);
    f.b.declare_ctor(forest, "leaves", &[], &[]);
    let tree_head = f.b.type_con(tree);
    let t_var = f.b.var(0);
    let tree_of = f.b.app(tree_head, &[t_var]);
    let first = f.b.binder(Mark::Many, "first", tree_of);
    let forest_head = f.b.type_con(forest);
    let t_var = f.b.var(1);
    let forest_of = f.b.app(forest_head, &[t_var]);
    let rest = f.b.binder(Mark::Many, "rest", forest_of);
    f.b.declare_ctor(forest, "grove", &[first, rest], &[]);
    let forest_head = f.b.type_con(forest);
    let of_heap = f.b.app(forest_head, &[f.heap_ty]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    // `Forest` holds a `T` only through `Tree`.
    assert_eq!(closed_class(&cx, of_heap), Class4::One);
    // `Forest` tells its two constructors apart by a tag, so a `Tree` of
    // tokens holds one, and is in the program for it (`lang.md` 2.4). What
    // the fields of `Forest` give has that `Tree` in it.
    let tagged = ClassFormula::Tag(Box::new(ClassFormula::Param(0)));
    assert_eq!(cx.signature().class_formula(forest), Some(&tagged));
    assert_eq!(cx.signature().class_formula(tree), Some(&tagged));
}

#[test]
fn a_recursive_occurrence_at_other_arguments_is_followed_to_the_fixed_point() {
    // type Swap(A: Type, B: Type) { stop; step(a: A, rest: Swap(B, A)); }:
    // a first pass sees only `A`, and the recursive field brings in `B`.
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let a = f.b.erased("A", sort);
    let sort = f.b.sort();
    let b_param = f.b.erased("B", sort);
    let swap = f.b.declare_type("Swap", &[a, b_param], &[]);
    f.b.declare_ctor(swap, "stop", &[], &[]);
    // Under [A, B]: a: A; under [A, B, a]: rest: Swap(B, A).
    let a_var = f.b.var(1);
    let first = f.b.binder(Mark::Many, "a", a_var);
    let swap_head = f.b.type_con(swap);
    let b_var = f.b.var(1);
    let a_var = f.b.var(2);
    let swapped = f.b.app(swap_head, &[b_var, a_var]);
    let rest = f.b.binder(Mark::Many, "rest", swapped);
    f.b.declare_ctor(swap, "step", &[first, rest], &[]);
    let fact = f.fact();
    let swap_head = f.b.type_con(swap);
    let ty = f.b.app(swap_head, &[fact, f.heap_ty]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(
        ok(formula(&cx, swap)),
        ClassFormula::Max(vec![ClassFormula::Param(0), ClassFormula::Param(1)])
    );
    assert_eq!(closed_class(&cx, ty), Class4::One);
}

// ---- a variable -----------------------------------------------------------------

#[test]
fn a_variable_has_the_class_of_the_sort_that_ends_its_type() {
    for (class, expected) in [
        (SortClass::Many, Class4::Many),
        (SortClass::One, Class4::One),
        (SortClass::Zero, Class4::Zero),
        (SortClass::Tracked, Class4::Tracked),
        (SortClass::Any, Class4::Unknown),
    ] {
        let mut b = Builder::new();
        let sort = b.sort_of(class);
        let t = b.var(0);
        let region = Region::new();
        let cx = b.take_cx(&region);
        assert_eq!(open_class(&cx, &[sort], t), expected, "{class:?}");
    }
}

#[test]
fn an_applied_variable_has_the_class_of_the_sort_its_type_ends_in() {
    // F: function (x: u64) -> 1 Type, and the type F(3).
    let mut f = Fixture::new();
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let one = f.b.sort_of(SortClass::One);
    let family = f.b.pi(&[x], one);
    let f_var = f.b.var(0);
    let three = f.b.u64_lit(3);
    let applied = f.b.app(f_var, &[three]);
    // A relation of bare `Type`, `less(a, b)`, is not known.
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let sort = f.b.sort();
    let relation = f.b.pi(&[x], sort);
    let less = f.b.var(0);
    let one_more = f.b.u64_lit(1);
    let stuck = f.b.app(less, &[one_more]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(open_class(&cx, &[family], applied), Class4::One);
    assert_eq!(open_class(&cx, &[relation], stuck), Class4::Unknown);
}

#[test]
fn a_bare_type_variable_is_unknown_and_counts_as_one() {
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.var(0);
    let region = Region::new();
    let cx = b.take_cx(&region);
    let class = open_class(&cx, &[sort], t);
    assert_eq!(class, Class4::Unknown);
    assert_eq!(class.counts_as(), Class::One);
}

#[test]
fn a_variable_whose_type_is_not_known_here_is_unknown() {
    let mut b = Builder::new();
    let t = b.var(0);
    let region = Region::new();
    let cx = b.take_cx(&region);
    let value = ok(eval(
        &cx,
        &Env::empty().push(&region, Value::var(Lvl(0))),
        t,
    ));
    let lookup = |_: Lvl| None;
    let locals = Locals::Lookup(Lvl(1), &lookup);
    assert_eq!(ok(class_of(&cx, locals, &value)), Class4::Unknown);
}

// ---- a declared former ------------------------------------------------------------

#[test]
fn a_declared_former_has_the_class_of_its_result_sort() {
    let mut f = Fixture::new();
    let item = f.b.sort();
    let t = f.b.erased("T", item);
    let many = f.b.sort_of(SortClass::Many);
    let boxed_ty = f.b.pi(&[t], many);
    let boxed = f.b.declare("Box", boxed_ty);
    let head = f.b.global(boxed);
    let applied = f.b.app(head, &[f.heap_ty]);
    let sort = f.b.sort();
    let bare = f.b.declare("Bare", sort);
    let bare_ty = f.b.global(bare);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, applied), Class4::Many);
    assert_eq!(closed_class(&cx, bare_ty), Class4::Unknown);
}

#[test]
fn a_declared_type_constant_has_the_class_its_sort_says() {
    let f = Fixture::new();
    let (u64, heap_ty, region_ty) = (f.u64, f.heap_ty, f.region);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, u64), Class4::Many);
    assert_eq!(closed_class(&cx, heap_ty), Class4::One);
    assert_eq!(closed_class(&cx, region_ty), Class4::Zero);
}

// ---- what does not reduce --------------------------------------------------------

#[test]
fn a_definition_that_returns_a_type_has_the_class_of_what_it_returns() {
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let word = f.b.define("Word", sort, f.u64);
    let word_ty = f.b.global(word);
    assert_eq!(f.class(word_ty), Class4::Many);
}

/// The type under variables of the given types, with those types evaluated.
fn open_value<'r>(cx: &Cx<'r>, types: &[TermId], ty: TermId) -> (Vec<Value<'r>>, Value<'r>) {
    let mut env = Env::empty();
    let mut values = Vec::new();
    for (level, &written) in types.iter().enumerate() {
        values.push(ok(eval(cx, &env, written)));
        env = env.push(
            cx.region(),
            Value::var(Lvl(u32::try_from(level).unwrap_or(u32::MAX))),
        );
    }
    let value = ok(eval(cx, &env, ty));
    (values, value)
}

/// `Bool` with `yes` and `no`, and under `flag: Bool` the type `match flag
/// { yes => on_yes, no => on_no }`.
fn stuck_match(f: &mut Fixture, on_yes: TermId, on_no: TermId) -> (TermId, TermId) {
    let bool_ty = f.b.declare_type("Bool", &[], &[]);
    let yes = f.b.declare_ctor(bool_ty, "yes", &[], &[]);
    let no = f.b.declare_ctor(bool_ty, "no", &[], &[]);
    let flag_ty = f.b.type_con(bool_ty);
    let scrutinee = f.b.var(0);
    let motive = f.b.sort();
    let stuck =
        f.b.match_on(scrutinee, bool_ty, motive, &[(yes, on_yes), (no, on_no)]);
    (flag_ty, stuck)
}

#[test]
fn a_definition_that_does_not_unfold_has_the_class_of_its_declared_sort() {
    // Rule 2 of `lang.md` 1.3: declared `Type` it counts as `1`, which is
    // not known; a marked sort says the class, or what it counts as.
    let mut f = Fixture::new();
    let mut declared = Vec::new();
    for (name, sort) in [
        ("Any", SortClass::Any),
        ("Fact", SortClass::Zero),
        ("Word", SortClass::Many),
        ("Owned", SortClass::One),
        ("Token", SortClass::Tracked),
    ] {
        let sort = f.b.sort_of(sort);
        let hidden =
            f.b.declare_global(name, sort, Some(f.u64), Unfold::Opaque, GlobalKind::Def);
        declared.push(f.b.global(hidden));
    }
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    let classes: Vec<Class4> = declared.iter().map(|ty| closed_class(&cx, *ty)).collect();
    assert_eq!(
        classes,
        [
            Class4::Unknown,
            Class4::Zero,
            Class4::Many,
            Class4::One,
            Class4::Tracked
        ]
    );
    // What a sort says a class counts as is not known.
    let known: Vec<Class> = declared
        .iter()
        .map(|ty| {
            let value = ok(eval(&cx, &Env::empty(), *ty));
            ok(known_class_of(&cx, Locals::closed(), &value))
        })
        .collect();
    assert_eq!(
        known,
        [
            Class::Zero,
            Class::Zero,
            Class::Many,
            Class::Zero,
            Class::Zero
        ]
    );
}

#[test]
fn a_call_that_unfolds_to_a_stuck_match_has_the_class_of_its_declared_sort() {
    // `TurnOf = function (flag: Bool) -> tracked Type { match flag { yes =>
    // Fact, no => Heap } }`: the call counts as `tracked`, and the rule of
    // the call comes before the rule of the `match`, whose branches differ.
    let mut f = Fixture::new();
    let fact = f.fact();
    let tracked = f.b.sort_of(SortClass::Tracked);
    let token_id = f.b.declare("Token", tracked);
    let token = f.b.global(token_id);
    let (flag_ty, stuck) = stuck_match(&mut f, fact, token);
    let flag = f.b.binder(Mark::Erased, "flag", flag_ty);
    let body = f.b.lam(&[flag], stuck);
    let tracked = f.b.sort_of(SortClass::Tracked);
    let flag = f.b.binder(Mark::Erased, "flag", flag_ty);
    let former_ty = f.b.pi(&[flag], tracked);
    let former = f.b.define("TurnOf", former_ty, body);
    let head = f.b.global(former);
    let arg = f.b.var(0);
    let call = f.b.app(head, &[arg]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(open_class(&cx, &[flag_ty], call), Class4::Tracked);
    assert_eq!(open_class(&cx, &[flag_ty], stuck), Class4::Unknown);
    let (types, value) = open_value(&cx, &[flag_ty], call);
    assert_eq!(
        ok(known_class_of(&cx, Locals::Types(&types), &value)),
        Class::Zero
    );
    assert!(
        ok(misfit(
            &cx,
            Locals::Types(&types),
            &value,
            SortClass::Tracked
        ))
        .is_none()
    );
    // The call is refused whole where its declared sort does not fit.
    let refused = ok(misfit(&cx, Locals::Types(&types), &value, SortClass::Zero));
    assert!(refused.is_some_and(|found| found.term.is_none() && found.class == Class4::Tracked));
}

#[test]
fn a_stuck_match_has_the_class_its_branches_share() {
    let mut f = Fixture::new();
    let word = f.u64;
    let (flag_ty, same) = stuck_match(&mut f, word, word);
    let region = Region::new();
    let cx = f.b.take_cx(&region);
    assert_eq!(open_class(&cx, &[flag_ty], same), Class4::Many);
    let mut f = Fixture::new();
    let fact = f.fact();
    let other = f.fact();
    let (flag_ty, facts) = stuck_match(&mut f, fact, other);
    let region = Region::new();
    let cx = f.b.take_cx(&region);
    assert_eq!(open_class(&cx, &[flag_ty], facts), Class4::Zero);
    // Where the branches differ the class is not known, and counts as `1`.
    let mut f = Fixture::new();
    let (word, heap) = (f.u64, f.heap_ty);
    let (flag_ty, differ) = stuck_match(&mut f, word, heap);
    let region = Region::new();
    let cx = f.b.take_cx(&region);
    assert_eq!(open_class(&cx, &[flag_ty], differ), Class4::Unknown);
    let (types, value) = open_value(&cx, &[flag_ty], differ);
    assert_eq!(
        ok(known_class_of(&cx, Locals::Types(&types), &value)),
        Class::Zero
    );
}

#[test]
fn a_stuck_match_belongs_to_a_sort_when_each_branch_does() {
    // `match flag { yes => Lt(1, 2), no => Heap }` where `0 Type` is
    // expected: the branch `no` is what the sort does not hold.
    let mut f = Fixture::new();
    let fact = f.fact();
    let heap = f.heap_ty;
    let (flag_ty, stuck) = stuck_match(&mut f, fact, heap);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    let (types, value) = open_value(&cx, &[flag_ty], stuck);
    let found = ok(misfit(&cx, Locals::Types(&types), &value, SortClass::Zero));
    let found = found.expect("a branch of class `1` is no member of `0 Type`");
    assert_eq!(found.class, Class4::One);
    assert_eq!(found.term, Some(heap));
    // `1 Type` holds neither: the first branch is a fact.
    let found = ok(misfit(&cx, Locals::Types(&types), &value, SortClass::One));
    assert_eq!(found.map(|found| found.term), Some(Some(fact)));
    assert!(ok(misfit(&cx, Locals::Types(&types), &value, SortClass::Any)).is_none());
}

#[test]
fn a_projection_to_a_field_of_bare_type_is_one() {
    // Under `pair: (A: Type, B: * Type)`: `pair.A` is stuck.
    let mut f = Fixture::new();
    let any = f.b.sort();
    let a = f.b.erased("A", any);
    let many = f.b.sort_of(SortClass::Many);
    let second = f.b.erased("B", many);
    let pair_ty = f.b.tuple_ty(&[a, second]);
    let pair = f.b.var(0);
    let field = f.b.proj(pair, 0, "A");
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(open_class(&cx, &[pair_ty], field), Class4::One);
}

#[test]
fn a_stuck_loop_or_a_decided_hole_is_one() {
    let mut f = Fixture::new();
    let fact = f.fact();
    let hole = f.b.decided(fact);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    let fix = Value::Rigid(Head::Fix(FixId::new(0), Env::empty()), Spine::new());
    assert_eq!(ok(class_of(&cx, Locals::closed(), &fix)), Class4::One);
    let decided = ok(eval(&cx, &Env::empty(), hole));
    assert!(matches!(decided, Value::Rigid(Head::Decided(_), _)));
    assert_eq!(ok(class_of(&cx, Locals::closed(), &decided)), Class4::One);
}

// ---- what the checker knows by name ----------------------------------------------------

#[test]
fn a_string_is_many() {
    let mut f = Fixture::new();
    let ty = f.b.global(f.str_type);
    assert_eq!(f.class(ty), Class4::Many);
}

// ---- a class on `Type` -----------------------------------------------------------------

#[test]
fn a_member_of_a_classed_sort_is_decided_by_its_class() {
    let mut f = Fixture::new();
    let option = option(&mut f.b);
    let head = f.b.type_con(option);
    let of_u64 = f.b.app(head, &[f.u64]);
    let head = f.b.type_con(option);
    let of_heap = f.b.app(head, &[f.heap_ty]);
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    let of_u64 = closed_class(&cx, of_u64);
    let of_heap = closed_class(&cx, of_heap);
    // `Option(u64)` has type `Type` and is a member of `* Type`.
    assert!(fits(of_u64, SortClass::Many));
    assert!(fits(of_u64, SortClass::One));
    assert!(!fits(of_heap, SortClass::Many));
    assert!(fits(of_heap, SortClass::One));
    assert!(!fits(of_heap, SortClass::Zero));
}

#[test]
fn a_type_nested_past_the_limit_is_an_error_and_not_a_crash() {
    let text = lus_testkit::with_big_stack(|| {
        let mut b = Builder::new();
        let many = b.sort_of(SortClass::Many);
        let base = b.declare("u64", many);
        let mut ty = b.global(base);
        for _ in 0..(lus_core::error::MAX_DEPTH + 10) {
            let x = b.binder(Mark::Many, "x", ty);
            ty = b.tuple_ty(&[x]);
        }
        let region = Region::new();
        let cx = b.take_cx(&region);
        let value = ok(eval(&cx, &Env::empty(), ty));
        class_of(&cx, Locals::closed(), &value).err()
    });
    assert_eq!(text, Some(CoreError::TooDeep));
}

// ---- the cache of formulas ---------------------------------------------------------

/// `type A { a(x: <ty>); }`, and the type `A`.
fn holder(b: &mut Builder, ty: TermId) -> (TypeConId, TermId) {
    let holder = b.declare_type("A", &[], &[]);
    let x = b.binder(Mark::Many, "x", ty);
    b.declare_ctor(holder, "a", &[x], &[]);
    (holder, b.type_con(holder))
}

#[test]
fn a_body_given_later_changes_the_class_of_a_former_that_names_it() {
    // `F: Type` is declared ahead of its body, and `A` holds an `F`. Once
    // `F = u64`, `A` is `*`.
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let later =
        f.b.declare_global("F", sort, None, Unfold::Transparent, GlobalKind::Def);
    let later_ty = f.b.global(later);
    let (holder, ty) = holder(&mut f.b, later_ty);
    let body = f.u64;
    let mut b = f.b;
    let region = Region::new();
    let mut cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, ty), Class4::One);
    // A global waiting for its body may change: nothing is kept.
    assert_eq!(cx.signature().class_formula(holder), None);
    ok(cx.signature_mut().set_global_body(later, body));
    assert_eq!(closed_class(&cx, ty), Class4::Many);
    assert_eq!(
        cx.signature().class_formula(holder),
        Some(&ClassFormula::Constant(Class::Many))
    );
}

#[test]
fn a_body_given_to_a_global_forgets_a_kept_formula() {
    // `F: Type` is an axiom, so the formula of `A` is kept; a body set on
    // `F` all the same still reaches `A`.
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let later = f.b.declare("F", sort);
    let later_ty = f.b.global(later);
    let (holder, ty) = holder(&mut f.b, later_ty);
    let body = f.u64;
    let mut b = f.b;
    let region = Region::new();
    let mut cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, ty), Class4::One);
    assert_eq!(
        cx.signature().class_formula(holder),
        Some(&ClassFormula::Constant(Class::One))
    );
    ok(cx.signature_mut().set_global_body(later, body));
    assert_eq!(cx.signature().class_formula(holder), None);
    assert_eq!(closed_class(&cx, ty), Class4::Many);
}

#[test]
fn a_new_type_of_a_global_changes_the_class_of_a_former_that_names_it() {
    // `G: Type` becomes `G: * Type`.
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let later = f.b.declare("G", sort);
    let later_ty = f.b.global(later);
    let (holder, ty) = holder(&mut f.b, later_ty);
    let many = f.b.sort_of(SortClass::Many);
    let mut b = f.b;
    let region = Region::new();
    let mut cx = b.take_cx(&region);
    assert_eq!(closed_class(&cx, ty), Class4::One);
    assert!(cx.signature().class_formula(holder).is_some());
    ok(cx.signature_mut().set_global_ty(later, many));
    assert_eq!(cx.signature().class_formula(holder), None);
    assert_eq!(closed_class(&cx, ty), Class4::Many);
}

#[test]
fn a_field_of_an_unsolved_type_is_not_kept() {
    // `A` holds a value of a type the elaborator has not found yet. Once it
    // is found, `A` has its class.
    let mut b = Builder::new();
    let many = b.sort_of(SortClass::Many);
    let word = b.declare("u64", many);
    let word_ty = b.global(word);
    let unknown = b.meta(0);
    let (holder, ty) = holder(&mut b, unknown);
    let region = Region::new();
    let mut cx = b.take_cx(&region);
    let sort = Value::Sort(LevelId::new(0), SortClass::Any);
    let meta = cx
        .metas_mut()
        .fresh(sort, MetaMode::Erased, Origin::CHECKER);
    assert_eq!(meta.index(), 0);
    assert_eq!(closed_class(&cx, ty), Class4::One);
    assert_eq!(cx.signature().class_formula(holder), None);
    let solution = ok(eval(&cx, &Env::empty(), word_ty));
    ok(lus_core::meta::solve_with_value(&mut cx, meta, solution));
    assert_eq!(closed_class(&cx, ty), Class4::Many);
}

// ---- the fourth class ----------------------------------------------------------

/// The four types of the fixture of tokens, one of each class, in the order
/// `*`, `1`, `tracked`, `0`.
fn one_of_each(t: &Tokens) -> [(TermId, Class); 4] {
    [
        (t.u64_ty, Class::Many),
        (t.thread_ty, Class::One),
        (t.heap_ty, Class::Tracked),
        (t.fact_ty, Class::Zero),
    ]
}

#[test]
fn a_declared_type_of_each_sort_has_the_class_of_that_sort() {
    let mut t = Tokens::new();
    let types = one_of_each(&t);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    for (ty, class) in types {
        assert_eq!(closed_class(&cx, ty), Class4::from(class));
    }
}

/// The two answers of `lang.md` 1.1, on a record of two fields, for every
/// pair of classes: it is used once when a field is, and in the program when
/// a field is.
#[test]
fn a_record_has_the_class_its_fields_give_answer_by_answer() {
    let mut t = Tokens::new();
    let types = one_of_each(&t);
    let mut records = Vec::new();
    for (left, left_class) in types {
        for (right, right_class) in types {
            let record = t.b.declare_type("Record", &[], &[]);
            let first = t.b.written(Written::None, "first", left);
            let second = t.b.written(Written::None, "second", right);
            t.b.declare_ctor(record, "record", &[first, second], &[]);
            let ty = t.b.type_con(record);
            records.push((ty, left_class, right_class));
        }
    }
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    for (ty, left, right) in records {
        let expected = Class::of(
            left.in_program() || right.in_program(),
            left.used_once() || right.used_once(),
        );
        assert_eq!(
            closed_class(&cx, ty),
            Class4::from(expected),
            "{left:?} and {right:?}"
        );
    }
}

#[test]
fn one_constructor_over_tokens_and_facts_is_tracked() {
    let mut t = Tokens::new();
    let (holds, entry) = (t.holds_ty, t.entry_ty);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(closed_class(&cx, holds), Class4::Tracked);
    // Bytes beside the token: three words and the tokens of a buffer are `1`.
    assert_eq!(closed_class(&cx, entry), Class4::One);
}

/// The tag rule of `lang.md` 2.4: `Option` of a token is used once and tells
/// its two constructors apart by a tag, so it is in the program.
#[test]
fn a_token_under_two_constructors_needs_a_tag_and_is_one() {
    let mut t = Tokens::new();
    let expected = [Class4::Many, Class4::One, Class4::One, Class4::Zero];
    let types = one_of_each(&t);
    let options: Vec<TermId> = types.iter().map(|(ty, _)| t.option_of(*ty)).collect();
    let option = t.option;
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    for (ty, expected) in options.iter().zip(expected) {
        assert_eq!(closed_class(&cx, *ty), expected);
    }
    // What the fields give waits on the argument; the tag is read where the
    // former is applied.
    assert_eq!(ok(formula(&cx, option)), ClassFormula::Param(0));
}

/// `Slot = type (n: Nat) { Free(heap: Heap): Self(zero), Held(k: Nat, heap:
/// Heap): Self(succ(k)) }`, or with `Held` giving `Self(k)` when `apart` is
/// not set.
fn slot(t: &mut Tokens, apart: bool) -> TermId {
    let nat = t.b.declare_type("Nat", &[], &[]);
    let nat_ty = t.b.type_con(nat);
    let zero = t.b.declare_ctor(nat, "Zero", &[], &[]);
    let pred = t.b.written(Written::None, "pred", nat_ty);
    let succ = t.b.declare_ctor(nat, "Succ", &[pred], &[]);
    let n = t.b.erased("n", nat_ty);
    let slot = t.b.declare_type("Slot", &[], &[n]);
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let free_at = t.b.ctor(zero);
    t.b.declare_ctor(slot, "Free", &[heap], &[free_at]);
    let k = t.b.erased("k", nat_ty);
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    // The result stands under [k, heap]: `k` is index 1.
    let k_var = t.b.var(1);
    let held_at = match apart {
        true => {
            let head = t.b.ctor(succ);
            t.b.app(head, &[k_var])
        }
        false => k_var,
    };
    t.b.declare_ctor(slot, "Held", &[k, heap], &[held_at]);
    let head = t.b.type_con(slot);
    let at = t.b.ctor(zero);
    t.b.app(head, &[at])
}

#[test]
fn two_constructors_that_an_index_tells_apart_need_no_tag() {
    let mut t = Tokens::new();
    let ty = slot(&mut t, true);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(closed_class(&cx, ty), Class4::Tracked);
}

#[test]
fn two_constructors_whose_results_may_unify_need_a_tag() {
    let mut t = Tokens::new();
    let ty = slot(&mut t, false);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(closed_class(&cx, ty), Class4::One);
}

/// `Pair = type (i: Nat, j: Nat)` with two constructors over a `Heap`:
/// `Same(x: Nat, heap: Heap): Self(x, x)`, and `Apart(y: Nat, heap: Heap):
/// Self(zero, succ(y))`, or `Self(f(y), succ(zero))` with `f` declared when
/// `stuck` is set; then `Same` gives `Self(succ(x), zero)`. Applied to two
/// variables.
fn pair(t: &mut Tokens, stuck: bool) -> (TermId, TermId) {
    let nat = t.b.declare_type("Nat", &[], &[]);
    let nat_ty = t.b.type_con(nat);
    let zero = t.b.declare_ctor(nat, "Zero", &[], &[]);
    let pred = t.b.written(Written::None, "pred", nat_ty);
    let succ = t.b.declare_ctor(nat, "Succ", &[pred], &[]);
    let n = t.b.written(Written::None, "n", nat_ty);
    let f_ty = t.b.pi(&[n], nat_ty);
    let f = t.b.declare("f", f_ty);
    let i = t.b.erased("i", nat_ty);
    let j = t.b.erased("j", nat_ty);
    let pair = t.b.declare_type("Pair", &[], &[i, j]);
    // Each result stands under [field, heap]: the field is index 1.
    let x = t.b.erased("x", nat_ty);
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let (left, right) = match stuck {
        false => (t.b.var(1), t.b.var(1)),
        true => {
            let head = t.b.ctor(succ);
            let field = t.b.var(1);
            (t.b.app(head, &[field]), t.b.ctor(zero))
        }
    };
    t.b.declare_ctor(pair, "Same", &[x, heap], &[left, right]);
    let y = t.b.erased("y", nat_ty);
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let (left, right) = match stuck {
        false => {
            let head = t.b.ctor(succ);
            let field = t.b.var(1);
            (t.b.ctor(zero), t.b.app(head, &[field]))
        }
        true => {
            let head = t.b.global(f);
            let field = t.b.var(1);
            let first = t.b.ctor(zero);
            let succ_head = t.b.ctor(succ);
            (t.b.app(head, &[field]), t.b.app(succ_head, &[first]))
        }
    };
    t.b.declare_ctor(pair, "Apart", &[y, heap], &[left, right]);
    let head = t.b.type_con(pair);
    let (a, b) = (t.b.var(1), t.b.var(0));
    (t.b.app(head, &[a, b]), nat_ty)
}

/// The tag of `lang.md` 3.3 asks as 2.6 does: `x` is solved as `zero`, and
/// `zero` against `succ(y)` is two constructors that differ.
#[test]
fn a_variable_solved_by_one_index_tells_two_constructors_apart_at_the_next() {
    let mut t = Tokens::new();
    let (ty, nat) = pair(&mut t, false);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(open_class(&cx, &[nat, nat], ty), Class4::Tracked);
}

/// `f(y)` against `succ(x)` fits no rule of 2.6, so the unification stops
/// there and the two may unify: the index after it is not read.
#[test]
fn an_equation_no_rule_fits_stops_before_an_index_that_differs() {
    let mut t = Tokens::new();
    let (ty, nat) = pair(&mut t, true);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(open_class(&cx, &[nat, nat], ty), Class4::One);
}

#[test]
fn a_tuple_type_has_the_class_its_fields_give_and_needs_no_tag() {
    let mut t = Tokens::new();
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let fact = t.b.written(Written::None, "fact", t.fact_ty);
    let tokens = t.b.tuple_ty(&[heap, fact]);
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let at = t.b.written(Written::None, "at", t.u64_ty);
    let mixed = t.b.tuple_ty(&[heap, at]);
    let at = t.b.written(Written::None, "at", t.u64_ty);
    let stated = t.b.tuple_ty_of(&[at], Some(Class::Tracked));
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(closed_class(&cx, tokens), Class4::Tracked);
    assert_eq!(closed_class(&cx, mixed), Class4::One);
    assert_eq!(closed_class(&cx, stated), Class4::Tracked);
}

#[test]
fn a_type_former_declared_tracked_is_tracked_whatever_its_fields() {
    let mut t = Tokens::new();
    let token = t.b.declare_type_of("Token", &[], &[], Some(Class::Tracked));
    let at = t.b.written(Written::None, "at", t.u64_ty);
    t.b.declare_ctor(token, "token", &[at], &[]);
    let ty = t.b.type_con(token);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(closed_class(&cx, ty), Class4::Tracked);
}

/// The three kinds of function type (`lang.md` 1.2 and 2.5): a tracked one
/// and an erased one are of class `0`, and one that runs is `*`.
#[test]
fn a_function_type_is_zero_when_it_is_erased_or_tracked_and_many_when_it_runs() {
    let mut t = Tokens::new();
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let tracked = t.b.tracked_pi(&[heap], t.heap_ty);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let lemma = t.b.pi(&[x], t.fact_ty);
    // A binder declared `tracked` makes a function with a fact for a result
    // run: it takes a token.
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let takes = t.b.pi(&[heap], t.fact_ty);
    let owned = t.b.tracked("owned", t.u64_ty);
    let marked = t.b.pi(&[owned], t.fact_ty);
    // Written `0`, the binder only mentions the token.
    let shadow = t.b.written(Written::Ghost, "heap", t.heap_ty);
    let mentions = t.b.pi(&[shadow], t.fact_ty);
    // A function that gives a token runs.
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let gives = t.b.pi(&[x], t.heap_ty);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(closed_class(&cx, tracked), Class4::Zero);
    assert_eq!(closed_class(&cx, lemma), Class4::Zero);
    assert_eq!(closed_class(&cx, takes), Class4::Many);
    assert_eq!(closed_class(&cx, marked), Class4::Many);
    assert_eq!(closed_class(&cx, mentions), Class4::Zero);
    assert_eq!(closed_class(&cx, gives), Class4::Many);
}

/// "Declared of class `1` or `tracked`" is a class that is known
/// (`lang.md` 1.2): a binder whose type is a variable is not declared used
/// once, whatever the sort of the variable, so a lemma generic in `T` is
/// erased.
#[test]
fn a_binder_of_a_class_that_is_not_known_does_not_make_a_function_run() {
    for sort in [SortClass::Any, SortClass::One, SortClass::Tracked] {
        let mut t = Tokens::new();
        // function (T: <sort>, a: T, made: Option(T)) -> Fact
        let sort_ty = t.b.sort_of(sort);
        let param = t.b.erased("T", sort_ty);
        let t_var = t.b.var(0);
        let a = t.b.written(Written::None, "a", t_var);
        let t_var = t.b.var(1);
        let option = t.option_of(t_var);
        let made = t.b.written(Written::None, "made", option);
        let generic = t.b.pi(&[param, a, made], t.fact_ty);
        assert_eq!(
            {
                let region = Region::new();
                let cx = t.b.take_cx(&region);
                closed_class(&cx, generic)
            },
            Class4::Zero,
            "{sort:?}"
        );
    }
    // A type that holds a token beside the variable is known to be used
    // once: function (T: Type, both: (first: T, heap: Heap)) -> Fact.
    let mut t = Tokens::new();
    let sort_ty = t.b.sort();
    let param = t.b.erased("T", sort_ty);
    let t_var = t.b.var(0);
    let first = t.b.written(Written::None, "first", t_var);
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let pair = t.b.tuple_ty(&[first, heap]);
    let both = t.b.written(Written::None, "both", pair);
    let takes = t.b.pi(&[param, both], t.fact_ty);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(closed_class(&cx, takes), Class4::Many);
}

/// A binder declared `1` makes a function with a fact for a result run
/// (`lang.md` 1.2).
#[test]
fn a_binder_declared_one_makes_a_function_run() {
    let mut t = Tokens::new();
    let thread = t.b.written(Written::None, "thread", t.thread_ty);
    let takes = t.b.pi(&[thread], t.fact_ty);
    let once = t.b.written(Written::Once, "n", t.u64_ty);
    let marked = t.b.pi(&[once], t.fact_ty);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(closed_class(&cx, takes), Class4::Many);
    assert_eq!(closed_class(&cx, marked), Class4::Many);
}

/// `Taker = type (R: Type) { taker(f: function (x: R) -> Fact) }`: the field
/// is a function that runs at an argument used once.
#[test]
fn a_function_field_runs_where_its_binder_is_used_once() {
    let mut t = Tokens::new();
    let sort = t.b.sort();
    let r = t.b.erased("R", sort);
    let taker = t.b.declare_type("Taker", &[r], &[]);
    let r_var = t.b.var(0);
    let x = t.b.written(Written::None, "x", r_var);
    let function = t.b.pi(&[x], t.fact_ty);
    let field = t.b.written(Written::None, "f", function);
    t.b.declare_ctor(taker, "taker", &[field], &[]);
    let types = one_of_each(&t);
    let applied: Vec<TermId> = types
        .iter()
        .map(|(ty, _)| {
            let head = t.b.type_con(taker);
            t.b.app(head, &[*ty])
        })
        .collect();
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(
        ok(formula(&cx, taker)),
        ClassFormula::Takes(Box::new(ClassFormula::Param(0)))
    );
    let expected = [Class4::Zero, Class4::Many, Class4::Many, Class4::Zero];
    for (ty, expected) in applied.iter().zip(expected) {
        assert_eq!(closed_class(&cx, *ty), expected);
    }
}

/// At an argument that is a variable the binder is of no known class, so
/// the function is erased there, whatever the sort of the variable.
#[test]
fn a_function_field_at_a_variable_takes_nothing_that_is_known() {
    let mut t = Tokens::new();
    let sort = t.b.sort();
    let r = t.b.erased("R", sort);
    let taker = t.b.declare_type("Taker", &[r], &[]);
    let r_var = t.b.var(0);
    let x = t.b.written(Written::None, "x", r_var);
    let function = t.b.pi(&[x], t.fact_ty);
    let field = t.b.written(Written::None, "f", function);
    t.b.declare_ctor(taker, "taker", &[field], &[]);
    let head = t.b.type_con(taker);
    let variable = t.b.var(0);
    let applied = t.b.app(head, &[variable]);
    let tracked = t.b.sort_of(SortClass::Tracked);
    let one = t.b.sort_of(SortClass::One);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(open_class(&cx, &[tracked], applied), Class4::Zero);
    assert_eq!(open_class(&cx, &[one], applied), Class4::Zero);
}

#[test]
fn a_variable_of_a_tracked_sort_counts_as_tracked() {
    let mut t = Tokens::new();
    let sort = t.b.sort_of(SortClass::Tracked);
    let ty = t.b.var(0);
    // F: function (x: u64) -> tracked Type, applied.
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ends = t.b.sort_of(SortClass::Tracked);
    let family = t.b.pi(&[x], ends);
    let head = t.b.var(0);
    let one = t.b.u64_lit(1);
    let applied = t.b.app(head, &[one]);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(open_class(&cx, &[sort], ty), Class4::Tracked);
    assert_eq!(open_class(&cx, &[family], applied), Class4::Tracked);
}

#[test]
fn a_parameter_of_a_tracked_sort_waits_on_its_argument() {
    // `tracked Type` holds the types of class `tracked` and of class `0`, so
    // `type Cell(T: tracked Type) { cell(value: T) }` is the class of `T`.
    let mut t = Tokens::new();
    let sort = t.b.sort_of(SortClass::Tracked);
    let param = t.b.erased("T", sort);
    let cell = t.b.declare_type("Cell", &[param], &[]);
    let t_var = t.b.var(0);
    let value = t.b.written(Written::None, "value", t_var);
    t.b.declare_ctor(cell, "cell", &[value], &[]);
    let head = t.b.type_con(cell);
    let of_heap = t.b.app(head, &[t.heap_ty]);
    let head = t.b.type_con(cell);
    let of_fact = t.b.app(head, &[t.fact_ty]);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    assert_eq!(ok(formula(&cx, cell)), ClassFormula::Param(0));
    assert_eq!(closed_class(&cx, of_heap), Class4::Tracked);
    assert_eq!(closed_class(&cx, of_fact), Class4::Zero);
}

#[test]
fn a_tracked_sort_holds_tokens_and_facts_and_nothing_in_the_program() {
    let mut t = Tokens::new();
    let types = one_of_each(&t);
    let option = t.option_of(t.heap_ty);
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    let fitting = [false, false, true, true];
    for ((ty, _), fitting) in types.iter().zip(fitting) {
        assert_eq!(fits(closed_class(&cx, *ty), SortClass::Tracked), fitting);
    }
    // The tag of `Option(Heap)` is in the program.
    assert!(!fits(closed_class(&cx, option), SortClass::Tracked));
    assert!(fits(closed_class(&cx, option), SortClass::One));
}

/// A `0 type` states the class of a binder with nothing written. A value
/// held `tracked` reads it by its fields (`lang.md` 2.4), at every depth.
#[test]
fn a_zero_type_is_what_its_fields_give_to_a_value_held_tracked() {
    let mut t = Tokens::new();
    let types = one_of_each(&t);
    let lists: Vec<TermId> = types.iter().map(|(ty, _)| t.list_of(*ty)).collect();
    let tokens = t.list_of(t.heap_ty);
    let nested = t.option_of(tokens);
    let list = t.list;
    let region = Region::new();
    let cx = t.b.take_cx(&region);
    let held = |ty: TermId| {
        let value = ok(eval(&cx, &Env::empty(), ty));
        ok(class_held_tracked(&cx, Locals::closed(), &value))
    };
    // `Nil` and `Cons` are told apart by a tag, so a list of tokens is `1`.
    let expected = [Class4::Many, Class4::One, Class4::One, Class4::Zero];
    for (ty, expected) in lists.iter().zip(expected) {
        assert_eq!(closed_class(&cx, *ty), Class4::Zero);
        assert_eq!(held(*ty), expected);
    }
    assert_eq!(closed_class(&cx, nested), Class4::Zero);
    assert_eq!(held(nested), Class4::One);
    // The two readings are kept apart.
    assert_eq!(cx.signature().class_formula(list), None);
    assert_eq!(
        cx.signature().held_formula(list),
        Some(&ClassFormula::Param(0))
    );
}

// ---- a projection ------------------------------------------------------------

/// `Keeper = * type { keeper(State: tracked Type, Plain: Type, size: u64) }`,
/// and its type.
fn keeper(f: &mut Fixture) -> TermId {
    let keeper = f.b.declare_type_of("Keeper", &[], &[], Some(Class::Many));
    let tracked = f.b.sort_of(SortClass::Tracked);
    let state = f.b.erased("State", tracked);
    let any = f.b.sort();
    let plain = f.b.erased("Plain", any);
    let size = f.b.binder(Mark::Many, "size", f.u64);
    f.b.declare_ctor(keeper, "keeper", &[state, plain, size], &[]);
    f.b.type_con(keeper)
}

#[test]
fn a_projection_to_a_field_of_a_marked_sort_has_the_class_the_sort_says() {
    // Under `K: Keeper`, `K.State` counts as `tracked`: the field is of
    // `tracked Type` (rule 2 of `lang.md` 1.3).
    let mut f = Fixture::new();
    let keeper = keeper(&mut f);
    let key = f.b.var(0);
    let state = f.b.proj(key, 0, "State");
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(open_class(&cx, &[keeper], state), Class4::Tracked);
}

#[test]
fn a_projection_to_a_field_of_bare_type_counts_as_one() {
    let mut f = Fixture::new();
    let keeper = keeper(&mut f);
    let key = f.b.var(0);
    let plain = f.b.proj(key, 1, "Plain");
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    assert_eq!(open_class(&cx, &[keeper], plain), Class4::One);
}

#[test]
fn the_class_a_projection_counts_as_is_not_known() {
    // The sort of the field says what the class counts as, and not what it
    // is: an instance may have another, so nothing is known of it.
    let mut f = Fixture::new();
    let keeper = keeper(&mut f);
    let key = f.b.var(0);
    let state = f.b.proj(key, 0, "State");
    let mut b = f.b;
    let region = Region::new();
    let cx = b.take_cx(&region);
    let of_key = ok(eval(&cx, &Env::empty(), keeper));
    let env = Env::empty().push(&region, Value::var(Lvl(0)));
    let value = ok(eval(&cx, &env, state));
    let types = [of_key];
    assert_eq!(
        ok(known_class_of(&cx, Locals::Types(&types), &value)),
        Class::Zero
    );
}
