//! The class of a type (`lang.md` 1.1), on types built by hand with
//! `lus_core::testing`: one test for each rule, and the fixed point of the
//! structural class over recursive and mutually recursive formers.

use lus_core::class::{Class4, ClassFormula, Locals, class_of, fits, formula, structural};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Class, GlobalId, Lvl, Mark, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{PiClass, SortClass, Unfold, Written};
use lus_core::testing::Builder;
use lus_core::value::{Env, Value};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The declarations every test reads: `u64: * Type`, `Heap: 1 Type`,
/// `Region: 0 Type` with its values `heap` and `static`, `Lt: function (a:
/// u64, b: u64) -> 0 Type`, and `Ptr: function (T: 1 Type, id: Region) -> 1
/// Type` and `Str: * Type`, which the checker knows by name.
struct Fixture {
    b: Builder,
    u64: TermId,
    heap_ty: TermId,
    region: TermId,
    heap: GlobalId,
    static_region: GlobalId,
    lt: GlobalId,
    ptr: GlobalId,
    str_type: GlobalId,
}

impl Fixture {
    fn new() -> Fixture {
        let mut b = Builder::new();
        let many = b.sort_of(SortClass::Many);
        let u64_id = b.declare_global("u64", many, None, Unfold::Transparent, GlobalKind::Extern);
        let u64 = b.global(u64_id);
        let one = b.sort_of(SortClass::One);
        let heap_id = b.axiom("Heap", one);
        let heap_ty = b.global(heap_id);
        let zero = b.sort_of(SortClass::Zero);
        let region_id = b.axiom("Region", zero);
        let region = b.global(region_id);
        let heap = b.axiom("heap", region);
        let static_region = b.axiom("static", region);
        let a = b.binder(Mark::Many, "a", u64);
        let second = b.binder(Mark::Many, "b", u64);
        let proof = b.sort_of(SortClass::Zero);
        let lt_ty = b.pi(&[a, second], proof);
        let lt = b.axiom("Lt", lt_ty);
        let item = b.sort_of(SortClass::One);
        let t = b.erased("T", item);
        let id = b.erased("id", region);
        let owned = b.sort_of(SortClass::One);
        let ptr_ty = b.pi(&[t, id], owned);
        let ptr = b.declare_global("Ptr", ptr_ty, None, Unfold::Transparent, GlobalKind::Extern);
        let many = b.sort_of(SortClass::Many);
        let str_type = b.declare_global("Str", many, None, Unfold::Transparent, GlobalKind::Extern);
        let builtins = b.signature.builtins_mut();
        builtins.ptr = Some(ptr);
        builtins.static_region = Some(static_region);
        builtins.str_type = Some(str_type);
        Fixture {
            b,
            u64,
            heap_ty,
            region,
            heap,
            static_region,
            lt,
            ptr,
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
        let cx = b.take_cx();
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
        env = env.push(Value::var(Lvl(u32::try_from(level).unwrap_or(u32::MAX))));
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
    ] {
        let mut f = Fixture::new();
        let sort = f.b.sort_of(class);
        assert_eq!(f.class(sort), Class4::Zero);
    }
}

// ---- a function type ---------------------------------------------------------

#[test]
fn a_function_type_to_data_is_many() {
    let mut f = Fixture::new();
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let ty = f.b.pi(&[x], f.u64);
    assert_eq!(f.class(ty), Class4::Many);
}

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
    let cx = b.take_cx();
    assert_eq!(closed_class(&cx, lemma), Class4::Zero);
    assert_eq!(closed_class(&cx, family), Class4::Zero);
}

#[test]
fn a_function_type_written_zero_is_zero_whatever_it_returns() {
    let mut f = Fixture::new();
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let ty = f.b.pi_of(&[x], f.u64, PiClass::Zero);
    assert_eq!(f.class(ty), Class4::Zero);
}

#[test]
fn a_function_type_that_runs_is_many_even_when_it_returns_a_fact() {
    let mut f = Fixture::new();
    let x = f.b.binder(Mark::Many, "x", f.u64);
    let fact = f.fact();
    let ty = f.b.pi_of(&[x], fact, PiClass::Runs);
    assert_eq!(f.class(ty), Class4::Many);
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

// ---- a tuple type --------------------------------------------------------------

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
    let cx = b.take_cx();
    assert_eq!(closed_class(&cx, data), Class4::Many);
    assert_eq!(closed_class(&cx, owned), Class4::One);
    assert_eq!(closed_class(&cx, proof), Class4::Zero);
    assert_eq!(closed_class(&cx, empty), Class4::Zero);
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
    let cx = b.take_cx();
    assert_eq!(closed_class(&cx, ghostly), Class4::Zero);
    assert_eq!(closed_class(&cx, used_once), Class4::One);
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
    let cx = b.take_cx();
    assert_eq!(
        ok(formula(&cx, option)),
        ClassFormula::Max(Class::Zero, vec![0])
    );
    assert_eq!(closed_class(&cx, of_u64), Class4::Many);
    assert_eq!(closed_class(&cx, of_heap), Class4::One);
    assert_eq!(closed_class(&cx, of_fact), Class4::Zero);
    // The formula was computed once and is kept.
    assert_eq!(
        cx.signature().class_formula(option),
        Some(&ClassFormula::Max(Class::Zero, vec![0]))
    );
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
    let cx = b.take_cx();
    assert_eq!(
        ok(structural(&cx, nat)),
        ClassFormula::Constant(Class::Zero)
    );
    let ty = Value::TypeCon(nat, Vec::new().into());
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
        let cx = b.take_cx();
        assert_eq!(
            ok(structural(&cx, list)),
            ClassFormula::Max(Class::Zero, vec![0])
        );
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
    let cx = b.take_cx();
    assert_eq!(
        ok(formula(&cx, vec)),
        ClassFormula::Max(Class::Zero, vec![0])
    );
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
    let cx = b.take_cx();
    // `Forest` holds a `T` only through `Tree`.
    assert_eq!(closed_class(&cx, of_heap), Class4::One);
    assert_eq!(
        cx.signature().class_formula(forest),
        Some(&ClassFormula::Max(Class::Zero, vec![0]))
    );
    assert_eq!(
        cx.signature().class_formula(tree),
        Some(&ClassFormula::Max(Class::Zero, vec![0]))
    );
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
    let cx = b.take_cx();
    assert_eq!(
        ok(formula(&cx, swap)),
        ClassFormula::Max(Class::Zero, vec![0, 1])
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
        (SortClass::Any, Class4::Unknown),
    ] {
        let mut b = Builder::new();
        let sort = b.sort_of(class);
        let t = b.var(0);
        let cx = b.take_cx();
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
    let cx = b.take_cx();
    assert_eq!(open_class(&cx, &[family], applied), Class4::One);
    assert_eq!(open_class(&cx, &[relation], stuck), Class4::Unknown);
}

#[test]
fn a_bare_type_variable_is_unknown_and_counts_as_one() {
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.var(0);
    let cx = b.take_cx();
    let class = open_class(&cx, &[sort], t);
    assert_eq!(class, Class4::Unknown);
    assert_eq!(class.counts_as(), Class::One);
}

#[test]
fn a_variable_whose_type_is_not_known_here_is_unknown() {
    let mut b = Builder::new();
    let t = b.var(0);
    let cx = b.take_cx();
    let value = ok(eval(&cx, &Env::empty().push(Value::var(Lvl(0))), t));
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
    let boxed = f.b.axiom("Box", boxed_ty);
    let head = f.b.global(boxed);
    let applied = f.b.app(head, &[f.heap_ty]);
    let sort = f.b.sort();
    let bare = f.b.axiom("Bare", sort);
    let bare_ty = f.b.global(bare);
    let mut b = f.b;
    let cx = b.take_cx();
    assert_eq!(closed_class(&cx, applied), Class4::Many);
    assert_eq!(closed_class(&cx, bare_ty), Class4::Unknown);
}

#[test]
fn a_declared_type_constant_has_the_class_its_sort_says() {
    let f = Fixture::new();
    let (u64, heap_ty, region) = (f.u64, f.heap_ty, f.region);
    let mut b = f.b;
    let cx = b.take_cx();
    assert_eq!(closed_class(&cx, u64), Class4::Many);
    assert_eq!(closed_class(&cx, heap_ty), Class4::One);
    assert_eq!(closed_class(&cx, region), Class4::Zero);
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

#[test]
fn a_definition_that_does_not_unfold_is_one() {
    let mut f = Fixture::new();
    let sort = f.b.sort();
    let hidden =
        f.b.declare_global("Hidden", sort, Some(f.u64), Unfold::Opaque, GlobalKind::Def);
    let ty = f.b.global(hidden);
    assert_eq!(f.class(ty), Class4::One);
}

#[test]
fn a_stuck_match_or_projection_is_one() {
    // Under `flag: Bool`: `match flag { yes => u64, no => u64 }` is stuck on
    // the variable. Under `pair: (A: * Type, B: * Type)`: `pair.A` is stuck.
    let mut f = Fixture::new();
    let bool_ty = f.b.declare_type("Bool", &[], &[]);
    let yes = f.b.declare_ctor(bool_ty, "yes", &[], &[]);
    let no = f.b.declare_ctor(bool_ty, "no", &[], &[]);
    let flag_ty = f.b.type_con(bool_ty);
    let scrutinee = f.b.var(0);
    let motive = f.b.sort();
    let stuck =
        f.b.match_on(scrutinee, bool_ty, motive, &[(yes, f.u64), (no, f.u64)]);
    let many = f.b.sort_of(SortClass::Many);
    let a = f.b.erased("A", many);
    let many = f.b.sort_of(SortClass::Many);
    let second = f.b.erased("B", many);
    let pair_ty = f.b.tuple_ty(&[a, second]);
    let pair = f.b.var(0);
    let field = f.b.proj(pair, 0, "A");
    let mut b = f.b;
    let cx = b.take_cx();
    assert_eq!(open_class(&cx, &[flag_ty], stuck), Class4::One);
    assert_eq!(open_class(&cx, &[pair_ty], field), Class4::One);
}

// ---- what the checker knows by name ----------------------------------------------------

#[test]
fn a_pointer_into_static_memory_is_many_and_any_other_is_one() {
    let mut f = Fixture::new();
    let head = f.b.global(f.ptr);
    let static_region = f.b.global(f.static_region);
    let into_static = f.b.app(head, &[f.u64, static_region]);
    let head = f.b.global(f.ptr);
    let heap = f.b.global(f.heap);
    let into_heap = f.b.app(head, &[f.u64, heap]);
    let mut b = f.b;
    let cx = b.take_cx();
    assert_eq!(closed_class(&cx, into_static), Class4::Many);
    assert_eq!(closed_class(&cx, into_heap), Class4::One);
}

#[test]
fn a_pointer_is_one_when_no_region_is_static() {
    // With no `static` declared, no argument is the static region.
    let mut f = Fixture::new();
    f.b.signature.builtins_mut().static_region = None;
    let head = f.b.global(f.ptr);
    let static_region = f.b.global(f.static_region);
    let ty = f.b.app(head, &[f.u64, static_region]);
    assert_eq!(f.class(ty), Class4::One);
}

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
    let cx = b.take_cx();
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
        let base = b.axiom("u64", many);
        let mut ty = b.global(base);
        for _ in 0..(lus_core::error::MAX_DEPTH + 10) {
            let x = b.binder(Mark::Many, "x", ty);
            ty = b.tuple_ty(&[x]);
        }
        let cx = b.take_cx();
        let value = ok(eval(&cx, &Env::empty(), ty));
        class_of(&cx, Locals::closed(), &value).err()
    });
    assert_eq!(text, Some(CoreError::TooDeep));
}
