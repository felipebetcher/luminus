//! Whether a type has no size (`lang.md` 3.3), on types built by hand with
//! `lus_core::testing`.
//!
//! Each of the five rules has a test that answers yes and one that answers no,
//! and the failing one says why: the field that has a size, or the two
//! constructors whose results unify or may unify.
//!
//! The types are the ones `lang.md` 3.3 names: `Equal`, `Accessible`, `Unit`, `Empty`,
//! `NaturalLessOrEqual`, `Decision`, `Natural`, `List`, and a `Chain`-like type that holds itself.

use lus_core::check::nosize::{
    NoSize, SizeReason, SizedField, UnifyingCtors, covers, is_hypothesis, no_size, no_size_at,
};
use lus_core::eval::{Cx, apply, eval};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaMode;
use lus_core::region::Region;
use lus_core::testing::{Builder, Memory, Prelude};
use lus_core::value::{Env, Head, Spine, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, CtorId, GlobalId, Lvl, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, SortClass, Term, Unfold, Written};

// ---- helpers ----------------------------------------------------------------

/// The answer, or a test that fails saying what the core said.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// An environment of `depth` variables: the context a term is read in.
fn context(region: &Region, depth: u32) -> Env<'_> {
    (0..depth).fold(Env::empty(), |env, level| {
        env.push(region, Value::var(Lvl(level)))
    })
}

/// What a run has built, with the terms it asks about evaluated in a context
/// of `depth` variables. The level graph is taken after the last term, so
/// every level of a `Sort` it made is in it.
fn settle<'r>(
    region: &'r Region,
    mut b: Builder,
    terms: &[TermId],
    depth: u32,
) -> (Cx<'r>, LevelGraph, Vec<Value<'r>>) {
    let levels = b.level_graph();
    let cx = b.take_cx(region);
    let env = context(region, depth);
    let values = terms
        .iter()
        .map(|&term| ok(eval(&cx, &env, term)))
        .collect();
    (cx, levels, values)
}

/// The value at a place of what `settle` gave back.
fn at<'r>(values: &[Value<'r>], place: usize) -> Value<'r> {
    match values.get(place) {
        Some(value) => *value,
        None => panic!("the fixture built no term at {place}"),
    }
}

/// The constructor a term is, or is applied to: how a side of an equation
/// that was left open is told apart from one that is a constructor.
fn ctor_head(cx: &Cx, term: TermId) -> Option<CtorId> {
    let head = match cx.store().term(term) {
        Some(Term::App(head, _)) => head,
        _ => term,
    };
    match cx.store().term(head) {
        Some(Term::Ctor(id, ..)) => Some(id),
        _ => None,
    }
}

/// Whether the type has no size, with nothing assumed.
fn judge<'r>(cx: &mut Cx<'r>, levels: &mut LevelGraph, depth: u32, ty: &Value<'r>) -> NoSize {
    ok(no_size(cx, levels, Lvl(depth), ty, &[], &[]))
}

/// The same, with type formers that count as having no size.
fn judge_with<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: u32,
    ty: &Value<'r>,
    assume: &[TypeConId],
) -> NoSize {
    ok(no_size(cx, levels, Lvl(depth), ty, assume, &[]))
}

/// Why the type has a size, or a test that fails because it has none.
fn why(answer: &NoSize) -> &SizeReason {
    match answer.reason() {
        Some(reason) => reason,
        None => panic!("the type was expected to have a size"),
    }
}

/// The field a reason names, or a test that fails.
fn field(reason: &SizeReason) -> &SizedField {
    match reason {
        SizeReason::Field(found) => found,
        other => panic!("a field was expected, and the reason is {other:?}"),
    }
}

/// The two constructors a reason names, or a test that fails.
fn two_ctors(reason: &SizeReason) -> &UnifyingCtors {
    match reason {
        SizeReason::TwoCtors(found) => found,
        other => panic!("two constructors were expected, and the reason is {other:?}"),
    }
}

/// `external name: Type;`, and the term that names it.
fn extern_type(b: &mut Builder, name: &str) -> (GlobalId, TermId) {
    let sort = b.sort();
    let id = b.declare_global(name, sort, None, Unfold::Transparent, GlobalKind::Extern);
    // It stands where `Byte` does in the backend's table, so it has a size
    // (`lang.md` 3.3).
    b.signature
        .builtins_mut()
        .set(Known::PreludeByte, Found::Global(id));
    let ty = b.global(id);
    (id, ty)
}

/// `external name: linear Type;`, which is in no table of the backend, and the term
/// that names it.
fn token_type(b: &mut Builder, name: &str) -> (GlobalId, TermId) {
    let sort = b.sort();
    let id = b.declare(name, sort);
    let ty = b.global(id);
    (id, ty)
}

/// `external name: function (T: Type) -> Type;`, a declared type former such as
/// `Thread`, and in the backend's table when `in_table` says so, as `Pointer` is.
fn one_parameter(b: &mut Builder, name: &str, in_table: bool) -> GlobalId {
    let sort = b.sort();
    let param = b.erased("T", sort);
    let result = b.sort();
    let ty = b.pi(&[param], result);
    let id = b.declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Extern);
    if in_table {
        b.signature
            .builtins_mut()
            .set(Known::MemoryPointer, Found::Global(id));
    }
    id
}

/// `List(T)` with `nil` and `cons(linear head: T, linear tail: List(T))`.
fn list(b: &mut Builder) -> (TypeConId, CtorId, CtorId) {
    let sort = b.sort();
    let param = b.erased("T", sort);
    let id = b.declare_type("List", &[param], &[]);
    let nil = b.declare_ctor(id, "nil", &[], &[]);
    // The fields stand under the parameter: `T` is index 0, and under `head`
    // it is index 1.
    let item = b.var(0);
    let head = b.written(Written::Once, "head", item);
    let former = b.type_con(id);
    let item = b.var(1);
    let rest = b.app(former, &[item]);
    let tail = b.written(Written::Once, "tail", rest);
    let cons = b.declare_ctor(id, "cons", &[head, tail], &[]);
    (id, nil, cons)
}

/// `NaturalLessOrEqual(m: Natural, n: Natural)` of the prelude: `m` is a parameter and `n` an index.
fn le(p: &mut Prelude) -> (TypeConId, CtorId, CtorId) {
    let nat = p.nat_ty;
    let param = p.b.written(Written::Ghost, "m", nat);
    let index = p.b.written(Written::Ghost, "n", nat);
    let id = p.b.declare_type("NaturalLessOrEqual", &[param], &[index]);
    // `view_less_or_equal_is_reflexive: NaturalLessOrEqual(m, m)`: under the parameter alone, `m` is index 0.
    let same = p.b.var(0);
    let le_refl =
        p.b.declare_ctor(id, "view_less_or_equal_is_reflexive", &[], &[same]);
    // `le_step(k: Natural, rest: NaturalLessOrEqual(m, k)): NaturalLessOrEqual(m, successor(k))`.
    let k = p.b.written(Written::Ghost, "k", nat);
    let former = p.b.type_con(id);
    let (m, smaller) = (p.b.var(1), p.b.var(0));
    let below = p.b.app(former, &[m, smaller]);
    let rest = p.b.written(Written::Ghost, "rest", below);
    let k_again = p.b.var(1);
    let result = p.successor(k_again);
    let le_step = p.b.declare_ctor(id, "le_step", &[k, rest], &[result]);
    (id, le_refl, le_step)
}

/// A type that holds itself, as `Chain` of `chain.lus` does: its index says
/// which constructor it is, and its one runtime field is itself.
fn chain(p: &mut Prelude) -> (TypeConId, CtorId, CtorId) {
    let nat = p.nat_ty;
    let index = p.b.written(Written::Ghost, "items", nat);
    let id = p.b.declare_type("Chain", &[], &[index]);
    let end = p.b.ctor(p.zero);
    let chain_end = p.b.declare_ctor(id, "chain_end", &[], &[end]);
    let k = p.b.written(Written::Ghost, "k", nat);
    let former = p.b.type_con(id);
    let tail = p.b.var(0);
    let inner = p.b.app(former, &[tail]);
    let rest = p.b.written(Written::Once, "rest", inner);
    let k_again = p.b.var(1);
    let result = p.successor(k_again);
    let chain_node = p.b.declare_ctor(id, "chain_node", &[k, rest], &[result]);
    (id, chain_end, chain_node)
}

// ---- rule 1: a declared type ------------------------------------------------

#[test]
fn a_declared_type_in_no_table_has_no_size() {
    let region = Region::new();
    let mut b = Builder::new();
    let (_, heap) = token_type(&mut b, "Heap");
    let thread = one_parameter(&mut b, "Thread", false);
    let (_, byte_ty) = extern_type(&mut b, "Byte");
    let head = b.global(thread);
    let applied = b.app(head, &[byte_ty]);
    let (mut cx, mut levels, values) = settle(&region, b, &[heap, applied], 0);
    // Applied or not, a declared type the backend does not lay out has no
    // size (`lang.md` 2.2 and 3.3).
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 0)).is_yes());
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 1)).is_yes());
}

#[test]
fn a_declared_type_in_the_table_has_a_size() {
    let region = Region::new();
    let mut b = Builder::new();
    let (byte_id, byte_ty) = extern_type(&mut b, "Byte");
    let ptr = one_parameter(&mut b, "Pointer", true);
    let head = b.global(ptr);
    let applied = b.app(head, &[byte_ty]);
    let (mut cx, mut levels, values) = settle(&region, b, &[byte_ty, applied], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    assert!(matches!(why(&answer), SizeReason::Extern(id) if *id == byte_id));
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 1));
    assert!(matches!(why(&answer), SizeReason::Extern(id) if *id == ptr));
}

#[test]
fn a_definition_that_never_unfolds_says_nothing() {
    let region = Region::new();
    let mut b = Builder::new();
    // An opaque definition is stuck, so what it stands for cannot be read.
    let sort = b.sort();
    let body = b.sort();
    let opaque = b.declare_global("Opaque", sort, Some(body), Unfold::Opaque, GlobalKind::Def);
    let term = b.global(opaque);
    let (mut cx, mut levels, values) = settle(&region, b, &[term], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    assert!(matches!(why(&answer), SizeReason::Unknown));
}

// ---- rule 2: a tuple type ---------------------------------------------------

#[test]
fn a_tuple_with_a_runtime_field_that_has_a_size_has_one() {
    let region = Region::new();
    let mut b = Builder::new();
    let (_, heap) = token_type(&mut b, "Heap");
    let (byte_id, byte_ty) = extern_type(&mut b, "Byte");
    let token = b.written(Written::Once, "token", heap);
    let value = b.written(Written::Once, "value", byte_ty);
    let ty = b.tuple_ty(&[token, value]);
    let (mut cx, mut levels, values) = settle(&region, b, &[ty], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    let found = field(why(&answer));
    // The first field has no size, so the second is the one that is blamed.
    assert_eq!(found.ctor, None);
    assert_eq!(found.field, 1);
    assert!(matches!(found.why, SizeReason::Extern(id) if id == byte_id));
}

#[test]
fn a_tuple_whose_sized_fields_are_erased_has_no_size() {
    let region = Region::new();
    let mut b = Builder::new();
    let (_, heap) = token_type(&mut b, "Heap");
    let (_, byte_ty) = extern_type(&mut b, "Byte");
    // Only a runtime field counts (`lang.md` 3.3), and an unmarked binder is
    // erased.
    let value = b.written(Written::Ghost, "value", byte_ty);
    let token = b.written(Written::Once, "token", heap);
    let ty = b.tuple_ty(&[value, token]);
    let (mut cx, mut levels, values) = settle(&region, b, &[ty], 0);
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 0)).is_yes());
}

#[test]
fn a_tuple_of_no_fields_has_no_size() {
    let region = Region::new();
    let mut b = Builder::new();
    let ty = b.tuple_ty(&[]);
    let (mut cx, mut levels, values) = settle(&region, b, &[ty], 0);
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 0)).is_yes());
}

#[test]
fn a_field_of_a_tuple_stands_under_the_fields_before_it() {
    let region = Region::new();
    let mut b = Builder::new();
    let ptr = one_parameter(&mut b, "Pointer", true);
    let sort = b.sort();
    // `tuple (T: Type, linear p: Pointer(T))`: the second field reads the first.
    let param = b.written(Written::Ghost, "T", sort);
    let head = b.global(ptr);
    let earlier = b.var(0);
    let applied = b.app(head, &[earlier]);
    let cell = b.written(Written::Once, "p", applied);
    let ty = b.tuple_ty(&[param, cell]);
    let (mut cx, mut levels, values) = settle(&region, b, &[ty], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    let found = field(why(&answer));
    assert_eq!(found.field, 1);
    assert!(matches!(found.why, SizeReason::Extern(id) if id == ptr));
}

// ---- rule 3: a `type` -------------------------------------------------------

#[test]
fn a_type_of_one_constructor_with_erased_fields_has_no_size() {
    let region = Region::new();
    // `Equal(T, left, right)` with `refl: Equal(T, left, left)`: one constructor,
    // no field, nothing to tell apart.
    let mut b = Builder::new();
    let (_, byte_ty) = extern_type(&mut b, "Byte");
    let sort = b.sort();
    let t = b.erased("T", sort);
    let carrier = b.var(0);
    let left = b.written(Written::Ghost, "left", carrier);
    let carrier = b.var(1);
    let right = b.written(Written::Ghost, "right", carrier);
    let id = b.declare_type("Equal", &[t, left], &[right]);
    let same = b.var(0);
    b.declare_ctor(id, "refl", &[], &[same]);
    let former = b.type_con(id);
    let (one, other) = (b.var(1), b.var(0));
    let applied = b.app(former, &[byte_ty, one, other]);
    let (mut cx, mut levels, values) = settle(&region, b, &[applied], 2);
    assert!(judge(&mut cx, &mut levels, 2, &at(&values, 0)).is_yes());
}

#[test]
fn a_type_of_no_constructor_has_no_size() {
    let region = Region::new();
    let mut b = Builder::new();
    let id = b.declare_type("Empty", &[], &[]);
    let former = b.type_con(id);
    let (mut cx, mut levels, values) = settle(&region, b, &[former], 0);
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 0)).is_yes());
}

#[test]
fn a_type_of_one_constructor_of_no_field_has_no_size() {
    let region = Region::new();
    let mut b = Builder::new();
    let id = b.declare_type("Unit", &[], &[]);
    b.declare_ctor(id, "unit", &[], &[]);
    let former = b.type_con(id);
    let (mut cx, mut levels, values) = settle(&region, b, &[former], 0);
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 0)).is_yes());
}

#[test]
fn two_constructors_with_the_same_result_take_a_tag() {
    let region = Region::new();
    // `Decision(P)`: both fields are erased, and `yes` and `no` have one result
    // type, so it takes a tag to tell them apart (`lang.md` 3.3).
    let mut b = Builder::new();
    let (_, byte_ty) = extern_type(&mut b, "Byte");
    let sort = b.sort();
    let p = b.erased("P", sort);
    let id = b.declare_type("Decision", &[p], &[]);
    let claim = b.var(0);
    let proof = b.written(Written::Ghost, "proof", claim);
    let yes = b.declare_ctor(id, "yes", &[proof], &[]);
    let claim = b.var(0);
    let refutation = b.written(Written::Ghost, "refutation", claim);
    let no = b.declare_ctor(id, "no", &[refutation], &[]);
    let former = b.type_con(id);
    let applied = b.app(former, &[byte_ty]);
    let (mut cx, mut levels, values) = settle(&region, b, &[applied], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    let found = two_ctors(why(&answer));
    assert_eq!((found.first, found.second), (yes, no));
    // The results unify outright, so there is no equation left open.
    assert!(found.equation.is_none());
}

#[test]
fn nat_takes_a_tag() {
    let region = Region::new();
    let p = Prelude::new(false);
    let nat = p.nat;
    let (zero, succ) = (p.zero, p.succ);
    let mut b = p.b;
    let former = b.type_con(nat);
    let (mut cx, mut levels, values) = settle(&region, b, &[former], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    let found = two_ctors(why(&answer));
    // The runtime field of `successor` is `Natural` itself, which counts as having no
    // size, so what is blamed is the pair of constructors.
    assert_eq!((found.first, found.second), (zero, succ));
    assert!(found.equation.is_none());
}

#[test]
fn a_type_whose_results_cannot_unify_has_no_size() {
    let region = Region::new();
    // The `Chain` of `chain.lus`: the index says which constructor it is, and
    // the one runtime field is the type itself.
    let mut p = Prelude::new(false);
    let (id, _, _) = chain(&mut p);
    let former = p.b.type_con(id);
    let index = p.b.var(0);
    let applied = p.b.app(former, &[index]);
    let (mut cx, mut levels, values) = settle(&region, p.b, &[applied], 1);
    assert!(judge(&mut cx, &mut levels, 1, &at(&values, 0)).is_yes());
}

#[test]
fn an_equation_left_open_counts_as_may_unify() {
    let region = Region::new();
    // `natural_sum(a, b)` against `successor(k)` fits no rule of `lang.md` 2.6, so the
    // answer is neither yes nor no and the type has a size.
    let mut p = Prelude::new(false);
    let nat = p.nat_ty;
    let index = p.b.written(Written::Ghost, "n", nat);
    let id = p.b.declare_type("Sum", &[], &[index]);
    let a = p.b.written(Written::Ghost, "a", nat);
    let second = p.b.written(Written::Ghost, "b", nat);
    let (left, right) = (p.b.var(1), p.b.var(0));
    let total = p.call(p.add, &[left, right]);
    let sum_of = p.b.declare_ctor(id, "sum_of", &[a, second], &[total]);
    let k = p.b.written(Written::Ghost, "k", nat);
    let k_again = p.b.var(0);
    let next = p.successor(k_again);
    let sum_succ = p.b.declare_ctor(id, "sum_succ", &[k], &[next]);
    let former = p.b.type_con(id);
    let index = p.b.var(0);
    let applied = p.b.app(former, &[index]);
    let (mut cx, mut levels, values) = settle(&region, p.b, &[applied], 1);
    let answer = judge(&mut cx, &mut levels, 1, &at(&values, 0));
    let found = two_ctors(why(&answer));
    assert_eq!((found.first, found.second), (sum_of, sum_succ));
    // The reason shows the equation that was left open.
    let Some((left, right)) = &found.equation else {
        panic!("the equation was expected to be shown");
    };
    assert!(matches!(ctor_head(&cx, *right), Some(id) if id == p.succ));
    assert!(ctor_head(&cx, *left).is_none());
}

#[test]
fn the_tag_is_the_declarations_whatever_the_parameters_of_the_application() {
    let region = Region::new();
    // `NaturalLessOrEqual(zero, n)`: `view_less_or_equal_is_reflexive` gives `NaturalLessOrEqual(zero, zero)` and `le_step` gives
    // `NaturalLessOrEqual(zero, successor(k))`. With the parameters as variables the two may meet,
    // so the type needs a tag at every instance, `NaturalLessOrEqual(zero, n)` too: the tag is
    // decided once, at the declaration (`lang.md` 3.3).
    let mut p = Prelude::new(false);
    let (id, le_refl, le_step) = le(&mut p);
    let former = p.b.type_con(id);
    let (m, n) = (p.b.var(1), p.b.var(0));
    let open = p.b.app(former, &[m, n]);
    let former = p.b.type_con(id);
    let zero = p.b.ctor(p.zero);
    let index = p.b.var(0);
    let closed = p.b.app(former, &[zero, index]);
    let (mut cx, mut levels, values) = settle(&region, p.b, &[open, closed], 2);
    let answer = judge(&mut cx, &mut levels, 2, &at(&values, 0));
    let found = two_ctors(why(&answer));
    assert_eq!((found.first, found.second), (le_refl, le_step));
    let answer = judge(&mut cx, &mut levels, 2, &at(&values, 1));
    let found = two_ctors(why(&answer));
    assert_eq!((found.first, found.second), (le_refl, le_step));
}

#[test]
fn a_runtime_field_with_a_size_is_what_is_blamed_first() {
    let region = Region::new();
    // `List(Byte)`: `cons` holds a `Byte`, which is `external`.
    let mut b = Builder::new();
    let (byte_id, byte_ty) = extern_type(&mut b, "Byte");
    let (id, _, cons) = list(&mut b);
    let former = b.type_con(id);
    let applied = b.app(former, &[byte_ty]);
    let (mut cx, mut levels, values) = settle(&region, b, &[applied], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    let found = field(why(&answer));
    assert_eq!(found.ctor, Some(cons));
    assert_eq!(found.field, 0);
    assert!(matches!(found.why, SizeReason::Extern(id) if id == byte_id));
}

#[test]
fn a_list_of_a_type_with_no_size_still_takes_a_tag() {
    let region = Region::new();
    // Every field passes, and then `nil` and `cons` have one result type.
    let mut b = Builder::new();
    let (_, heap) = token_type(&mut b, "Heap");
    let (id, nil, cons) = list(&mut b);
    let former = b.type_con(id);
    let applied = b.app(former, &[heap]);
    let (mut cx, mut levels, values) = settle(&region, b, &[applied], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    let found = two_ctors(why(&answer));
    assert_eq!((found.first, found.second), (nil, cons));
}

#[test]
fn an_erased_field_of_a_function_type_costs_nothing() {
    let region = Region::new();
    // `Accessible` of the prelude: `below` is unmarked, so it is erased and the type
    // has no size. Marked, the same field is a function at runtime.
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    let erased = b.declare_type("Acc", &[t], &[]);
    let former = b.type_con(erased);
    let carrier = b.var(0);
    let inner = b.app(former, &[carrier]);
    let small = b.written(Written::Ghost, "y", carrier);
    let arrow = b.pi(&[small], inner);
    let below = b.written(Written::Ghost, "below", arrow);
    b.declare_ctor(erased, "accessible", &[below], &[]);
    let applied = b.app(former, &[carrier]);

    let sort = b.sort();
    let t = b.erased("T", sort);
    let run = b.declare_type("Runner", &[t], &[]);
    let former = b.type_con(run);
    let carrier = b.var(0);
    let inner = b.app(former, &[carrier]);
    let small = b.written(Written::Ghost, "y", carrier);
    let arrow = b.pi(&[small], inner);
    let step = b.written(Written::Once, "step", arrow);
    let runner = b.declare_ctor(run, "run", &[step], &[]);
    let other = b.app(former, &[carrier]);

    let (mut cx, mut levels, values) = settle(&region, b, &[applied, other], 1);
    assert!(judge(&mut cx, &mut levels, 1, &at(&values, 0)).is_yes());
    let answer = judge(&mut cx, &mut levels, 1, &at(&values, 1));
    let found = field(why(&answer));
    assert_eq!(found.ctor, Some(runner));
    assert!(matches!(found.why, SizeReason::FunctionType));
}

#[test]
fn a_former_that_does_not_hold_every_argument_says_nothing() {
    let region = Region::new();
    let mut p = Prelude::new(false);
    let (id, _, _) = le(&mut p);
    let former = p.b.type_con(id);
    let m = p.b.var(0);
    let half = p.b.app(former, &[m]);
    let (mut cx, mut levels, values) = settle(&region, p.b, &[half], 1);
    let answer = judge(&mut cx, &mut levels, 1, &at(&values, 0));
    assert!(matches!(why(&answer), SizeReason::Unknown));
}

// ---- a runtime field is one whose class is not `ghost` ----------------------------

/// `Byte : free Type` and `Heap : linear Type`, both declared: the classes the
/// library declares them with.
fn declared_with_classes(b: &mut Builder) -> (TermId, TermId) {
    let many = b.sort_of(SortClass::Many);
    let num = b.declare_global("Byte", many, None, Unfold::Transparent, GlobalKind::Extern);
    b.signature
        .builtins_mut()
        .set(Known::PreludeByte, Found::Global(num));
    let one = b.sort_of(SortClass::One);
    let heap = b.declare("Heap", one);
    (b.global(num), b.global(heap))
}

#[test]
fn a_field_is_read_at_its_class_at_the_instance() {
    let region = Region::new();
    // Box(T: Type) { boxed(x: T); }, with nothing written on `x`: the field
    // is there at runtime when `T` is not of class `ghost` where the type is
    // judged (`lang.md` 1.3, rule 2).
    let mut p = Prelude::new(false);
    let (num, heap) = declared_with_classes(&mut p.b);
    let sort = p.b.sort();
    let param = p.b.written(Written::None, "T", sort);
    let boxed = p.b.declare_type("Box", &[param], &[]);
    let t_in_x = p.b.var(0);
    let x = p.b.written(Written::None, "x", t_in_x);
    p.b.declare_ctor(boxed, "boxed", &[x], &[]);
    let head = p.b.type_con(boxed);
    let nat_ty = p.nat_ty;
    let of_nat = p.b.app(head, &[nat_ty]);
    let of_num = p.b.app(head, &[num]);
    let of_heap = p.b.app(head, &[heap]);
    let (mut cx, mut levels, values) = settle(&region, p.b, &[of_nat, of_num, of_heap], 0);
    // `Natural` is of class `ghost`: the field is not there, and its two
    // constructors ask for no tag.
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 0)).is_yes());
    // A `Byte` is there, and has a size.
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 1));
    assert!(matches!(field(why(&answer)).why, SizeReason::Extern(_)));
    // A `Heap` is there, and has none.
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 2)).is_yes());
}

#[test]
fn a_tuple_field_is_read_at_its_class() {
    let region = Region::new();
    let mut p = Prelude::new(false);
    let (num, _) = declared_with_classes(&mut p.b);
    let nat_ty = p.nat_ty;
    let n = p.b.written(Written::None, "n", nat_ty);
    let x = p.b.written(Written::None, "x", num);
    let with_num = p.b.tuple_ty(&[n, x]);
    let ghost = p.b.written(Written::Ghost, "x", num);
    let with_ghost = p.b.tuple_ty(&[n, ghost]);
    let (mut cx, mut levels, values) = settle(&region, p.b, &[with_num, with_ghost], 0);
    // `n` is a `Natural`, of class `ghost`: the first field that has a size is `x`.
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    assert_eq!(field(why(&answer)).field, 1);
    // Written `ghost`, a `Byte` is not there either.
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 1)).is_yes());
}

// ---- a cycle of forward declarations ----------------------------------------

#[test]
fn two_formers_that_hold_each_other_pass_together() {
    let region = Region::new();
    // `Even` holds an `Odd` and `Odd` holds an `Even`. Each counts as having
    // no size while the other is looked at, and both pass.
    let mut p = Prelude::new(false);
    let nat = p.nat_ty;
    let index = p.b.written(Written::Ghost, "n", nat);
    let even = p.b.declare_type("Even", &[], &[index]);
    let index = p.b.written(Written::Ghost, "n", nat);
    let odd = p.b.declare_type("Odd", &[], &[index]);

    let end = p.b.ctor(p.zero);
    p.b.declare_ctor(even, "even_zero", &[], &[end]);
    let k = p.b.written(Written::Ghost, "k", nat);
    let former = p.b.type_con(odd);
    let smaller = p.b.var(0);
    let inner = p.b.app(former, &[smaller]);
    let rest = p.b.written(Written::Once, "rest", inner);
    let k_again = p.b.var(1);
    let result = p.successor(k_again);
    p.b.declare_ctor(even, "even_succ", &[k, rest], &[result]);

    let k = p.b.written(Written::Ghost, "k", nat);
    let former = p.b.type_con(even);
    let smaller = p.b.var(0);
    let inner = p.b.app(former, &[smaller]);
    let rest = p.b.written(Written::Once, "rest", inner);
    let k_again = p.b.var(1);
    let result = p.successor(k_again);
    p.b.declare_ctor(odd, "odd_succ", &[k, rest], &[result]);

    let former = p.b.type_con(even);
    let index = p.b.var(0);
    let applied = p.b.app(former, &[index]);
    let (mut cx, mut levels, values) = settle(&region, p.b, &[applied], 1);
    let ty = at(&values, 0);
    // The answer is the same whether the caller names the cycle or not: a
    // mention of a former that is being looked at counts as having no size.
    assert!(judge(&mut cx, &mut levels, 1, &ty).is_yes());
    assert!(judge_with(&mut cx, &mut levels, 1, &ty, &[even, odd]).is_yes());
}

#[test]
fn a_former_that_is_assumed_counts_as_having_no_size() {
    let region = Region::new();
    // `Box` holds a `Flag`, which takes a tag: it is declared `free type`, so
    // the tag runs. Assuming `Flag` is what a caller does for a cycle it is
    // in the middle of.
    let mut b = Builder::new();
    let flag = b.declare_type_of("Flag", &[], &[], Some(Class::Many));
    b.declare_ctor(flag, "up", &[], &[]);
    b.declare_ctor(flag, "down", &[], &[]);
    let inner = b.type_con(flag);
    let held = b.written(Written::None, "held", inner);
    let id = b.declare_type("Box", &[], &[]);
    b.declare_ctor(id, "boxed", &[held], &[]);
    let former = b.type_con(id);
    let (mut cx, mut levels, values) = settle(&region, b, &[former], 0);
    let ty = at(&values, 0);
    let answer = judge(&mut cx, &mut levels, 0, &ty);
    assert!(matches!(field(why(&answer)).why, SizeReason::TwoCtors(_)));
    assert!(judge_with(&mut cx, &mut levels, 0, &ty, &[flag]).is_yes());
}

// ---- rules 4 and 5 ----------------------------------------------------------

#[test]
fn a_function_type_has_a_size() {
    let region = Region::new();
    let mut b = Builder::new();
    let (_, heap) = token_type(&mut b, "Heap");
    let token = b.written(Written::Once, "token", heap);
    let ty = b.pi(&[token], heap);
    let (mut cx, mut levels, values) = settle(&region, b, &[ty], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    assert!(matches!(why(&answer), SizeReason::FunctionType));
}

#[test]
fn a_sort_has_no_size() {
    let region = Region::new();
    // A type is erased, so a binder of type `Type` is never there
    // (`lang.md` 1.3 rule 3).
    let mut b = Builder::new();
    let sort = b.sort();
    let (mut cx, mut levels, values) = settle(&region, b, &[sort], 0);
    assert!(judge(&mut cx, &mut levels, 0, &at(&values, 0)).is_yes());
}

#[test]
fn a_variable_and_a_metavariable_say_nothing() {
    let region = Region::new();
    let mut b = Builder::new();
    let meta = b.meta(0);
    let (mut cx, mut levels, values) = settle(&region, b, &[meta], 1);
    let answer = judge(&mut cx, &mut levels, 1, &Value::var(Lvl(0)));
    assert!(matches!(why(&answer), SizeReason::Unknown));
    let answer = judge(&mut cx, &mut levels, 1, &at(&values, 0));
    assert!(matches!(why(&answer), SizeReason::Unknown));
}

#[test]
fn a_value_that_is_no_type_says_nothing() {
    let region = Region::new();
    let p = Prelude::new(false);
    let zero = p.zero;
    let mut b = p.b;
    let term = b.ctor(zero);
    let (mut cx, mut levels, values) = settle(&region, b, &[term], 0);
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    assert!(matches!(why(&answer), SizeReason::Unknown));
}

// ---- what cannot be ---------------------------------------------------------

#[test]
fn a_type_that_never_stops_unfolding_is_too_deep_and_not_a_hang() {
    let region = Region::new();
    let mut b = Builder::new();
    // `Loop = Loop;` unfolds to itself, so forcing the field never settles.
    let sort = b.sort();
    let looping = b.declare_global("Loop", sort, None, Unfold::Transparent, GlobalKind::Def);
    let term = b.global(looping);
    assert_eq!(b.signature.set_global_body(looping, term), Ok(()));
    let cell = b.written(Written::Once, "x", term);
    let ty = b.tuple_ty(&[cell]);
    let (mut cx, mut levels, values) = settle(&region, b, &[ty], 0);
    assert_eq!(
        no_size(&mut cx, &mut levels, Lvl(0), &at(&values, 0), &[], &[]).err(),
        Some(CoreError::TooDeep)
    );
}

#[test]
fn a_caller_that_has_gone_deep_enough_gets_an_error() {
    let region = Region::new();
    let mut b = Builder::new();
    let (_, heap) = token_type(&mut b, "Heap");
    let (mut cx, mut levels, values) = settle(&region, b, &[heap], 0);
    let ty = at(&values, 0);
    assert!(
        ok(no_size_at(
            &mut cx,
            &mut levels,
            Lvl(0),
            &ty,
            &[],
            &[],
            MAX_DEPTH / 2
        ))
        .is_yes()
    );
    assert_eq!(
        no_size_at(&mut cx, &mut levels, Lvl(0), &ty, &[], &[], MAX_DEPTH).err(),
        Some(CoreError::TooDeep)
    );
}

#[test]
fn an_id_the_signature_does_not_hold_is_an_error_and_not_a_panic() {
    let region = Region::new();
    let mut cx = Cx::empty(&region);
    let mut levels = LevelGraph::new();
    let former = Value::own_type_con(TypeConId::new(0), region.run(Vec::new()));
    assert_eq!(
        no_size(&mut cx, &mut levels, Lvl(0), &former, &[], &[]).err(),
        Some(CoreError::BadId)
    );
    let declared = Value::Rigid(
        Head::Global(GlobalId::new(0), lus_core::region::Thin::empty()),
        Spine::new(),
    );
    assert_eq!(
        no_size(&mut cx, &mut levels, Lvl(0), &declared, &[], &[]).err(),
        Some(CoreError::BadId)
    );
}

#[test]
fn a_fit_leaves_the_definitions_as_it_found_them() {
    let region = Region::new();
    // Asking whether two results unify makes definitions; none of them may
    // still be in force when the answer comes back.
    let mut b = Builder::new();
    let flag = b.declare_type("Flag", &[], &[]);
    b.declare_ctor(flag, "up", &[], &[]);
    b.declare_ctor(flag, "down", &[], &[]);
    let former = b.type_con(flag);
    let (mut cx, mut levels, values) = settle(&region, b, &[former], 0);
    cx.push_def(Lvl(0), Value::var(Lvl(1)));
    let before = cx.def_count();
    let answer = judge(&mut cx, &mut levels, 0, &at(&values, 0));
    assert!(matches!(why(&answer), SizeReason::TwoCtors(_)));
    assert_eq!(cx.def_count(), before);
}

// ---- a hypothesis in scope ---------------------------------------------------

/// `NoSize: function (T: Type) -> Type`, known to the signature as the one of
/// the prelude, and the term that names it.
fn no_size_former(b: &mut Builder) -> TermId {
    let sort = b.sort();
    let param = b.erased("T", sort);
    let result = b.sort();
    let ty = b.pi(&[param], result);
    let id = b.declare("NoSize", ty);
    b.signature
        .builtins_mut()
        .set(Known::PreludeNoSize, Found::Global(id));
    b.global(id)
}

#[test]
fn a_type_a_hypothesis_speaks_of_has_no_size() {
    let region = Region::new();
    // The last rule of `lang.md` 3.3: `NoSize(T)` in scope says that a `T`
    // occupies nothing, whatever the five rules would read of it. Here the
    // type is an `external`, which by rule 1 has a size.
    let mut b = Builder::new();
    let head = no_size_former(&mut b);
    let (_, block) = extern_type(&mut b, "Block");
    let said = b.app(head, &[block]);
    let (mut cx, mut levels, values) = settle(&region, b, &[block, said], 0);
    let ty = at(&values, 0);
    assert!(!judge(&mut cx, &mut levels, 0, &ty).is_yes());
    let known = [at(&values, 1)];
    assert!(ok(no_size(&mut cx, &mut levels, Lvl(0), &ty, &[], &known)).is_yes());
}

#[test]
fn a_hypothesis_about_another_type_says_nothing() {
    let region = Region::new();
    let mut b = Builder::new();
    let head = no_size_former(&mut b);
    let (_, block) = extern_type(&mut b, "Block");
    let (_, other) = token_type(&mut b, "World");
    let said = b.app(head, &[other]);
    let (mut cx, mut levels, values) = settle(&region, b, &[block, said], 0);
    let ty = at(&values, 0);
    let known = [at(&values, 1)];
    assert!(!ok(no_size(&mut cx, &mut levels, Lvl(0), &ty, &[], &known)).is_yes());
}

// ---- a hypothesis about a family: first-order matching ----------------------

/// `external P: function (a: Natural, b: Natural) -> Type;` and `external Q: function (a:
/// Natural) -> Type;`, two families with a size that only a hypothesis can say
/// otherwise of, and the head `NoSize`.
struct Family {
    p: Prelude,
    no_size: TermId,
    two: GlobalId,
    one: GlobalId,
}

fn family() -> Family {
    let mut p = Prelude::new(true);
    let no_size = no_size_former(&mut p.b);
    let nat = p.nat_ty;
    let a = p.b.erased("a", nat);
    let c = p.b.erased("b", nat);
    let sort = p.b.sort();
    let ty = p.b.pi(&[a, c], sort);
    let two =
        p.b.declare_global("P", ty, None, Unfold::Transparent, GlobalKind::Extern);
    let a = p.b.erased("a", nat);
    let sort = p.b.sort();
    let ty = p.b.pi(&[a], sort);
    let one =
        p.b.declare_global("Q", ty, None, Unfold::Transparent, GlobalKind::Extern);
    // `Q` stands where `Pointer` does in the backend's table, so it has a size.
    p.b.signature
        .builtins_mut()
        .set(Known::MemoryPointer, Found::Global(one));
    Family {
        p,
        no_size,
        two,
        one,
    }
}

impl Family {
    /// `function (s: Natural) -> NoSize(S)`, where `subject` writes `S` with `s`
    /// as index 0.
    fn hypothesis(&mut self, subject: impl Fn(&mut Family) -> TermId) -> TermId {
        let said_of = subject(self);
        let said = self.p.b.app(self.no_size, &[said_of]);
        let nat = self.p.nat_ty;
        let s = self.p.b.erased("s", nat);
        self.p.b.pi(&[s], said)
    }

    /// A call of `P` or `Q`.
    fn of(&mut self, id: GlobalId, args: &[TermId]) -> TermId {
        self.p.call(id, args)
    }
}

/// Whether the hypothesis covers the type, both read in a context of `depth`
/// variables.
fn covered(f: Family, hypothesis: TermId, ty: TermId, depth: u32) -> bool {
    let region = Region::new();
    let (mut cx, mut levels, values) = settle(&region, f.p.b, &[hypothesis, ty], depth);
    let (hypothesis, ty) = (at(&values, 0), at(&values, 1));
    assert!(ok(is_hypothesis(&cx, &hypothesis, 0)));
    ok(covers(
        &mut cx,
        &mut levels,
        Lvl(depth),
        &hypothesis,
        &ty,
        0,
    ))
}

#[test]
fn a_family_covers_the_member_its_parameter_matches() {
    // `function (s: Natural) -> NoSize(Q(s))` covers `Q(3)`, with `s = 3`.
    let mut f = family();
    let one = f.one;
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        f.of(one, &[s])
    });
    let three = f.p.b.nat_lit(3);
    let ty = f.of(one, &[three]);
    assert!(covered(f, hypothesis, ty, 0));
}

#[test]
fn a_family_covers_it_through_the_judgment() {
    let region = Region::new();
    // The same hypothesis, handed to the judgment as a hypothesis in scope:
    // `Q(3)` is an `external` applied, which has a size by rule 1, and the
    // hypothesis says otherwise (`lang.md` 3.3, the last rule).
    let mut f = family();
    let one = f.one;
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        f.of(one, &[s])
    });
    let three = f.p.b.nat_lit(3);
    let ty = f.of(one, &[three]);
    let (mut cx, mut levels, values) = settle(&region, f.p.b, &[hypothesis, ty], 0);
    let (hypothesis, ty) = (at(&values, 0), at(&values, 1));
    assert!(!judge(&mut cx, &mut levels, 0, &ty).is_yes());
    let known = [hypothesis];
    assert!(ok(no_size(&mut cx, &mut levels, Lvl(0), &ty, &[], &known)).is_yes());
}

#[test]
fn an_unknown_binds_once_and_is_compared_by_conversion_after() {
    // `function (s: Natural) -> NoSize(P(s, s))`: `s` binds to the first `3`, and
    // the second place is compared with it by conversion, so `natural_sum(1, 2)`
    // there is `3`, and `4` is not.
    let mut f = family();
    let two = f.two;
    let hypothesis = f.hypothesis(|f| {
        let (s, again) = (f.p.b.var(0), f.p.b.var(0));
        f.of(two, &[s, again])
    });
    let three = f.p.b.nat_lit(3);
    let (one, other) = (f.p.b.nat_lit(1), f.p.b.nat_lit(2));
    let add = f.p.add;
    let sum = f.p.call(add, &[one, other]);
    let ty = f.of(two, &[three, sum]);
    assert!(covered(f, hypothesis, ty, 0));

    let mut f = family();
    let two = f.two;
    let hypothesis = f.hypothesis(|f| {
        let (s, again) = (f.p.b.var(0), f.p.b.var(0));
        f.of(two, &[s, again])
    });
    let (three, four) = (f.p.b.nat_lit(3), f.p.b.nat_lit(4));
    let ty = f.of(two, &[three, four]);
    assert!(!covered(f, hypothesis, ty, 0));
}

#[test]
fn an_unknown_applied_to_arguments_is_refused() {
    // `function (F: function (n: Natural) -> Type) -> NoSize(F(3))` against
    // `Q(3)`: `F` would have to be a function, and a first-order match never
    // finds one, even where `F = Q` would do.
    let mut f = family();
    let one = f.one;
    let nat = f.p.nat_ty;
    let n = f.p.b.erased("n", nat);
    let sort = f.p.b.sort();
    let former = f.p.b.pi(&[n], sort);
    let bound = f.p.b.erased("F", former);
    let head = f.p.b.var(0);
    let three = f.p.b.nat_lit(3);
    let said_of = f.p.b.app(head, &[three]);
    let said = f.p.b.app(f.no_size, &[said_of]);
    let hypothesis = f.p.b.pi(&[bound], said);
    let three = f.p.b.nat_lit(3);
    let ty = f.of(one, &[three]);
    assert!(!covered(f, hypothesis, ty, 0));
}

#[test]
fn a_solution_that_reaches_the_base_is_refused() {
    let region = Region::new();
    // The type stands under one variable and yet names a second one, level
    // 1, which is where the unknown `s` is placed. Matching `Q(s)` against
    // `Q(#1)` would bind `s` to a level at the base, and the instance built
    // from it would be the type again: the check on the solution is what
    // refuses it.
    let mut f = family();
    let one = f.one;
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        f.of(one, &[s])
    });
    let last = f.p.b.var(0);
    let ty = f.of(one, &[last]);
    // The hypothesis is closed, and the type is read under two variables.
    let (mut cx, mut levels, values) = settle(&region, f.p.b, &[hypothesis], 0);
    let hypothesis = at(&values, 0);
    let ty = ok(eval(&cx, &context(&region, 2), ty));
    // Asked at the depth of one, the unknown stands at level 1.
    assert!(!ok(covers(
        &mut cx,
        &mut levels,
        Lvl(1),
        &hypothesis,
        &ty,
        0
    )));
    // At the depth the type really stands under, the unknown is above it, and
    // the same pair is covered.
    assert!(ok(covers(
        &mut cx,
        &mut levels,
        Lvl(2),
        &hypothesis,
        &ty,
        0
    )));
}

#[test]
fn a_literal_is_peeled_against_succ() {
    // `function (s: Natural) -> NoSize(Q(successor(s)))` covers `Q(3)` with `s = 2`,
    // since a closed number counts as `successor` of the one before it
    // (`lang.md` 2.11), and does not cover `Q(0)`.
    let mut f = family();
    let one = f.one;
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        let next = f.p.successor(s);
        f.of(one, &[next])
    });
    let three = f.p.b.nat_lit(3);
    let ty = f.of(one, &[three]);
    assert!(covered(f, hypothesis, ty, 0));

    let mut f = family();
    let one = f.one;
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        let next = f.p.successor(s);
        f.of(one, &[next])
    });
    let zero = f.p.b.nat_lit(0);
    let ty = f.of(one, &[zero]);
    assert!(!covered(f, hypothesis, ty, 0));
}

#[test]
fn a_family_whose_parameter_is_not_in_its_subject_covers_nothing() {
    // `function (s: Natural) -> NoSize(Q(3))` says nothing of which `s`, so the
    // match leaves it unbound and the hypothesis covers nothing.
    let mut f = family();
    let one = f.one;
    let hypothesis = f.hypothesis(|f| {
        let three = f.p.b.nat_lit(3);
        f.of(one, &[three])
    });
    let three = f.p.b.nat_lit(3);
    let ty = f.of(one, &[three]);
    assert!(!covered(f, hypothesis, ty, 0));
}

/// `external name: function (binders) -> Type;` in the fixture, one more family
/// with a size.
fn declare_family(f: &mut Family, name: &str, binders: &[Binder]) -> GlobalId {
    let sort = f.p.b.sort();
    let ty = f.p.b.pi(binders, sort);
    f.p.b
        .declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Extern)
}

/// `external K: function (T: Type, a: Natural, b: Natural) -> Type;`, a family whose
/// first argument is a sort, so that comparing it records level equalities.
fn sorted_family(f: &mut Family) -> GlobalId {
    let sort = f.p.b.sort();
    let t = f.p.b.erased("T", sort);
    let nat = f.p.nat_ty;
    let a = f.p.b.erased("a", nat);
    let c = f.p.b.erased("b", nat);
    declare_family(f, "K", &[t, a, c])
}

/// `function (s: Natural) -> NoSize(K(Type, s, s))` against `K(Type, 3, last)`,
/// where each `Type` has a level of its own. It gives whether the hypothesis
/// covers the type, and how many level constraints the graph gained.
fn sorted_match(last: u64) -> (bool, u32) {
    let region = Region::new();
    let mut f = family();
    let k = sorted_family(&mut f);
    let hypothesis = f.hypothesis(|f| {
        let sort = f.p.b.sort();
        let (s, again) = (f.p.b.var(0), f.p.b.var(0));
        f.of(k, &[sort, s, again])
    });
    let sort = f.p.b.sort();
    let (three, last) = (f.p.b.nat_lit(3), f.p.b.nat_lit(last));
    let ty = f.of(k, &[sort, three, last]);
    let (mut cx, mut levels, values) = settle(&region, f.p.b, &[hypothesis, ty], 0);
    let (hypothesis, ty) = (at(&values, 0), at(&values, 1));
    let before = levels.edge_count();
    let answer = ok(covers(&mut cx, &mut levels, Lvl(0), &hypothesis, &ty, 0));
    (answer, levels.edge_count() - before)
}

#[test]
fn a_match_that_fails_leaves_the_level_graph_as_it_was() {
    // The two sorts are compared first, and conversion says they are equal
    // by recording their two levels as equal. The match then fails at the
    // second `s`, since `3` is not `4`, and what it recorded on the way is
    // taken back: the hypothesis covers nothing, so it says nothing of the
    // levels either.
    assert_eq!(sorted_match(4), (false, 0));
}

#[test]
fn a_match_that_holds_records_the_levels_of_the_last_comparison_only() {
    // The same match with `3` in both places holds. The instance is compared
    // with the type once more, and that comparison is what writes the
    // equality of the two levels: its two edges, once.
    assert_eq!(sorted_match(3), (true, 2));
}

#[test]
fn a_subject_of_another_head_covers_nothing() {
    // `function (s: Natural) -> NoSize(Q(s))` against `P(3, 3)`.
    let mut f = family();
    let (one, two) = (f.one, f.two);
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        f.of(one, &[s])
    });
    let (three, again) = (f.p.b.nat_lit(3), f.p.b.nat_lit(3));
    let ty = f.of(two, &[three, again]);
    assert!(!covered(f, hypothesis, ty, 0));
}

#[test]
fn an_unknown_under_a_lambda_is_refused() {
    // `external L: function (a: Natural, f: function (x: Natural) -> Natural) -> Type;`
    // `function (s: Natural) -> NoSize(L(s, function (x: Natural) { s }))` against
    // `L(3, function (x: Natural) { 3 })`. With `s = 3` the instance would be the
    // type, and yet a first-order match does not go under a binder.
    let mut f = family();
    let nat = f.p.nat_ty;
    let a = f.p.b.erased("a", nat);
    let x = f.p.b.written(Written::None, "x", nat);
    let arrow = f.p.b.pi(&[x], nat);
    let g = f.p.b.erased("f", arrow);
    let l = declare_family(&mut f, "L", &[a, g]);
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        let nat = f.p.nat_ty;
        let x = f.p.b.written(Written::None, "x", nat);
        // Under `s` and `x`, `s` is index 1.
        let inner = f.p.b.var(1);
        let lam = f.p.b.lam(&[x], inner);
        f.of(l, &[s, lam])
    });
    let three = f.p.b.nat_lit(3);
    let x = f.p.b.written(Written::None, "x", nat);
    let inner = f.p.b.nat_lit(3);
    let lam = f.p.b.lam(&[x], inner);
    let ty = f.of(l, &[three, lam]);
    assert!(!covered(f, hypothesis, ty, 0));
}

#[test]
fn an_unknown_under_a_function_type_is_refused() {
    // `external F: function (a: Natural, T: Type) -> Type;`
    // `function (s: Natural) -> NoSize(F(s, function (x: Q(s)) -> Natural))` against
    // `F(3, function (x: Q(3)) -> Natural)`: a function type is no first-order
    // shape either.
    let mut f = family();
    let one = f.one;
    let nat = f.p.nat_ty;
    let a = f.p.b.erased("a", nat);
    let sort = f.p.b.sort();
    let t = f.p.b.erased("T", sort);
    let former = declare_family(&mut f, "F", &[a, t]);
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        let again = f.p.b.var(0);
        let domain = f.of(one, &[again]);
        let x = f.p.b.written(Written::None, "x", domain);
        let nat = f.p.nat_ty;
        let arrow = f.p.b.pi(&[x], nat);
        f.of(former, &[s, arrow])
    });
    let three = f.p.b.nat_lit(3);
    let again = f.p.b.nat_lit(3);
    let domain = f.of(one, &[again]);
    let x = f.p.b.written(Written::None, "x", domain);
    let arrow = f.p.b.pi(&[x], nat);
    let ty = f.of(former, &[three, arrow]);
    assert!(!covered(f, hypothesis, ty, 0));
}

#[test]
fn a_meta_in_the_type_is_refused_where_the_subject_has_a_shape() {
    let region = Region::new();
    // `function (s: Natural) -> NoSize(Q(successor(s)))` against `Q(?m)`: nothing says
    // yet what `?m` is, so no `s` can be read off it.
    let mut f = family();
    let one = f.one;
    let hypothesis = f.hypothesis(|f| {
        let s = f.p.b.var(0);
        let next = f.p.successor(s);
        f.of(one, &[next])
    });
    let head = f.p.b.global(one);
    let nat = f.p.nat;
    let (mut cx, mut levels, values) = settle(&region, f.p.b, &[hypothesis, head], 0);
    let (hypothesis, head) = (at(&values, 0), at(&values, 1));
    let ty = Value::own_type_con(nat, region.run(Vec::new()));
    let meta = cx.metas_mut().fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let unknown = Value::Flex(meta, Spine::new());
    let ty = ok(apply(&cx, head, region.run([unknown])));
    assert!(!ok(covers(
        &mut cx,
        &mut levels,
        Lvl(0),
        &hypothesis,
        &ty,
        0
    )));
}

// ---- arrays, `Pointer` and `Text` --------------------------------------------------

/// The types a test of the memory fixture asks about, each under one
/// variable `a: Place`, judged in a context of one variable.
fn memory_answers(build: impl Fn(&mut Memory) -> Vec<TermId>) -> (Memory, Vec<NoSize>) {
    let region = Region::new();
    let mut m = Memory::new();
    let terms = build(&mut m);
    let levels = m.b.level_graph();
    let mut cx = m.b.take_cx(&region);
    let mut levels = levels;
    let env = context(&region, 1);
    let answers = terms
        .iter()
        .map(|&term| {
            let ty = ok(eval(&cx, &env, term));
            judge(&mut cx, &mut levels, 1, &ty)
        })
        .collect();
    (m, answers)
}

/// The answer at a place, or a test that fails.
fn answer(answers: &[NoSize], place: usize) -> &NoSize {
    match answers.get(place) {
        Some(answer) => answer,
        None => panic!("no answer at {place}"),
    }
}

#[test]
fn an_array_has_no_size_when_its_element_has_none() {
    let (_, answers) = memory_answers(|m| {
        let two = m.b.nat_lit(2);
        let heaps = m.b.array(m.heap_ty, two);
        let numbers = m.b.array(m.u64_ty, two);
        vec![heaps, numbers]
    });
    assert!(answer(&answers, 0).is_yes());
    // The array has a size because its element has one.
    assert!(matches!(why(answer(&answers, 1)), SizeReason::Extern(_)));
}

/// An array of no cell has no byte, whatever its element holds, so it has
/// no size, as `NoSize(Array(u64, 0))` computes (`lang.md` 3.3).
#[test]
fn an_array_of_no_cell_has_no_size() {
    let (_, answers) = memory_answers(|m| {
        let zero = m.b.nat_lit(0);
        let one = m.b.nat_lit(1);
        let empty = m.b.array(m.u64_ty, zero);
        let single = m.b.array(m.u64_ty, one);
        vec![empty, single]
    });
    assert!(answer(&answers, 0).is_yes());
    assert!(matches!(why(answer(&answers, 1)), SizeReason::Extern(_)));
}
