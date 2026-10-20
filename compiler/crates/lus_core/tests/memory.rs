//! Arrays, lists, `const` and layouts (`lang.md` 2.10 and 4.6), typed on
//! terms made by hand with `lus_core::testing`.
//!
//! The fixture is the one `lus_core::testing::Memory` declares, with `Unit`.
//! Each test brings a scope of binders into
//! `Locals`, as a pass does, and asks the type of one term under them.

use lus_core::check::CheckInfo;
use lus_core::check::positivity;
use lus_core::check::typing::{Locals, same_layout, type_of};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Class, Mark, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::testing::Memory;
use lus_core::value::Value;

// ---- the fixture ------------------------------------------------------------

/// The memory fixture, with `Unit`.
struct Setup {
    m: Memory,
}

fn setup() -> Setup {
    let mut m = Memory::new();
    let unit = m.b.declare_type_of("Unit", &[], &[], Some(Class::Many));
    let _ = m.b.declare_ctor(unit, "unit", &[], &[]);
    m.b.signature.builtins_mut().unit = Some(unit);
    Setup { m }
}

/// One binder of a scope: its type under the binders before it.
struct Local {
    ty: TermId,
}

fn bound(ty: TermId) -> Local {
    Local { ty }
}

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A context with the scope brought into `Locals`.
struct Run {
    cx: Cx,
    levels: LevelGraph,
    locals: Locals,
}

impl Run {
    fn of(s: &mut Setup, scope: &[Local]) -> Run {
        let levels = s.m.b.level_graph();
        let cx = s.m.b.take_cx();
        let mut run = Run {
            cx,
            levels,
            locals: Locals::new(),
        };
        for local in scope {
            let env = run.locals.env().clone();
            let ty = ok(eval(&run.cx, &env, local.ty));
            run.locals.push_bound(ty);
        }
        run
    }

    fn ty(&mut self, term: TermId) -> Result<Value, CoreError> {
        type_of(&mut self.cx, &mut self.levels, &mut self.locals, term)
    }

    fn value(&self, term: TermId) -> Value {
        let env = self.locals.env().clone();
        ok(eval(&self.cx, &env, term))
    }

    fn same(&mut self, one: &Value, other: &Value) -> bool {
        let at = ConvAt {
            depth: self.locals.depth(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        ok(convert(
            &mut self.cx,
            &mut self.levels,
            at,
            one,
            other,
            &mut NoSolving,
        ))
        .is_equal()
    }
}

/// The term has the type `expected`, both under the scope.
fn has_type(mut s: Setup, scope: &[Local], term: TermId, expected: TermId) {
    let mut run = Run::of(&mut s, scope);
    let found = ok(run.ty(term));
    let expected = run.value(expected);
    assert!(
        run.same(&found, &expected),
        "the type is not the one expected"
    );
}

/// The term is a type.
fn is_a_type(mut s: Setup, scope: &[Local], term: TermId) {
    let mut run = Run::of(&mut s, scope);
    assert!(matches!(ok(run.ty(term)), Value::Sort(..)));
}

/// The term is refused as one that cannot be.
fn refused(mut s: Setup, scope: &[Local], term: TermId) {
    let mut run = Run::of(&mut s, scope);
    assert_eq!(run.ty(term).err(), Some(CoreError::Malformed));
}

// ---- arrays --------------------------------------------------------------

#[test]
fn an_array_of_a_type_of_class_many_is_a_type() {
    let mut s = setup();
    let four = s.m.b.nat_lit(4);
    let numbers = s.m.b.array(s.m.u64_ty, four);
    let two = s.m.b.nat_lit(2);
    let rows = s.m.b.array(numbers, two);
    is_a_type(s, &[], rows);
}

#[test]
fn an_array_of_a_type_of_class_one_is_a_type() {
    let mut s = setup();
    let two = s.m.b.nat_lit(2);
    let heaps = s.m.b.array(s.m.heap_ty, two);
    is_a_type(s, &[], heaps);
}

#[test]
fn an_array_length_that_is_no_nat_is_refused() {
    let mut s = setup();
    let two = s.m.b.u64_lit(2);
    let term = s.m.b.array(s.m.u64_ty, two);
    refused(s, &[], term);
}

// ---- lists ---------------------------------------------------------------

#[test]
fn a_list_has_the_list_type_of_its_elements() {
    let mut s = setup();
    let one = s.m.b.u64_lit(1);
    let two = s.m.b.u64_lit(2);
    let term = s.m.b.list(s.m.u64_ty, &[one, two]);
    let expected = s.m.list_of(s.m.u64_ty);
    has_type(s, &[], term, expected);
}

#[test]
fn a_list_with_an_element_of_another_type_is_refused() {
    let mut s = setup();
    let one = s.m.b.u64_lit(1);
    let two = s.m.b.nat_lit(2);
    let term = s.m.b.list(s.m.u64_ty, &[one, two]);
    refused(s, &[], term);
}

#[test]
fn a_repeat_has_the_list_type_of_its_element() {
    let mut s = setup();
    let zero = s.m.b.u64_lit(0);
    let four = s.m.b.nat_lit(4);
    let term = s.m.b.repeat(s.m.u64_ty, zero, four);
    let expected = s.m.list_of(s.m.u64_ty);
    has_type(s, &[], term, expected);
}

#[test]
fn a_repeat_whose_count_is_no_nat_is_refused() {
    let mut s = setup();
    let zero = s.m.b.u64_lit(0);
    let four = s.m.b.u64_lit(4);
    let term = s.m.b.repeat(s.m.u64_ty, zero, four);
    refused(s, &[], term);
}

// ---- const ---------------------------------------------------------------

#[test]
fn a_const_has_the_type_of_the_term_written() {
    let mut s = setup();
    let written = s.m.b.u64_lit(3);
    let value = s.m.b.u64_lit(3);
    let term = s.m.b.const_of(written, value);
    let expected = s.m.u64_ty;
    has_type(s, &[], term, expected);
}

#[test]
fn a_const_whose_value_form_has_another_type_is_refused() {
    let mut s = setup();
    let written = s.m.b.u64_lit(3);
    let value = s.m.b.nat_lit(3);
    let term = s.m.b.const_of(written, value);
    refused(s, &[], term);
}

// ---- one layout ------------------------------------------------------------

#[test]
fn two_types_have_one_layout_once_their_erased_indices_are_removed() {
    let mut s = setup();
    // Box(n: 0 Nat) { Box(item: u64) }
    let n = s.m.b.erased("n", s.m.nat_ty);
    let boxed = s.m.b.declare_type("Box", &[n], &[]);
    let item = s.m.b.binder(Mark::Many, "item", s.m.u64_ty);
    let _ = s.m.b.declare_ctor(boxed, "Box", &[item], &[]);
    let head = s.m.b.type_con(boxed);
    let one = s.m.b.nat_lit(1);
    let two = s.m.b.nat_lit(2);
    let first = s.m.b.app(head, &[one]);
    let second = s.m.b.app(head, &[two]);
    let four = s.m.b.nat_lit(4);
    let eight = s.m.b.nat_lit(8);
    let short = s.m.b.array(s.m.u64_ty, four);
    let long = s.m.b.array(s.m.u64_ty, eight);
    let mut run = Run::of(&mut s, &[]);
    let (first, second) = (run.value(first), run.value(second));
    let (short, long) = (run.value(short), run.value(long));
    let heap = run.value(s.m.heap_ty);
    let fits = |run: &mut Run, one: &Value, other: &Value| {
        ok(same_layout(
            &mut run.cx,
            &mut run.levels,
            &mut run.locals,
            one,
            other,
        ))
    };
    assert!(fits(&mut run, &first, &second));
    assert!(fits(&mut run, &short, &short));
    // Outside a `Ref` an array length is part of the layout.
    assert!(!fits(&mut run, &short, &long));
    assert!(!fits(&mut run, &first, &heap));
}

// ---- the walks of the other passes -------------------------------------------

#[test]
fn a_type_that_names_itself_in_the_length_of_an_array_is_refused() {
    let mut s = setup();
    // Odd = type { Odd(n: Nat, items: [u64; size(Odd)]) }, with `size` a
    // declared function from a type to a length.
    let sort = s.m.b.sort();
    let t = s.m.b.erased("T", sort);
    let size_ty = s.m.b.pi(&[t], s.m.nat_ty);
    let size = s.m.b.declare("size", size_ty);
    let odd = s.m.b.declare_type("Odd", &[], &[]);
    let head = s.m.b.type_con(odd);
    let size = s.m.b.global(size);
    let length = s.m.b.app(size, &[head]);
    let items = s.m.b.array(s.m.u64_ty, length);
    let items = s.m.b.binder(Mark::Many, "items", items);
    let _ = s.m.b.declare_ctor(odd, "Odd", &[items], &[]);
    let cx = s.m.b.take_cx();
    let mut info = CheckInfo::default();
    let errors = ok(positivity::check(&cx, &[odd], &mut info));
    assert_eq!(errors.len(), 1);
}

// ---- the parameters a layout depends on --------------------------------------

/// `Eq = type (T: Type, x: T, y: T)`, set as the builtin a fact is read
/// with, and the term `Eq(Nat, left, right)`.
fn nat_eq(s: &mut Setup, left: TermId, right: TermId) -> TermId {
    let sort = s.m.b.sort();
    let t = s.m.b.erased("T", sort);
    let x_ty = s.m.b.var(0);
    let x = s.m.b.erased("x", x_ty);
    let y_ty = s.m.b.var(1);
    let y = s.m.b.erased("y", y_ty);
    let eq =
        s.m.b
            .declare_type_of("Eq", &[t, x, y], &[], Some(Class::Zero));
    s.m.b.signature.builtins_mut().eq = Some(eq);
    let head = s.m.b.type_con(eq);
    s.m.b.app(head, &[s.m.nat_ty, left, right])
}

/// `name = type (n: 0 Nat) { mk(data: field) }`, with `field` under `n`.
fn sized_type(s: &mut Setup, name: &str, field: TermId) -> TypeConId {
    let n = s.m.b.erased("n", s.m.nat_ty);
    let id = s.m.b.declare_type(name, &[n], &[]);
    let data = s.m.b.binder(Mark::Many, "data", field);
    let _ = s.m.b.declare_ctor(id, "mk", &[data], &[]);
    id
}

/// `Buf = type (n: 0 Nat) { mk(data: [u64; n]) }`.
fn buf_type(s: &mut Setup) -> TypeConId {
    let n = s.m.b.var(0);
    let data = s.m.b.array(s.m.u64_ty, n);
    sized_type(s, "Buf", data)
}

/// The type applied to the arguments.
fn applied(s: &mut Setup, id: TypeConId, args: &[TermId]) -> TermId {
    let head = s.m.b.type_con(id);
    s.m.b.app(head, args)
}

/// Whether `one` and `other` have one layout under the scope.
fn one_layout(mut s: Setup, scope: &[Local], one: TermId, other: TermId) -> bool {
    let mut run = Run::of(&mut s, scope);
    let (one, other) = (run.value(one), run.value(other));
    ok(same_layout(
        &mut run.cx,
        &mut run.levels,
        &mut run.locals,
        &one,
        &other,
    ))
}

#[test]
fn a_parameter_that_sizes_an_array_is_part_of_the_layout() {
    let mut s = setup();
    let buf = buf_type(&mut s);
    let (four, eight) = (s.m.b.nat_lit(4), s.m.b.nat_lit(8));
    let short = applied(&mut s, buf, &[four]);
    let long = applied(&mut s, buf, &[eight]);
    assert!(!one_layout(s, &[], short, long));
}

#[test]
fn a_type_sized_by_equal_parameters_has_one_layout() {
    let mut s = setup();
    let buf = buf_type(&mut s);
    let (four, again) = (s.m.b.nat_lit(4), s.m.b.nat_lit(4));
    let one = applied(&mut s, buf, &[four]);
    let other = applied(&mut s, buf, &[again]);
    assert!(one_layout(s, &[], one, other));
}

#[test]
fn a_parameter_that_sizes_a_nested_type_is_part_of_the_layout() {
    let mut s = setup();
    // Wrap = type (n: 0 Nat) { mk(data: Buf(n)) }
    let buf = buf_type(&mut s);
    let n = s.m.b.var(0);
    let inner = applied(&mut s, buf, &[n]);
    let wrap = sized_type(&mut s, "Wrap", inner);
    let (four, eight) = (s.m.b.nat_lit(4), s.m.b.nat_lit(8));
    let short = applied(&mut s, wrap, &[four]);
    let long = applied(&mut s, wrap, &[eight]);
    assert!(!one_layout(s, &[], short, long));
}

#[test]
fn a_parameter_a_nested_type_does_not_size_is_no_part_of_the_layout() {
    let mut s = setup();
    // Tag = type (n: 0 Nat) { mk(data: u64) }; Held = type (n: 0 Nat) { mk(data: Tag(n)) }
    let data = s.m.u64_ty;
    let tag = sized_type(&mut s, "Tag", data);
    let n = s.m.b.var(0);
    let inner = applied(&mut s, tag, &[n]);
    let held = sized_type(&mut s, "Held", inner);
    let (four, eight) = (s.m.b.nat_lit(4), s.m.b.nat_lit(8));
    let short = applied(&mut s, held, &[four]);
    let long = applied(&mut s, held, &[eight]);
    assert!(one_layout(s, &[], short, long));
}

#[test]
fn a_length_decided_equal_by_a_fact_in_scope_has_one_layout() {
    let mut s = setup();
    // n: Nat, e: Eq(Nat, n, 4); Buf(n) and Buf(4)
    let buf = buf_type(&mut s);
    let (n, four) = (s.m.b.var(0), s.m.b.nat_lit(4));
    let fact = nat_eq(&mut s, n, four);
    let scope = [bound(s.m.nat_ty), bound(fact)];
    let n = s.m.b.var(1);
    let by_name = applied(&mut s, buf, &[n]);
    let four = s.m.b.nat_lit(4);
    let by_number = applied(&mut s, buf, &[four]);
    assert!(one_layout(s, &scope, by_name, by_number));
}

#[test]
fn a_length_no_fact_decides_has_no_one_layout() {
    let mut s = setup();
    let buf = buf_type(&mut s);
    let (n, five) = (s.m.b.var(0), s.m.b.nat_lit(5));
    let fact = nat_eq(&mut s, n, five);
    let scope = [bound(s.m.nat_ty), bound(fact)];
    let n = s.m.b.var(1);
    let by_name = applied(&mut s, buf, &[n]);
    let four = s.m.b.nat_lit(4);
    let by_number = applied(&mut s, buf, &[four]);
    assert!(!one_layout(s, &scope, by_name, by_number));
}

// ---- a field of class 0 by its type ------------------------------------------

/// `Proof = 0 type (n: 0 Nat)`, with no constructor, applied to the term.
fn proof_of(s: &mut Setup, n: TermId) -> TermId {
    let m = s.m.b.erased("m", s.m.nat_ty);
    let proof = s.m.b.declare_type_of("Proof", &[m], &[], Some(Class::Zero));
    applied(s, proof, &[n])
}

#[test]
fn a_field_of_class_zero_by_its_type_is_no_part_of_the_layout() {
    let mut s = setup();
    // Tagged = type (n: 0 Nat) { mk(item: u64, proof: Proof([u64; n])) },
    // whose second field has no `0` mark.
    let n = s.m.b.var(0);
    let proof = proof_of(&mut s, n);
    let tagged = s.m.b.erased("n", s.m.nat_ty);
    let tagged = s.m.b.declare_type("Tagged", &[tagged], &[]);
    let item = s.m.b.binder(Mark::Many, "item", s.m.u64_ty);
    let proof = s.m.b.binder(Mark::Many, "proof", proof);
    let _ = s.m.b.declare_ctor(tagged, "mk", &[item, proof], &[]);
    let (four, eight) = (s.m.b.nat_lit(4), s.m.b.nat_lit(8));
    let short = applied(&mut s, tagged, &[four]);
    let long = applied(&mut s, tagged, &[eight]);
    assert!(one_layout(s, &[], short, long));
}

#[test]
fn a_tuple_field_of_class_zero_by_its_type_is_no_part_of_the_layout() {
    let mut s = setup();
    // (item: u64, proof: Proof(4)) and (item: u64)
    let four = s.m.b.nat_lit(4);
    let proof = proof_of(&mut s, four);
    let item = s.m.b.binder(Mark::Many, "item", s.m.u64_ty);
    let proof = s.m.b.binder(Mark::Many, "proof", proof);
    let with_proof = s.m.b.tuple_ty(&[item, proof]);
    let item = s.m.b.binder(Mark::Many, "item", s.m.u64_ty);
    let bare = s.m.b.tuple_ty(&[item]);
    let item = s.m.b.binder(Mark::Many, "item", s.m.u64_ty);
    let heap = s.m.b.binder(Mark::Many, "heap", s.m.heap_ty);
    let other = s.m.b.tuple_ty(&[item, heap]);
    let mut run = Run::of(&mut s, &[]);
    let (with_proof, bare, other) = (run.value(with_proof), run.value(bare), run.value(other));
    let mut fits = |one: &Value, two: &Value| {
        ok(same_layout(
            &mut run.cx,
            &mut run.levels,
            &mut run.locals,
            one,
            two,
        ))
    };
    assert!(fits(&with_proof, &bare));
    assert!(!fits(&other, &bare));
}
