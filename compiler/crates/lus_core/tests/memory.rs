//! Cells and their twins (`lang.md` 2.10 and 4.6), typed on terms made by
//! hand with `lus_core::testing`.
//!
//! The fixture is the one `lus_core::testing::Memory` declares, with `Unit`,
//! the type of a write, and a record `Node(item: u64, 0 tag: Nat, next: u64)`
//! whose middle field is erased. Each test brings a scope of binders into
//! `Locals`, as a pass does, and asks the type of one term under them.

use lus_core::check::CheckInfo;
use lus_core::check::typing::{Locals, same_layout, type_of};
use lus_core::check::{ends, positivity, recursion};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Class, Ix, Mark, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::term::{LendKind, Place, Term, Written};
use lus_core::testing::Memory;
use lus_core::value::{Head, Value};

// ---- the fixture ------------------------------------------------------------

/// The memory fixture, with `Unit` and a record.
struct Setup {
    m: Memory,
    /// `Unit`, applied to nothing.
    unit_ty: TermId,
    /// `Node(item: u64, 0 tag: Nat, next: u64)`.
    node: TypeConId,
}

fn setup() -> Setup {
    let mut m = Memory::new();
    let unit = m.b.declare_type_of("Unit", &[], &[], Some(Class::Many));
    let _ = m.b.declare_ctor(unit, "unit", &[], &[]);
    m.b.signature.builtins_mut().unit = Some(unit);
    let unit_ty = m.b.type_con(unit);
    let node = m.b.declare_type("Node", &[], &[]);
    let item = m.b.binder(Mark::Many, "item", m.u64_ty);
    let tag = m.b.written(Written::Ghost, "tag", m.nat_ty);
    let next = m.b.binder(Mark::Many, "next", m.u64_ty);
    let _ = m.b.declare_ctor(node, "Node", &[item, tag, next], &[]);
    Setup { m, unit_ty, node }
}

/// One binder of a scope: its type under the binders before it, and the
/// place it is the twin of, when it is one.
struct Local {
    ty: TermId,
    twin: Option<Place>,
}

fn bound(ty: TermId) -> Local {
    Local { ty, twin: None }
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
            ok(run.locals.push_bound_twin(&run.cx, ty, local.twin, 0));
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

/// `a: Place, p: Ptr(elem, heap, whole, a)`, with `elem` under `a`.
fn pointer_scope(s: &mut Setup, elem: TermId) -> Vec<Local> {
    let alloc = s.m.b.var(0);
    let ptr = s.m.ptr_of(elem, s.m.heap, alloc);
    vec![bound(s.m.place_ty), bound(ptr)]
}

/// `nat: function (i: u64) -> Nat` and `Lt: function (m: Nat, n: Nat) ->
/// Type`, with no body, set as the builtins a bound is read with. The term
/// is `Lt(nat(i), n)` for an index `i` and a length `n`.
fn in_bounds(s: &mut Setup, index: TermId, len: TermId) -> TermId {
    let i = s.m.b.binder(Mark::Many, "i", s.m.u64_ty);
    let nat_ty = s.m.b.pi(&[i], s.m.nat_ty);
    let nat = s.m.b.declare("nat", nat_ty);
    let m = s.m.b.binder(Mark::Many, "m", s.m.nat_ty);
    let n = s.m.b.binder(Mark::Many, "n", s.m.nat_ty);
    let sort = s.m.b.sort();
    let lt_ty = s.m.b.pi(&[m, n], sort);
    let lt = s.m.b.declare("Lt", lt_ty);
    let builtins = s.m.b.signature.builtins_mut();
    builtins.nat_of_u64 = Some(nat);
    builtins.lt = Some(lt);
    let nat = s.m.b.global(nat);
    let number = s.m.b.app(nat, &[index]);
    let lt = s.m.b.global(lt);
    s.m.b.app(lt, &[number, len])
}

/// `x: u64, h: Heap, a: Place`.
fn plain_scope(s: &Setup) -> Vec<Local> {
    vec![bound(s.m.u64_ty), bound(s.m.heap_ty), bound(s.m.place_ty)]
}

// ---- the content of a pointer ------------------------------------------------

#[test]
fn the_content_of_a_pointer_is_a_cell_of_what_it_points_to() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let scope = pointer_scope(&mut s, elem);
    let p = s.m.b.cell(0);
    let term = s.m.b.val(p);
    let expected = s.m.cell_of(s.m.u64_ty);
    has_type(s, &scope, term, expected);
}

#[test]
fn the_content_of_a_pointer_to_an_array_is_a_list_of_cells() {
    let mut s = setup();
    let four = s.m.b.nat_lit(4);
    let array = s.m.b.array(s.m.u64_ty, four);
    let scope = pointer_scope(&mut s, array);
    let p = s.m.b.cell(0);
    let term = s.m.b.val(p);
    let cell = s.m.cell_of(s.m.u64_ty);
    let expected = s.m.list_of(cell);
    has_type(s, &scope, term, expected);
}

#[test]
fn the_content_of_a_reader_is_a_cell_of_what_it_reads() {
    let mut s = setup();
    // x: u64, r: ref u64 over x
    let x = s.m.b.cell(0);
    let reader = s.m.b.ref_ty(s.m.u64_ty, x);
    let scope = vec![bound(s.m.u64_ty), bound(reader)];
    let r = s.m.b.cell(0);
    let term = s.m.b.val(r);
    let expected = s.m.cell_of(s.m.u64_ty);
    has_type(s, &scope, term, expected);
}

#[test]
fn a_value_that_points_to_no_cell_has_no_content() {
    let mut s = setup();
    let scope = plain_scope(&s);
    let x = s.m.b.cell(2);
    let term = s.m.b.val(x);
    refused(s, &scope, term);
}

// ---- reads ---------------------------------------------------------------

#[test]
fn a_read_has_the_type_its_cell_holds() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let scope = pointer_scope(&mut s, elem);
    let p = s.m.b.cell(0);
    let pointee = s.m.b.val_place(p);
    let term = s.m.b.read(pointee);
    let expected = s.m.u64_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn a_read_of_a_local_has_its_type() {
    let mut s = setup();
    let scope = plain_scope(&s);
    let x = s.m.b.cell(2);
    let term = s.m.b.read(x);
    let expected = s.m.u64_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn a_read_through_what_is_no_pointer_is_refused() {
    let mut s = setup();
    let scope = plain_scope(&s);
    let x = s.m.b.cell(2);
    let through = s.m.b.val_place(x);
    let term = s.m.b.read(through);
    refused(s, &scope, term);
}

#[test]
fn a_read_of_an_identity_is_refused() {
    let mut s = setup();
    let scope = plain_scope(&s);
    let a = s.m.b.abstract_place(0);
    let term = s.m.b.read(a);
    refused(s, &scope, term);
}

#[test]
fn a_cell_of_an_array_holds_the_element_type() {
    let mut s = setup();
    let four = s.m.b.nat_lit(4);
    let array = s.m.b.array(s.m.u64_ty, four);
    let mut scope = pointer_scope(&mut s, array);
    scope.push(bound(s.m.u64_ty));
    // `in_bounds: Lt(nat(i), 4)`, the proof the index owes where it runs.
    let (i, four) = (s.m.b.var(0), s.m.b.nat_lit(4));
    let bound_ty = in_bounds(&mut s, i, four);
    scope.push(bound(bound_ty));
    // buf[i], with buf at index 2 and i at index 1
    let buf = s.m.b.cell(2);
    let content = s.m.b.val_place(buf);
    let i = s.m.b.var(1);
    let cell = s.m.b.index_place(content, i);
    let term = s.m.b.read(cell);
    let expected = s.m.u64_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn an_index_that_is_no_number_is_refused() {
    let mut s = setup();
    let four = s.m.b.nat_lit(4);
    let array = s.m.b.array(s.m.u64_ty, four);
    let mut scope = pointer_scope(&mut s, array);
    scope.push(bound(s.m.heap_ty));
    let buf = s.m.b.cell(1);
    let content = s.m.b.val_place(buf);
    let h = s.m.b.var(0);
    let cell = s.m.b.index_place(content, h);
    let term = s.m.b.read(cell);
    refused(s, &scope, term);
}

#[test]
fn an_index_into_what_is_no_array_is_refused() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let scope = pointer_scope(&mut s, elem);
    let p = s.m.b.cell(0);
    let content = s.m.b.val_place(p);
    let zero = s.m.b.u64_lit(0);
    let cell = s.m.b.index_place(content, zero);
    let term = s.m.b.read(cell);
    refused(s, &scope, term);
}

#[test]
fn a_field_of_a_record_in_a_cell_is_a_cell_of_the_field_type() {
    let mut s = setup();
    let node = s.m.b.type_con(s.node);
    let scope = pointer_scope(&mut s, node);
    let p = s.m.b.cell(0);
    let content = s.m.b.val_place(p);
    let next = s.m.b.proj_place(content, 2, "next");
    let term = s.m.b.read(next);
    let expected = s.m.u64_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn an_erased_field_names_no_cell() {
    let mut s = setup();
    let node = s.m.b.type_con(s.node);
    let scope = pointer_scope(&mut s, node);
    let p = s.m.b.cell(0);
    let content = s.m.b.val_place(p);
    let tag = s.m.b.proj_place(content, 1, "tag");
    let term = s.m.b.read(tag);
    refused(s, &scope, term);
}

// ---- writes --------------------------------------------------------------

#[test]
fn a_write_is_of_type_unit() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let scope = pointer_scope(&mut s, elem);
    let p = s.m.b.cell(0);
    let pointee = s.m.b.val_place(p);
    let seven = s.m.b.u64_lit(7);
    let term = s.m.b.write(pointee, seven);
    let expected = s.unit_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn a_write_of_the_wrong_type_is_refused() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let mut scope = pointer_scope(&mut s, elem);
    scope.push(bound(s.m.heap_ty));
    let p = s.m.b.cell(1);
    let pointee = s.m.b.val_place(p);
    let h = s.m.b.var(0);
    let term = s.m.b.write(pointee, h);
    refused(s, &scope, term);
}

/// `a: Place, q: Ptr(Ptr([u64; 4], heap, whole, a), heap, whole, a)`, then
/// one more binder of type `last`, a term under those two.
fn pointer_to_pointer(s: &mut Setup, last: TermId) -> Vec<Local> {
    let four = s.m.b.nat_lit(4);
    let array = s.m.b.array(s.m.u64_ty, four);
    let alloc = s.m.b.var(0);
    let inner = s.m.ptr_of(array, s.m.heap, alloc);
    let alloc = s.m.b.var(0);
    let outer = s.m.ptr_of(inner, s.m.heap, alloc);
    vec![bound(s.m.place_ty), bound(outer), bound(last)]
}

#[test]
fn a_write_may_change_the_type_of_a_cell_and_keep_its_layout() {
    let mut s = setup();
    // The new pointer points to an array of another length: behind a `Ptr`
    // a length is no part of the layout.
    let eight = s.m.b.nat_lit(8);
    let array = s.m.b.array(s.m.u64_ty, eight);
    let alloc = s.m.b.var(1);
    let longer = s.m.ptr_of(array, s.m.heap, alloc);
    let scope = pointer_to_pointer(&mut s, longer);
    let q = s.m.b.cell(1);
    let pointee = s.m.b.val_place(q);
    let fresh = s.m.b.var(0);
    let term = s.m.b.write(pointee, fresh);
    let expected = s.unit_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn a_write_that_changes_the_layout_is_refused() {
    let mut s = setup();
    let alloc = s.m.b.var(1);
    let other = s.m.ptr_of(s.m.heap_ty, s.m.heap, alloc);
    let scope = pointer_to_pointer(&mut s, other);
    let q = s.m.b.cell(1);
    let pointee = s.m.b.val_place(q);
    let fresh = s.m.b.var(0);
    let term = s.m.b.write(pointee, fresh);
    refused(s, &scope, term);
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
fn an_array_of_a_ghost_type_is_refused() {
    let mut s = setup();
    let two = s.m.b.nat_lit(2);
    let term = s.m.b.array(s.m.region_ty, two);
    refused(s, &[], term);
}

#[test]
fn an_array_length_that_is_no_nat_is_refused() {
    let mut s = setup();
    let two = s.m.b.u64_lit(2);
    let term = s.m.b.array(s.m.u64_ty, two);
    refused(s, &[], term);
}

// ---- lends ---------------------------------------------------------------

#[test]
fn a_lend_type_names_a_cell_of_its_type() {
    for kind in [LendKind::Ref, LendKind::Mut] {
        let mut s = setup();
        let scope = plain_scope(&s);
        let x = s.m.b.cell(2);
        let term = match kind {
            LendKind::Ref => s.m.b.ref_ty(s.m.u64_ty, x),
            LendKind::Mut => s.m.b.mut_ty(s.m.u64_ty, x),
        };
        is_a_type(s, &scope, term);
    }
}

#[test]
fn a_lend_type_over_a_cell_of_another_type_is_refused() {
    for kind in [LendKind::Ref, LendKind::Mut] {
        let mut s = setup();
        let scope = plain_scope(&s);
        let x = s.m.b.cell(2);
        let term = match kind {
            LendKind::Ref => s.m.b.ref_ty(s.m.heap_ty, x),
            LendKind::Mut => s.m.b.mut_ty(s.m.heap_ty, x),
        };
        refused(s, &scope, term);
    }
}

#[test]
fn a_lend_type_over_an_identity_takes_any_type() {
    let mut s = setup();
    let scope = plain_scope(&s);
    let a = s.m.b.abstract_place(0);
    let term = s.m.b.mut_ty(s.m.heap_ty, a);
    is_a_type(s, &scope, term);
}

#[test]
fn an_identity_that_is_no_place_is_refused() {
    let mut s = setup();
    let scope = plain_scope(&s);
    let x = s.m.b.abstract_place(2);
    let term = s.m.b.ref_ty(s.m.u64_ty, x);
    refused(s, &scope, term);
}

#[test]
fn a_lend_has_the_lend_type_of_its_place() {
    for kind in [LendKind::Ref, LendKind::Mut] {
        let mut s = setup();
        let scope = plain_scope(&s);
        let x = s.m.b.cell(2);
        let term = s.m.b.lend(kind, x);
        let expected = match kind {
            LendKind::Ref => s.m.b.ref_ty(s.m.u64_ty, x),
            LendKind::Mut => s.m.b.mut_ty(s.m.u64_ty, x),
        };
        has_type(s, &scope, term, expected);
    }
}

#[test]
fn a_lend_names_its_own_cell_and_not_another() {
    let mut s = setup();
    // x: u64, y: u64: `ref x` is no reader of `y`.
    let scope = vec![bound(s.m.u64_ty), bound(s.m.u64_ty)];
    let x = s.m.b.cell(1);
    let y = s.m.b.cell(0);
    let term = s.m.b.lend(LendKind::Ref, x);
    let other = s.m.b.ref_ty(s.m.u64_ty, y);
    let mut run = Run::of(&mut s, &scope);
    let found = ok(run.ty(term));
    let other = run.value(other);
    assert!(!run.same(&found, &other));
}

#[test]
fn a_lend_of_an_identity_is_refused() {
    let mut s = setup();
    let scope = plain_scope(&s);
    let a = s.m.b.abstract_place(0);
    let term = s.m.b.lend(LendKind::Ref, a);
    refused(s, &scope, term);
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

// ---- the out twin of a writer ---------------------------------------------

/// `function (a: Place, m: mut lent over a) -> (m_out: out)`, the out twin
/// being the twin of `m.val`.
fn with_out_twin(s: &mut Setup, lent: TermId, out: TermId) -> TermId {
    let a = s.m.b.erased("a", s.m.place_ty);
    let at = s.m.b.abstract_place(0);
    let writer = s.m.b.mut_ty(lent, at);
    let m = s.m.b.binder(Mark::One, "m", writer);
    let cell = s.m.b.cell(0);
    let twin = Place::Val(cell);
    let m_out = s.m.b.twin("m_out", out, twin);
    let result = s.m.b.tuple_ty(&[m_out]);
    s.m.b.pi(&[a, m], result)
}

#[test]
fn a_writer_leaves_the_type_its_out_twin_holds() {
    let mut s = setup();
    let out = s.m.cell_of(s.m.u64_ty);
    let elem = s.m.u64_ty;
    let term = with_out_twin(&mut s, elem, out);
    is_a_type(s, &[], term);
}

#[test]
fn an_out_twin_of_another_layout_is_refused() {
    let mut s = setup();
    let out = s.m.cell_of(s.m.heap_ty);
    let elem = s.m.u64_ty;
    let term = with_out_twin(&mut s, elem, out);
    refused(s, &[], term);
}

#[test]
fn an_out_twin_may_point_to_an_array_of_another_length() {
    let mut s = setup();
    // mut Ptr([u64; 4], heap, whole, a) -> Ptr([u64; 8], heap, whole, a)
    let four = s.m.b.nat_lit(4);
    let short = s.m.b.array(s.m.u64_ty, four);
    let alloc = s.m.b.var(0);
    let lent = s.m.ptr_of(short, s.m.heap, alloc);
    let eight = s.m.b.nat_lit(8);
    let long = s.m.b.array(s.m.u64_ty, eight);
    // Under `a` and `m`.
    let alloc = s.m.b.var(1);
    let left = s.m.ptr_of(long, s.m.heap, alloc);
    let out = s.m.cell_of(left);
    let term = with_out_twin(&mut s, lent, out);
    is_a_type(s, &[], term);
}

#[test]
fn an_out_twin_that_takes_the_pointer_out_is_refused() {
    let mut s = setup();
    // mut Ptr(u64, heap, whole, a) -> u64
    let alloc = s.m.b.var(0);
    let lent = s.m.ptr_of(s.m.u64_ty, s.m.heap, alloc);
    let out = s.m.cell_of(s.m.u64_ty);
    let term = with_out_twin(&mut s, lent, out);
    refused(s, &[], term);
}

#[test]
fn an_out_twin_of_an_array_with_another_element_is_refused() {
    let mut s = setup();
    // mut [u64; 4] -> [Heap; 4]: the out twin of an array is a list of cells
    // of the element each cell is left with.
    let four = s.m.b.nat_lit(4);
    let lent = s.m.b.array(s.m.u64_ty, four);
    let cell = s.m.cell_of(s.m.heap_ty);
    let out = s.m.list_of(cell);
    let term = with_out_twin(&mut s, lent, out);
    refused(s, &[], term);
}

#[test]
fn an_out_twin_of_an_array_is_a_list_of_cells_of_its_element() {
    let mut s = setup();
    let four = s.m.b.nat_lit(4);
    let lent = s.m.b.array(s.m.u64_ty, four);
    let cell = s.m.cell_of(s.m.u64_ty);
    let out = s.m.list_of(cell);
    let term = with_out_twin(&mut s, lent, out);
    is_a_type(s, &[], term);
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
    // Outside a `Ptr` an array length is part of the layout.
    assert!(!fits(&mut run, &short, &long));
    assert!(!fits(&mut run, &first, &heap));
}

// ---- twins in the scope ----------------------------------------------------

#[test]
fn the_twin_of_a_pointer_is_its_content_in_the_scope() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let mut scope = pointer_scope(&mut s, elem);
    // p_in: Cell(u64), the twin of p.val
    let cell = s.m.cell_of(s.m.u64_ty);
    let p = s.m.b.cell(0);
    scope.push(Local {
        ty: cell,
        twin: Some(Place::Val(p)),
    });
    let p = s.m.b.cell(1);
    let content = s.m.b.val(p);
    let run = Run::of(&mut s, &scope);
    let found = run.value(content);
    assert!(
        matches!(found, Value::Rigid(Head::Var(level), ref spine) if level.0 == 2 && spine.is_empty())
    );
}

#[test]
fn a_twin_binding_makes_a_full_cell_read_as_its_value() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let scope = pointer_scope(&mut s, elem);
    let cell = s.m.cell_of(s.m.u64_ty);
    let seven = s.m.b.u64_lit(7);
    let full = s.m.init_of(s.m.u64_ty, seven);
    let p = s.m.b.cell(0);
    // After the binding the scope holds one more binder, so `p` is at 1.
    let p_after = s.m.b.cell(1);
    let pointee_after = s.m.b.val_place(p_after);
    let read = s.m.b.read(pointee_after);
    let mut run = Run::of(&mut s, &scope);
    let env = run.locals.env().clone();
    let full = ok(eval(&run.cx, &env, full));
    let ty = ok(eval(&run.cx, &env, cell));
    ok(run
        .locals
        .push_defined_twin(&run.cx, ty, full, Some(Place::Val(p)), 0));
    let found = run.value(read);
    assert!(matches!(found, Value::U64(7)));
}

#[test]
fn a_twin_binding_is_seen_by_the_type_of_what_follows_it() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let scope = pointer_scope(&mut s, elem);
    let cell = s.m.cell_of(s.m.u64_ty);
    let seven = s.m.b.u64_lit(7);
    let full = s.m.init_of(s.m.u64_ty, seven);
    let p = s.m.b.cell(0);
    // twin p.val = .Init(7); p.val, which is the twin, a `Cell(u64)`
    let p_after = s.m.b.cell(1);
    let content = s.m.b.val(p_after);
    let term = s.m.b.twin_let(Place::Val(p), cell, full, content);
    let expected = s.m.cell_of(s.m.u64_ty);
    has_type(s, &scope, term, expected);
}

#[test]
fn a_place_on_a_variable_out_of_scope_is_an_error_and_not_a_panic() {
    let mut s = setup();
    let far = s.m.b.place(Place::Cell(Ix(9)));
    let term = s.m.b.read(far);
    let mut run = Run::of(&mut s, &[]);
    assert_eq!(run.ty(term).err(), Some(CoreError::BadId));
}

// ---- the walks of the other passes -------------------------------------------

#[test]
fn a_type_may_hold_itself_in_an_array_and_behind_a_lend() {
    let mut s = setup();
    // Tree = type { Node(kids: [Tree; 2]) }
    let tree = s.m.b.declare_type("Tree", &[], &[]);
    let head = s.m.b.type_con(tree);
    let two = s.m.b.nat_lit(2);
    let kids = s.m.b.array(head, two);
    let kids = s.m.b.binder(Mark::Many, "kids", kids);
    let _ = s.m.b.declare_ctor(tree, "Node", &[kids], &[]);
    // Cursor = type { Cursor(a: 0 Place, at: ref Cursor over a) }
    let cursor = s.m.b.declare_type("Cursor", &[], &[]);
    let a = s.m.b.erased("a", s.m.place_ty);
    let head = s.m.b.type_con(cursor);
    let over = s.m.b.abstract_place(0);
    let at = s.m.b.ref_ty(head, over);
    let at = s.m.b.binder(Mark::Many, "at", at);
    let _ = s.m.b.declare_ctor(cursor, "Cursor", &[a, at], &[]);
    let cx = s.m.b.take_cx();
    let mut info = CheckInfo::default();
    let errors = ok(positivity::check(&cx, &[tree, cursor], &mut info));
    assert_eq!(errors, Vec::new());
}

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

#[test]
fn the_recursion_check_walks_a_write_and_a_read() {
    let mut s = setup();
    // function (a: 0 Place, p: Ptr(u64, heap, whole, a)) { p.val = p.val }
    let a = s.m.b.erased("a", s.m.place_ty);
    let alloc = s.m.b.var(0);
    let ptr = s.m.ptr_of(s.m.u64_ty, s.m.heap, alloc);
    let p = s.m.b.binder(Mark::Many, "p", ptr);
    let cell = s.m.b.cell(0);
    let pointee = s.m.b.val_place(cell);
    let read = s.m.b.read(pointee);
    let write = s.m.b.write(pointee, read);
    let body = s.m.b.lam(&[a, p], write);
    let levels = s.m.b.level_graph();
    let mut levels = levels;
    let mut cx = s.m.b.take_cx();
    let errors = ok(recursion::check_term(&mut cx, &mut levels, body));
    assert_eq!(errors, Vec::new());
}

#[test]
fn what_may_not_end_is_found_inside_the_memory_terms() {
    let mut s = setup();
    // spin, which may not end, as an element, as a written value and as an
    // index.
    let spin = s.m.b.declare("spin", s.m.u64_ty);
    let element = s.m.b.add_at(Term::Global(spin), Origin(7));
    let list = s.m.b.list(s.m.u64_ty, &[element]);
    let written = s.m.b.add_at(Term::Global(spin), Origin(8));
    let cell = s.m.b.cell(0);
    let pointee = s.m.b.val_place(cell);
    let write = s.m.b.write(pointee, written);
    let index = s.m.b.add_at(Term::Global(spin), Origin(9));
    let cell = s.m.b.cell(0);
    let content = s.m.b.val_place(cell);
    let at = s.m.b.index_place(content, index);
    let read = s.m.b.read(at);
    let mut may_not_end = vec![false; spin.index() as usize + 1];
    if let Some(slot) = may_not_end.get_mut(spin.index() as usize) {
        *slot = true;
    }
    let info = CheckInfo {
        may_not_end,
        ..CheckInfo::default()
    };
    let store = &s.m.b.store;
    let signature = &s.m.b.signature;
    assert_eq!(
        ok(ends::term_may_not_end(store, &info, list)),
        Some(Origin(7))
    );
    assert_eq!(
        ok(ends::term_may_not_end(store, &info, write)),
        Some(Origin(8))
    );
    assert_eq!(
        ok(ends::term_may_not_end(store, &info, read)),
        Some(Origin(9))
    );
    let found = ok(ends::runtime_may_not_end_at(
        store, signature, &info, read, 0,
    ));
    assert_eq!(found, Some(Origin(9)));
}

// ---- the time of a stuck read ------------------------------------------------

/// `a: Place, p: Ptr(u64, heap, whole, a), t: Cell(u64)`, with `t` a twin of
/// `p.deref` whose content nothing knows.
fn unknown_twin_scope(s: &mut Setup) -> Vec<Local> {
    let elem = s.m.u64_ty;
    let mut scope = pointer_scope(s, elem);
    let cell = s.m.cell_of(s.m.u64_ty);
    let p = s.m.b.cell(0);
    scope.push(Local {
        ty: cell,
        twin: Some(Place::Val(p)),
    });
    scope
}

/// `read p.deref`, with `p` the binder `back` places out.
fn read_pointee(s: &mut Setup, back: u32) -> TermId {
    let p = s.m.b.cell(back);
    let pointee = s.m.b.val_place(p);
    s.m.b.read(pointee)
}

/// A fresh twin of `p.deref` whose content nothing knows, with `p` the
/// binder `back` places out: its type and its place, made before the store
/// moves into the run.
fn unknown_twin(s: &mut Setup, back: u32) -> (TermId, Place) {
    let cell = s.m.cell_of(s.m.u64_ty);
    let p = s.m.b.cell(back);
    (cell, Place::Val(p))
}

/// The twin bound on top of the scope.
fn rebind(run: &mut Run, (cell, place): (TermId, Place)) {
    let env = run.locals.env().clone();
    let ty = ok(eval(&run.cx, &env, cell));
    ok(run.locals.push_bound_twin(&run.cx, ty, Some(place), 0));
}

/// A binder of type `u64` on top of the scope, which is no twin.
fn bind_plain(s: &Setup, run: &mut Run) {
    let env = run.locals.env().clone();
    let ty = ok(eval(&run.cx, &env, s.m.u64_ty));
    let _ = run.locals.push_bound(ty);
}

#[test]
fn two_reads_of_a_cell_rebound_between_them_are_not_one_value() {
    let mut s = setup();
    let scope = unknown_twin_scope(&mut s);
    let before = read_pointee(&mut s, 1);
    let after = read_pointee(&mut s, 2);
    let twin = unknown_twin(&mut s, 1);
    let mut run = Run::of(&mut s, &scope);
    let first = run.value(before);
    rebind(&mut run, twin);
    let second = run.value(after);
    assert!(!run.same(&first, &second));
}

#[test]
fn two_reads_of_a_cell_under_one_twin_are_one_value() {
    let mut s = setup();
    let scope = unknown_twin_scope(&mut s);
    let before = read_pointee(&mut s, 1);
    let after = read_pointee(&mut s, 2);
    let mut run = Run::of(&mut s, &scope);
    let first = run.value(before);
    bind_plain(&s, &mut run);
    let second = run.value(after);
    assert!(run.same(&first, &second));
}

#[test]
fn two_reads_of_a_cell_with_no_twin_are_one_value() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let scope = pointer_scope(&mut s, elem);
    let before = read_pointee(&mut s, 0);
    let after = read_pointee(&mut s, 1);
    let mut run = Run::of(&mut s, &scope);
    let first = run.value(before);
    bind_plain(&s, &mut run);
    let second = run.value(after);
    assert!(run.same(&first, &second));
}

#[test]
fn a_read_before_the_first_twin_is_not_a_read_after_it() {
    let mut s = setup();
    let elem = s.m.u64_ty;
    let scope = pointer_scope(&mut s, elem);
    let before = read_pointee(&mut s, 0);
    let after = read_pointee(&mut s, 1);
    let twin = unknown_twin(&mut s, 0);
    let mut run = Run::of(&mut s, &scope);
    let first = run.value(before);
    rebind(&mut run, twin);
    let second = run.value(after);
    assert!(!run.same(&first, &second));
}

#[test]
fn two_contents_through_a_pointer_rebound_between_them_are_not_one_value() {
    let mut s = setup();
    // a: Place, pp: Ptr(Ptr(u64, heap, whole, a), heap, whole, a); then
    // `pp.deref.deref` before and after a twin of `pp.deref` nothing knows.
    let alloc = s.m.b.var(0);
    let inner = s.m.ptr_of(s.m.u64_ty, s.m.heap, alloc);
    let alloc = s.m.b.var(0);
    let outer = s.m.ptr_of(inner, s.m.heap, alloc);
    let scope = [bound(s.m.place_ty), bound(outer)];
    let through = |s: &mut Setup, back: u32| {
        let pp = s.m.b.cell(back);
        let pointee = s.m.b.val_place(pp);
        s.m.b.val(pointee)
    };
    let before = through(&mut s, 0);
    let also = through(&mut s, 0);
    let after = through(&mut s, 1);
    // The twin of `pp.deref`, a cell of the inner pointer, under [a, pp].
    let alloc = s.m.b.var(1);
    let inner = s.m.ptr_of(s.m.u64_ty, s.m.heap, alloc);
    let cell = s.m.cell_of(inner);
    let pp = s.m.b.cell(0);
    let twin = (cell, Place::Val(pp));
    let mut run = Run::of(&mut s, &scope);
    let first = run.value(before);
    let again = run.value(also);
    assert!(run.same(&first, &again));
    rebind(&mut run, twin);
    // Both stay stuck: the new twin holds the pointer, not what it points to.
    let second = run.value(after);
    assert!(matches!(second, Value::Rigid(Head::Memory(_), _)));
    assert!(!run.same(&first, &second));
}

/// `Eq: function (T: Type, x: T, y: T) -> Type`, declared with no body.
fn eq_global(s: &mut Setup) -> TermId {
    let sort = s.m.b.sort();
    let t = s.m.b.erased("T", sort);
    let x_ty = s.m.b.var(0);
    let x = s.m.b.binder(Mark::Many, "x", x_ty);
    let y_ty = s.m.b.var(1);
    let y = s.m.b.binder(Mark::Many, "y", y_ty);
    let sort = s.m.b.sort();
    let eq_ty = s.m.b.pi(&[t, x, y], sort);
    let eq = s.m.b.declare("Eq", eq_ty);
    s.m.b.global(eq)
}

#[test]
fn a_fact_on_a_read_is_not_carried_past_a_new_twin() {
    let mut s = setup();
    let eq = eq_global(&mut s);
    let mut scope = unknown_twin_scope(&mut s);
    // h: Eq(u64, read p.deref, 0)
    let read = read_pointee(&mut s, 1);
    let zero = s.m.b.u64_lit(0);
    let fact = s.m.b.app(eq, &[s.m.u64_ty, read, zero]);
    scope.push(bound(fact));
    let h_now = s.m.b.var(0);
    let h_later = s.m.b.var(1);
    let read_now = read_pointee(&mut s, 2);
    let fact_now = s.m.b.app(eq, &[s.m.u64_ty, read_now, zero]);
    let read_later = read_pointee(&mut s, 3);
    let fact_later = s.m.b.app(eq, &[s.m.u64_ty, read_later, zero]);
    let twin = unknown_twin(&mut s, 2);
    let mut run = Run::of(&mut s, &scope);
    // Under the same twin the fact is about the read.
    let found = ok(run.ty(h_now));
    let expected = run.value(fact_now);
    assert!(run.same(&found, &expected));
    rebind(&mut run, twin);
    let found = ok(run.ty(h_later));
    let expected = run.value(fact_later);
    assert!(!run.same(&found, &expected));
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
fn a_write_of_a_longer_buffer_into_a_shorter_one_is_refused() {
    let mut s = setup();
    // `a: Place, p: Ptr(Buf(4), heap, whole, a), v: Buf(8)`; `p.deref = v`
    let buf = buf_type(&mut s);
    let four = s.m.b.nat_lit(4);
    let short = applied(&mut s, buf, &[four]);
    let mut scope = pointer_scope(&mut s, short);
    let eight = s.m.b.nat_lit(8);
    let long = applied(&mut s, buf, &[eight]);
    scope.push(bound(long));
    let p = s.m.b.cell(1);
    let pointee = s.m.b.val_place(p);
    let v = s.m.b.var(0);
    let term = s.m.b.write(pointee, v);
    refused(s, &scope, term);
}

#[test]
fn a_write_of_a_buffer_of_the_same_length_is_of_type_unit() {
    let mut s = setup();
    let buf = buf_type(&mut s);
    let four = s.m.b.nat_lit(4);
    let short = applied(&mut s, buf, &[four]);
    let mut scope = pointer_scope(&mut s, short);
    let again = s.m.b.nat_lit(4);
    let same = applied(&mut s, buf, &[again]);
    scope.push(bound(same));
    let p = s.m.b.cell(1);
    let pointee = s.m.b.val_place(p);
    let v = s.m.b.var(0);
    let term = s.m.b.write(pointee, v);
    let expected = s.unit_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn a_parameter_that_sizes_an_array_behind_a_pointer_is_no_part_of_the_layout() {
    let mut s = setup();
    // Far = type (a: 0 Place, n: 0 Nat) { mk(data: Ptr([u64; n], heap, whole, a)) }
    let a = s.m.b.erased("a", s.m.place_ty);
    let n = s.m.b.erased("n", s.m.nat_ty);
    let far = s.m.b.declare_type("Far", &[a, n], &[]);
    let (n, alloc) = (s.m.b.var(0), s.m.b.var(1));
    let array = s.m.b.array(s.m.u64_ty, n);
    let data = s.m.ptr_of(array, s.m.heap, alloc);
    let data = s.m.b.binder(Mark::Many, "data", data);
    let _ = s.m.b.declare_ctor(far, "mk", &[data], &[]);
    let scope = [bound(s.m.place_ty)];
    let (four, eight) = (s.m.b.nat_lit(4), s.m.b.nat_lit(8));
    let a = s.m.b.var(0);
    let short = applied(&mut s, far, &[a, four]);
    let long = applied(&mut s, far, &[a, eight]);
    assert!(one_layout(s, &scope, short, long));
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

// ---- the bound of an index ---------------------------------------------------

/// `n: Nat, a: Place, p: Ptr([u64; n], heap, whole, a), i: u64,
/// e: fact, h: Lt(nat(i), 4)`, with `fact` under the first four, and the
/// read `p.deref[i]`.
fn bound_by_a_fact(s: &mut Setup, fact: impl Fn(&mut Setup) -> TermId) -> (Vec<Local>, TermId) {
    let n = s.m.b.var(1);
    let array = s.m.b.array(s.m.u64_ty, n);
    let alloc = s.m.b.var(0);
    let ptr = s.m.ptr_of(array, s.m.heap, alloc);
    let fact = fact(s);
    let (i, four) = (s.m.b.var(1), s.m.b.nat_lit(4));
    let bound_ty = in_bounds(s, i, four);
    let scope = vec![
        bound(s.m.nat_ty),
        bound(s.m.place_ty),
        bound(ptr),
        bound(s.m.u64_ty),
        bound(fact),
        bound(bound_ty),
    ];
    let p = s.m.b.cell(3);
    let content = s.m.b.val_place(p);
    let i = s.m.b.var(2);
    let cell = s.m.b.index_place(content, i);
    (scope, s.m.b.read(cell))
}

#[test]
fn a_bound_by_a_length_decided_equal_to_the_array_length_counts() {
    let mut s = setup();
    let (scope, term) = bound_by_a_fact(&mut s, |s| {
        let (n, four) = (s.m.b.var(3), s.m.b.nat_lit(4));
        nat_eq(s, n, four)
    });
    let expected = s.m.u64_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn a_bound_by_a_length_decided_equal_the_other_way_counts() {
    let mut s = setup();
    let (scope, term) = bound_by_a_fact(&mut s, |s| {
        let (n, four) = (s.m.b.var(3), s.m.b.nat_lit(4));
        nat_eq(s, four, n)
    });
    let expected = s.m.u64_ty;
    has_type(s, &scope, term, expected);
}

#[test]
fn a_bound_by_a_length_nothing_decides_equal_is_refused() {
    let mut s = setup();
    let (scope, term) = bound_by_a_fact(&mut s, |s| {
        let (n, five) = (s.m.b.var(3), s.m.b.nat_lit(5));
        nat_eq(s, n, five)
    });
    refused(s, &scope, term);
}
