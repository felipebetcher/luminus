//! The content discipline (`lang.md` 2.10, 4.2), on terms made by hand with
//! `lus_core::testing`.
//!
//! Each test builds the body of one function as the elaborator would build
//! it, with the twin bound after each operation, and reads what the pass
//! says: the code and the line of each error, or the fault of a twin the
//! operation beside it does not prescribe. An origin is the line a term would
//! stand on. Each refusal has a control beside it that passes.

use lus_core::check::CheckError;
use lus_core::check::contents::{Full, check_body};
use lus_core::check::typing::Locals;
use lus_core::error::CoreError;
use lus_core::eval::Cx;
use lus_core::ids::{Class, CtorId, GlobalId, Ix, Mark, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::term::{Binder, LetData, Place, Term, Written};
use lus_core::testing::Memory;
use lus_core::value::{Head, Value};

// ---- the fixture ----------------------------------------------------------------

/// The memory fixture, with `Unit`, the region `stack`, and a record
/// `Node(item: u64, next: u64)`.
struct Setup {
    m: Memory,
    unit_ty: TermId,
    unit_value: CtorId,
    node: TypeConId,
    stack: GlobalId,
}

fn setup() -> Setup {
    let mut m = Memory::new();
    let unit = m.b.declare_type_of("Unit", &[], &[], Some(Class::Many));
    let unit_value = m.b.declare_ctor(unit, "unit", &[], &[]);
    m.b.signature.builtins_mut().unit = Some(unit);
    let unit_ty = m.b.type_con(unit);
    let node = m.b.declare_type("Node", &[], &[]);
    let item = m.b.binder(Mark::Many, "item", m.u64_ty);
    let next = m.b.binder(Mark::Many, "next", m.u64_ty);
    let _ = m.b.declare_ctor(node, "Node", &[item, next], &[]);
    let stack = m.b.declare("stack", m.region_ty);
    m.b.signature.builtins_mut().stack = Some(stack);
    Setup {
        m,
        unit_ty,
        unit_value,
        node,
        stack,
    }
}

/// A term standing on a line.
fn at(s: &mut Setup, term: Term, line: u32) -> TermId {
    s.m.b.add_at(term, Origin(line))
}

/// `name: ty = value;` then `body`, with the mark written on it.
fn let_of(
    s: &mut Setup,
    written: Written,
    name: &str,
    ty: TermId,
    value: TermId,
    body: TermId,
) -> TermId {
    let name = s.m.b.name(name);
    let id = s.m.b.store.add_let(LetData {
        name,
        ty,
        written,
        twin_of: None,
        value,
        body,
    });
    s.m.b.add(Term::Let(id))
}

fn let_in(s: &mut Setup, name: &str, ty: TermId, value: TermId, body: TermId) -> TermId {
    let_of(s, Written::None, name, ty, value, body)
}

/// The twin of `place` bound to `value`, then `body`.
fn twin(s: &mut Setup, place: Place, ty: TermId, value: TermId, body: TermId) -> TermId {
    s.m.b.twin_let(place, ty, value, body)
}

/// The twin of `place`, a cell of `elem`, bound to `value`, then `body`.
fn twin_cell(s: &mut Setup, place: Place, elem: TermId, value: TermId, body: TermId) -> TermId {
    let ty = s.m.cell_of(elem);
    s.m.b.twin_let(place, ty, value, body)
}

/// `Val` of the local at `ix`, as a place: the cell it points to.
fn pointee(s: &mut Setup, ix: u32) -> Place {
    Place::Val(s.m.b.cell(ix))
}

/// `a: 0 Place, p: Ptr(elem, heap, whole, a)`.
fn pointer_params(s: &mut Setup, elem: TermId, region: GlobalId) -> Vec<Binder> {
    let a = s.m.b.written(Written::Ghost, "a", s.m.place_ty);
    let alloc = s.m.b.var(0);
    let ptr = s.m.ptr_of(elem, region, alloc);
    let p = s.m.b.written(Written::None, "p", ptr);
    vec![a, p]
}

/// The same with the twin of `p.deref` after them, a variable no fact
/// knows.
fn twinned_params(s: &mut Setup, elem: TermId) -> Vec<Binder> {
    let mut params = pointer_params(s, elem, s.m.heap);
    let content = s.m.cell_of(elem);
    let place = pointee(s, 0);
    params.push(s.m.b.twin("p_in", content, place));
    params
}

/// A decision that finds nothing full.
fn nothing() -> Box<Full<'static>> {
    Box::new(|_: &mut Cx, _: &mut LevelGraph, _: &mut Locals, _: &Value| Ok(false))
}

/// A decision that finds full every content that is a variable: the one a
/// parameter's twin is, full on entry.
fn variables() -> Box<Full<'static>> {
    Box::new(
        |_: &mut Cx, _: &mut LevelGraph, _: &mut Locals, content: &Value| {
            Ok(matches!(content, Value::Rigid(Head::Var(_), spine) if spine.is_empty()))
        },
    )
}

/// What the pass gives for a body, under the decision.
fn run(
    s: Setup,
    global: Option<GlobalId>,
    body: TermId,
    full: &Full<'_>,
) -> Result<Vec<CheckError>, CoreError> {
    let mut s = s;
    let mut levels = s.m.b.level_graph();
    let mut cx = s.m.b.take_cx();
    check_body(&mut cx, &mut levels, global, body, full)
}

/// Each error as its code and the line it stands on.
fn found(s: Setup, body: TermId, full: &Full<'_>) -> Vec<(u16, u32)> {
    match run(s, None, body, full) {
        Ok(errors) => errors
            .iter()
            .map(|error| (error.code.number(), error.origin.0))
            .collect(),
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The codes of the errors, under a decision that finds nothing full. A
/// twin no operation prescribes is a content the pass does not follow: it
/// says so, as what is not built, and goes on.
fn codes(s: Setup, body: TermId) -> Vec<u16> {
    match run(s, None, body, &*nothing()) {
        Ok(errors) => errors.iter().map(|error| error.code.number()).collect(),
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The body is a term that cannot be: an operation whose twin is not bound
/// again before the next statement.
fn malformed(s: Setup, body: TermId) {
    assert_eq!(
        run(s, None, body, &*nothing()).err(),
        Some(CoreError::Malformed)
    );
}

// ---- reads -------------------------------------------------------------------

/// `x = p.deref;` with the twin `.Uninit` after it, then `rest`, under `a`,
/// `p` and `x`. The content is a `Heap`, of class `1`.
fn moved_out(s: &mut Setup, rest: TermId) -> TermId {
    let heap = s.m.heap_ty;
    let place = pointee(s, 1);
    let empty = s.m.uninit_of(heap);
    let after = twin_cell(s, place, heap, empty, rest);
    let from = s.m.b.cell(0);
    let from = s.m.b.val_place(from);
    let read = at(s, Term::Read(from), 10);
    let_in(s, "x", heap, read, after)
}

#[test]
fn a_read_after_a_move_is_refused() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    // y = p.deref; y   (under a, p, x and the twin, then y)
    let again = s.m.b.cell(2);
    let again = s.m.b.val_place(again);
    let read = at(&mut s, Term::Read(again), 11);
    let tail = s.m.b.var(1);
    let heap = s.m.heap_ty;
    let place = pointee(&mut s, 3);
    let empty = s.m.uninit_of(heap);
    let tail = twin_cell(&mut s, place, heap, empty, tail);
    let second = let_in(&mut s, "y", heap, read, tail);
    let body = moved_out(&mut s, second);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![(4005, 11)]);
}

#[test]
fn a_read_that_moves_out_once_passes() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let tail = s.m.b.var(1);
    let body = moved_out(&mut s, tail);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

#[test]
fn a_copyable_content_is_read_twice() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    // x = p.deref; y = p.deref; y
    let tail = s.m.b.var(0);
    let place = s.m.b.cell(1);
    let place = s.m.b.val_place(place);
    let second = at(&mut s, Term::Read(place), 11);
    let u64_ty = s.m.u64_ty;
    let rest = let_in(&mut s, "y", u64_ty, second, tail);
    let place = s.m.b.cell(0);
    let place = s.m.b.val_place(place);
    let first = at(&mut s, Term::Read(place), 10);
    let body = let_in(&mut s, "x", u64_ty, first, rest);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

#[test]
fn a_read_the_decision_does_not_find_full_is_refused() {
    let mut s = setup();
    let params = {
        let elem = s.m.u64_ty;
        twinned_params(&mut s, elem)
    };
    // x = p.deref; x   (under a, p, p_in)
    let tail = s.m.b.var(0);
    let place = s.m.b.cell(1);
    let place = s.m.b.val_place(place);
    let read = at(&mut s, Term::Read(place), 10);
    let u64_ty = s.m.u64_ty;
    let body = let_in(&mut s, "x", u64_ty, read, tail);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![(4005, 10)]);
}

#[test]
fn a_read_the_decision_finds_full_passes() {
    let mut s = setup();
    let params = {
        let elem = s.m.u64_ty;
        twinned_params(&mut s, elem)
    };
    let tail = s.m.b.var(0);
    let place = s.m.b.cell(1);
    let place = s.m.b.val_place(place);
    let read = at(&mut s, Term::Read(place), 10);
    let u64_ty = s.m.u64_ty;
    let body = let_in(&mut s, "x", u64_ty, read, tail);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*variables()), vec![]);
}

#[test]
fn an_erased_read_runs_nothing() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    // after the move, `y: 0 Heap = p.deref` reads nothing
    let again = s.m.b.cell(2);
    let again = s.m.b.val_place(again);
    let read = at(&mut s, Term::Read(again), 11);
    let tail = s.m.b.var(2);
    let heap = s.m.heap_ty;
    let second = let_of(&mut s, Written::Ghost, "y", heap, read, tail);
    let body = moved_out(&mut s, second);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

// ---- writes ------------------------------------------------------------------

/// `_ = write p.deref = value;` with the twin of `p.deref` bound to `left`
/// after it, then `rest`; `ix` is the index of `p` where the write stands,
/// and `left` and `rest` stand under the write's binder.
fn written(
    s: &mut Setup,
    ix: u32,
    elem: TermId,
    value: TermId,
    left: TermId,
    rest: TermId,
    line: u32,
) -> TermId {
    let place = pointee(s, ix.saturating_add(1));
    let after = twin_cell(s, place, elem, left, rest);
    let target = s.m.b.cell(ix);
    let target = s.m.b.val_place(target);
    let write = at(s, Term::Write(target, value), line);
    let unit = s.unit_ty;
    let_in(s, "_", unit, write, after)
}

#[test]
fn a_write_over_a_full_linear_cell_is_refused() {
    let mut s = setup();
    let mut params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let h = s.m.b.written(Written::None, "h", s.m.heap_ty);
    params.push(h);
    // write p.deref = h; p   (under a, p, h)
    let tail = s.m.b.var(3);
    let value = s.m.b.var(0);
    let shifted = s.m.b.var(1);
    let heap = s.m.heap_ty;
    let left = s.m.init_of(heap, shifted);
    let body = written(&mut s, 1, heap, value, left, tail, 12);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![(4005, 12)]);
}

#[test]
fn a_write_into_an_emptied_linear_cell_passes() {
    let mut s = setup();
    let mut params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let h = s.m.b.written(Written::None, "h", s.m.heap_ty);
    params.push(h);
    // x = p.deref; twin := .Uninit; write p.deref = h; x   (under a, p, h, x)
    let tail = s.m.b.var(0);
    let value = s.m.b.var(2);
    let shifted = s.m.b.var(3);
    let heap = s.m.heap_ty;
    let left = s.m.init_of(heap, shifted);
    let rest = written(&mut s, 3, heap, value, left, tail, 12);
    let place = pointee(&mut s, 2);
    let empty = s.m.uninit_of(heap);
    let after = twin_cell(&mut s, place, heap, empty, rest);
    let from = s.m.b.cell(1);
    let from = s.m.b.val_place(from);
    let read = at(&mut s, Term::Read(from), 10);
    let body = let_in(&mut s, "x", heap, read, after);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

/// `write p.item = 5;` then the twin of `p.deref` bound to `left`, then `p`,
/// where `p` is the local at `ix`.
fn field_write(s: &mut Setup, ix: u32, left: TermId) -> TermId {
    let tail = s.m.b.var(ix.saturating_add(2));
    let node = s.node;
    let node_ty = s.m.b.type_con(node);
    let place = pointee(s, ix.saturating_add(1));
    let after = twin_cell(s, place, node_ty, left, tail);
    let target = s.m.b.cell(ix);
    let target = s.m.b.val_place(target);
    let target = s.m.b.proj_place(target, 0, "item");
    let five = s.m.b.u64_lit(5);
    let write = at(s, Term::Write(target, five), 13);
    let unit = s.unit_ty;
    let_in(s, "_", unit, write, after)
}

/// `.Init(.Node(5, p.next))`, with the old `next` read erased, where `p` is
/// the local at `ix` under the write's binder.
fn replaced_node(s: &mut Setup, ix: u32) -> TermId {
    let node = s.node;
    let node_ty = s.m.b.type_con(node);
    let pointer = s.m.b.cell(ix);
    let pointer = s.m.b.val_place(pointer);
    let next = s.m.b.proj_place(pointer, 1, "next");
    let old = s.m.b.read(next);
    let five = s.m.b.u64_lit(5);
    let ctor = match s.m.b.signature.type_con(node) {
        Some(decl) => decl.ctors.first().copied(),
        None => None,
    };
    let Some(ctor) = ctor else {
        panic!("the fixture declares `Node`");
    };
    let ctor = s.m.b.ctor(ctor);
    let record = s.m.b.app(ctor, &[five, old]);
    s.m.init_of(node_ty, record)
}

#[test]
fn a_field_write_keeps_the_other_fields() {
    let mut s = setup();
    let node = s.node;
    let node_ty = s.m.b.type_con(node);
    let params = {
        let (elem, region) = (node_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let left = replaced_node(&mut s, 1);
    let body = field_write(&mut s, 0, left);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

#[test]
fn a_field_write_into_an_empty_record_is_refused() {
    let mut s = setup();
    let node = s.node;
    let node_ty = s.m.b.type_con(node);
    let params = {
        let (elem, region) = (node_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let left = replaced_node(&mut s, 2);
    let rest = field_write(&mut s, 1, left);
    // The record is let go first: `Node` is of class `*`.
    let place = pointee(&mut s, 0);
    let empty = s.m.uninit_of(node_ty);
    let body = twin_cell(&mut s, place, node_ty, empty, rest);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![(4005, 13)]);
}

#[test]
fn a_twin_the_write_does_not_prescribe_is_not_built() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let tail = s.m.b.var(1);
    let value = s.m.b.u64_lit(5);
    let six = s.m.b.u64_lit(6);
    let u64_ty = s.m.u64_ty;
    let left = s.m.init_of(u64_ty, six);
    let body = written(&mut s, 0, u64_ty, value, left, tail, 12);
    let body = s.m.b.lam(&params, body);
    assert_eq!(codes(s, body), vec![9001]);
}

#[test]
fn the_twin_the_write_prescribes_passes() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let tail = s.m.b.var(1);
    let value = s.m.b.u64_lit(5);
    let five = s.m.b.u64_lit(5);
    let u64_ty = s.m.u64_ty;
    let left = s.m.init_of(u64_ty, five);
    let body = written(&mut s, 0, u64_ty, value, left, tail, 12);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

#[test]
fn a_write_with_no_twin_after_it_is_malformed() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    // write p.deref = 5; x = 1; p
    let tail = s.m.b.var(2);
    let one = s.m.b.u64_lit(1);
    let u64_ty = s.m.u64_ty;
    let rest = let_in(&mut s, "x", u64_ty, one, tail);
    let target = s.m.b.cell(0);
    let target = s.m.b.val_place(target);
    let five = s.m.b.u64_lit(5);
    let write = at(&mut s, Term::Write(target, five), 12);
    let unit = s.unit_ty;
    let body = let_in(&mut s, "_", unit, write, rest);
    let body = s.m.b.lam(&params, body);
    malformed(s, body);
}

// ---- a block hands out what it changed --------------------------------------

/// `v = { write p.deref = 5; twin := .Init(5); (unit, .Init(5)) };` then the
/// twin of `p.deref` bound to `left`, then `p`, under `a` and `p`.
fn block_then(s: &mut Setup, left: TermId) -> TermId {
    let u64_ty = s.m.u64_ty;
    let unit = s.unit_ty;
    let cell_ty = s.m.cell_of(u64_ty);
    let value = s.m.b.written(Written::None, "value", unit);
    let content = s.m.b.written(Written::Ghost, "content", cell_ty);
    let tuple_ty = s.m.b.tuple_ty(&[value, content]);
    // Inside the block, under a, p and the write's binder.
    let unit_value = s.m.b.ctor(s.unit_value);
    let five = s.m.b.u64_lit(5);
    let full = s.m.init_of(u64_ty, five);
    let handed = s.m.b.tuple(tuple_ty, &[unit_value, full]);
    let five = s.m.b.u64_lit(5);
    let five_again = s.m.b.u64_lit(5);
    let left_inside = s.m.init_of(u64_ty, five_again);
    let block = written(s, 0, u64_ty, five, left_inside, handed, 12);
    // After it, under a, p and v.
    let tail = s.m.b.var(1);
    let place = pointee(s, 1);
    let after = twin(s, place, cell_ty, left, tail);
    let tuple_ty = s.m.b.tuple_ty(&[value, content]);
    let_in(s, "v", tuple_ty, block, after)
}

#[test]
fn a_twin_handed_out_of_a_block_passes() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let v = s.m.b.var(0);
    let left = s.m.b.proj(v, 1, "content");
    let body = block_then(&mut s, left);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

#[test]
fn a_twin_after_a_block_that_is_not_what_it_left_is_not_built() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let six = s.m.b.u64_lit(6);
    let u64_ty = s.m.u64_ty;
    let left = s.m.init_of(u64_ty, six);
    let body = block_then(&mut s, left);
    let body = s.m.b.lam(&params, body);
    assert_eq!(codes(s, body), vec![9001]);
}

// ---- where cells die -------------------------------------------------------------

/// `buf: Array(Heap, 1) = [h];` with its first twin, then `tail`, under `h`
/// and `buf`.
fn local_array(s: &mut Setup, tail: TermId) -> TermId {
    let heap = s.m.heap_ty;
    let cell_ty = s.m.cell_of(heap);
    let list_ty = s.m.list_of(cell_ty);
    let h = s.m.b.var(1);
    let items = s.m.list_ctors(heap, &[h]);
    let first = s.m.cells_of(heap, items);
    let place = Place::Cell(Ix(0));
    let after = twin(s, place, list_ty, first, tail);
    let h = s.m.b.var(0);
    let literal = s.m.b.list(heap, &[h]);
    let one = s.m.b.nat_lit(1);
    let array = s.m.b.array(heap, one);
    let_in(s, "buf", array, literal, after)
}

/// The same node as `term`, standing on a line.
fn on_line(s: &mut Setup, term: TermId, line: u32) -> TermId {
    match s.m.b.store.term(term) {
        Some(node) => s.m.b.add_at(node, Origin(line)),
        None => panic!("the term is in the store"),
    }
}

#[test]
fn a_local_array_that_dies_full_of_a_linear_content_is_refused() {
    let mut s = setup();
    let h = s.m.b.written(Written::None, "h", s.m.heap_ty);
    let zero = s.m.b.u64_lit(0);
    let tail = on_line(&mut s, zero, 15);
    let body = local_array(&mut s, tail);
    let body = s.m.b.lam(&[h], body);
    assert_eq!(found(s, body, &*nothing()), vec![(4006, 15)]);
}

#[test]
fn a_local_array_moved_out_whole_dies_empty() {
    let mut s = setup();
    let h = s.m.b.written(Written::None, "h", s.m.heap_ty);
    let buf = s.m.b.var(1);
    let tail = on_line(&mut s, buf, 15);
    let body = local_array(&mut s, tail);
    let body = s.m.b.lam(&[h], body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

#[test]
fn a_forget_of_a_linear_content_is_refused() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let tail = s.m.b.var(0);
    let heap = s.m.heap_ty;
    let place = pointee(&mut s, 0);
    let empty = s.m.uninit_of(heap);
    let body = twin_cell(&mut s, place, heap, empty, tail);
    let body = s.m.b.lam(&params, body);
    let errors = found(s, body, &*nothing());
    assert_eq!(
        errors.iter().map(|(code, _)| *code).collect::<Vec<_>>(),
        vec![4006]
    );
}

#[test]
fn a_forget_of_a_copyable_content_passes() {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let tail = s.m.b.var(0);
    let u64_ty = s.m.u64_ty;
    let place = pointee(&mut s, 0);
    let empty = s.m.uninit_of(u64_ty);
    let body = twin_cell(&mut s, place, u64_ty, empty, tail);
    let body = s.m.b.lam(&params, body);
    assert_eq!(found(s, body, &*nothing()), vec![]);
}

// ---- the stack -------------------------------------------------------------------

/// `f = function (a: 0 Place, p: Ptr(u64, region, whole, a)) -> Ptr(..) { p }`
/// as a global.
fn returns_pointer(s: &mut Setup, region: GlobalId) -> (GlobalId, TermId) {
    let params = pointer_params(s, s.m.u64_ty, region);
    let alloc = s.m.b.var(1);
    let result = s.m.ptr_of(s.m.u64_ty, region, alloc);
    let ty = s.m.b.pi(&params, result);
    let tail = s.m.b.var(0);
    let tail = on_line(s, tail, 16);
    let body = s.m.b.lam(&params, tail);
    let id = s.m.b.define("f", ty, body);
    (id, body)
}

#[test]
fn a_stack_address_in_a_result_is_refused() {
    let mut s = setup();
    let stack = s.stack;
    let (id, body) = returns_pointer(&mut s, stack);
    let errors = match run(s, Some(id), body, &*nothing()) {
        Ok(errors) => errors,
        Err(error) => panic!("the core said: {error}"),
    };
    let codes: Vec<u16> = errors.iter().map(|error| error.code.number()).collect();
    assert_eq!(codes, vec![4013]);
}

#[test]
fn a_heap_address_in_a_result_passes() {
    let mut s = setup();
    let heap = s.m.heap;
    let (id, body) = returns_pointer(&mut s, heap);
    let errors = match run(s, Some(id), body, &*nothing()) {
        Ok(errors) => errors,
        Err(error) => panic!("the core said: {error}"),
    };
    assert!(errors.is_empty());
}

// ---- a match whose branches leave different contents ------------------------------

/// `Bool` with `.T` and `.F`, of class `*`.
fn bool_type(s: &mut Setup) -> (TypeConId, CtorId, CtorId) {
    let bool_id = s.m.b.declare_type_of("Bool", &[], &[], Some(Class::Many));
    let t = s.m.b.declare_ctor(bool_id, "T", &[], &[]);
    let f = s.m.b.declare_ctor(bool_id, "F", &[], &[]);
    (bool_id, t, f)
}

/// The type a block hands out: `(value: Unit, content: 0 Content(u64))`.
fn handed_ty(s: &mut Setup) -> TermId {
    let unit = s.unit_ty;
    let u64_ty = s.m.u64_ty;
    let cell_ty = s.m.cell_of(u64_ty);
    let value = s.m.b.written(Written::None, "value", unit);
    let content = s.m.b.written(Written::Ghost, "content", cell_ty);
    s.m.b.tuple_ty(&[value, content])
}

/// A branch under `a`, `p` and `b`: `write p.deref = n;` with its twin, then
/// the tuple that hands `.Init(n)` out.
fn writes_in_branch(s: &mut Setup, n: u64) -> TermId {
    let u64_ty = s.m.u64_ty;
    let ty = handed_ty(s);
    let unit_value = s.m.b.ctor(s.unit_value);
    let lit = s.m.b.u64_lit(n);
    let full = s.m.init_of(u64_ty, lit);
    let handed = s.m.b.tuple(ty, &[unit_value, full]);
    let value = s.m.b.u64_lit(n);
    let lit = s.m.b.u64_lit(n);
    let left = s.m.init_of(u64_ty, lit);
    written(s, 1, u64_ty, value, left, handed, 12)
}

/// A branch under `a`, `p` and `b` that lets the content of `p.deref` go,
/// which a content of class `*` may, and hands `.Uninit` out.
fn forgets_in_branch(s: &mut Setup) -> TermId {
    let u64_ty = s.m.u64_ty;
    let ty = handed_ty(s);
    let unit_value = s.m.b.ctor(s.unit_value);
    let empty = s.m.uninit_of(u64_ty);
    let handed = s.m.b.tuple(ty, &[unit_value, empty]);
    let place = pointee(s, 1);
    let empty = s.m.uninit_of(u64_ty);
    twin_cell(s, place, u64_ty, empty, handed)
}

/// `function (a: 0 Place, p: Ptr(u64, heap, whole, a), b: Bool) { v = match
/// b { .T => { write p.deref = 5; .. }, .F => <write 6 or let it go> };
/// y = p.deref; y }`, the twin of `p.deref` bound to what `v` hands out.
fn read_after_branches(forget: bool) -> Vec<(u16, u32)> {
    let mut s = setup();
    let (bool_id, t, f) = bool_type(&mut s);
    let mut params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let bool_ty = s.m.b.type_con(bool_id);
    params.push(s.m.b.written(Written::None, "b", bool_ty));
    // Under a, p, b, v, the twin and y.
    let tail = s.m.b.var(0);
    // Under a, p, b, v and the twin.
    let from = s.m.b.cell(3);
    let from = s.m.b.val_place(from);
    let read = at(&mut s, Term::Read(from), 20);
    let u64_ty = s.m.u64_ty;
    let rest = let_in(&mut s, "y", u64_ty, read, tail);
    // Under a, p, b and v.
    let v = s.m.b.var(0);
    let left = s.m.b.proj(v, 1, "content");
    let place = pointee(&mut s, 2);
    let after = twin_cell(&mut s, place, u64_ty, left, rest);
    // Under a, p and b.
    let first = writes_in_branch(&mut s, 5);
    let second = if forget {
        forgets_in_branch(&mut s)
    } else {
        writes_in_branch(&mut s, 6)
    };
    let scrutinee = s.m.b.var(0);
    let motive = handed_ty(&mut s);
    let matched =
        s.m.b
            .match_on(scrutinee, bool_id, motive, &[(t, first), (f, second)]);
    let ty = handed_ty(&mut s);
    let body = let_in(&mut s, "v", ty, matched, after);
    let body = s.m.b.lam(&params, body);
    found(s, body, &*nothing())
}

#[test]
fn a_read_after_branches_that_each_left_the_cell_full_passes() {
    assert_eq!(read_after_branches(false), vec![]);
}

#[test]
fn a_read_after_a_branch_that_left_the_cell_empty_is_refused() {
    assert_eq!(read_after_branches(true), vec![(4005, 20)]);
}

// ---- a call that never returns --------------------------------------------------

/// `Empty`, with no constructor, and `abort = extern function (status: u64)
/// -> Empty`.
fn aborts(s: &mut Setup) -> (GlobalId, TermId) {
    let empty = s.m.b.declare_type_of("Empty", &[], &[], Some(Class::Many));
    s.m.b.signature.builtins_mut().empty = Some(empty);
    let empty_ty = s.m.b.type_con(empty);
    let status = s.m.b.written(Written::None, "status", s.m.u64_ty);
    let ty = s.m.b.pi(&[status], empty_ty);
    (s.m.b.declare("abort", ty), empty_ty)
}

/// `abort(1)`.
fn abort_call(s: &mut Setup, stop: GlobalId) -> TermId {
    let head = s.m.b.global(stop);
    let one = s.m.b.u64_lit(1);
    s.m.b.app(head, &[one])
}

/// `function (h: Heap) { buf = [h]; <abort(1) or 0> }`: a local array full
/// of a `1` content at the end of the body.
fn array_then(abort: bool) -> Vec<(u16, u32)> {
    let mut s = setup();
    let (stop, _) = aborts(&mut s);
    let h = s.m.b.written(Written::None, "h", s.m.heap_ty);
    let last = if abort {
        abort_call(&mut s, stop)
    } else {
        s.m.b.u64_lit(0)
    };
    let tail = on_line(&mut s, last, 15);
    let body = local_array(&mut s, tail);
    let body = s.m.b.lam(&[h], body);
    found(s, body, &*nothing())
}

#[test]
fn a_cell_full_of_a_linear_content_at_a_normal_end_is_refused() {
    assert_eq!(array_then(false), vec![(4006, 15)]);
}

#[test]
fn a_cell_full_of_a_linear_content_before_a_call_that_never_returns_passes() {
    assert_eq!(array_then(true), vec![]);
}

/// `function (h: Heap) { buf = [h]; <_ = abort(1); or _ = 0;> 0 }`: what
/// stands after a statement that never returns never runs.
fn array_then_statement(abort: bool) -> Vec<(u16, u32)> {
    let mut s = setup();
    let (stop, empty_ty) = aborts(&mut s);
    let h = s.m.b.written(Written::None, "h", s.m.heap_ty);
    let zero = s.m.b.u64_lit(0);
    let tail = on_line(&mut s, zero, 16);
    let (value, ty) = if abort {
        (abort_call(&mut s, stop), empty_ty)
    } else {
        (s.m.b.u64_lit(0), s.m.u64_ty)
    };
    let rest = let_in(&mut s, "_", ty, value, tail);
    let body = local_array(&mut s, rest);
    let body = s.m.b.lam(&[h], body);
    found(s, body, &*nothing())
}

#[test]
fn a_cell_full_of_a_linear_content_after_a_statement_that_returns_is_refused() {
    assert_eq!(array_then_statement(false), vec![(4006, 16)]);
}

#[test]
fn a_cell_full_of_a_linear_content_after_a_statement_that_never_returns_passes() {
    assert_eq!(array_then_statement(true), vec![]);
}
