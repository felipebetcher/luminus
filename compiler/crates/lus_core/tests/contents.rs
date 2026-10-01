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
use lus_core::term::{Binder, FixKind, LetData, Place, Term, Unfold, Written};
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

// ---- a loop's turn -------------------------------------------------------------

/// `_: Unit = (loop L(states) -> Unit { body })(args);` then `rest`.
fn loop_then(
    s: &mut Setup,
    states: &[Binder],
    body: TermId,
    args: &[TermId],
    rest: TermId,
) -> TermId {
    let unit = s.unit_ty;
    let fix =
        s.m.b
            .fix_of_kind("L", FixKind::Loop, states, unit, body, Unfold::Transparent);
    let call = s.m.b.app(fix, args);
    let unit = s.unit_ty;
    let_in(s, "_", unit, call, rest)
}

/// `function (a: 0 Place, p: Ptr(Heap, heap, whole, a)) { loop L(n: u64)
/// { x = p.deref; L(n) }(0); p }`: every turn moves the content out. With
/// `carried`, a twin state of the loop holds the content of `p.deref`, and
/// `self` gives it `.Uninit`.
fn loop_moves(carried: bool) -> Vec<(u16, u32)> {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let heap = s.m.heap_ty;
    let mut states = vec![s.m.b.written(Written::None, "n", s.m.u64_ty)];
    if carried {
        // Under a, p and n.
        let content = s.m.cell_of(heap);
        let place = pointee(&mut s, 1);
        states.push(s.m.b.twin("c", content, place));
    }
    // The body stands under a, p, the states and L.
    let depth: u32 = if carried { 5 } else { 4 };
    // Under the body, x and the twin.
    let inner = depth + 2;
    let l = s.m.b.var(inner - 1 - (depth - 1));
    let n = s.m.b.var(inner - 1 - 2);
    let mut args = vec![n];
    if carried {
        args.push(s.m.uninit_of(heap));
    }
    let turn = s.m.b.app(l, &args);
    let turn = on_line(&mut s, turn, 21);
    let place = pointee(&mut s, depth - 1);
    let empty = s.m.uninit_of(heap);
    let after = twin_cell(&mut s, place, heap, empty, turn);
    let from = s.m.b.cell(depth - 2);
    let from = s.m.b.val_place(from);
    let read = at(&mut s, Term::Read(from), 20);
    let body = let_in(&mut s, "x", heap, read, after);
    // The entry, under a and p.
    let mut start = vec![s.m.b.u64_lit(0)];
    if carried {
        let pointer = s.m.b.cell(0);
        start.push(s.m.b.val(pointer));
    }
    let tail = s.m.b.var(1);
    let body = loop_then(&mut s, &states, body, &start, tail);
    let body = s.m.b.lam(&params, body);
    found(s, body, &*variables())
}

#[test]
fn a_loop_that_changes_an_outer_cell_it_does_not_carry_is_not_built() {
    assert_eq!(loop_moves(false), vec![(9001, 21)]);
}

#[test]
fn a_loop_that_carries_the_cell_it_changes_passes() {
    assert_eq!(loop_moves(true), vec![]);
}

/// What the body of a loop that carries `p.deref` as a value does before it
/// turns.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Turn {
    /// Gives the state the value the cell holds.
    Keeps,
    /// Lets the content go first.
    Forgets,
    /// Gives the state another value.
    Changes,
}

/// `function (a: 0 Place, p: Ptr(u64, heap, whole, a)) { loop L(n: u64, v:
/// 0 u64 as p.deref) { ...; L(n, v) }(0, p.deref); p }`: a cell full at
/// every turn, carried as the value it holds. The state `v` is the twin of
/// `p.deref` and has the type of what the cell holds, so it stands for
/// `.Init(v)`.
fn carried_as_value(turn: Turn) -> Vec<(u16, u32)> {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let u64_ty = s.m.u64_ty;
    // `v` stands under a, p and n.
    let place = pointee(&mut s, 1);
    let states = vec![
        s.m.b.written(Written::None, "n", u64_ty),
        s.m.b.twin("v", u64_ty, place),
    ];
    // Under a, p, n, v, L, and the forget when there is one.
    let depth: u32 = if turn == Turn::Forgets { 6 } else { 5 };
    let l = s.m.b.var(depth - 1 - 4);
    let n = s.m.b.var(depth - 1 - 2);
    let v = match turn {
        Turn::Changes => s.m.b.u64_lit(7),
        _ => s.m.b.var(depth - 1 - 3),
    };
    let mut body = s.m.b.app(l, &[n, v]);
    body = on_line(&mut s, body, 22);
    if turn == Turn::Forgets {
        let place = pointee(&mut s, 3);
        let empty = s.m.uninit_of(u64_ty);
        body = twin_cell(&mut s, place, u64_ty, empty, body);
    }
    // The entry, under a and p: the value of the cell, read erased.
    let zero = s.m.b.u64_lit(0);
    let pointer = s.m.b.cell(0);
    let pointer = s.m.b.val_place(pointer);
    let value = s.m.b.read(pointer);
    let tail = s.m.b.var(1);
    let body = loop_then(&mut s, &states, body, &[zero, value], tail);
    let body = s.m.b.lam(&params, body);
    found(s, body, &*nothing())
}

#[test]
fn a_cell_carried_as_the_value_it_holds_passes() {
    assert_eq!(carried_as_value(Turn::Keeps), vec![]);
}

#[test]
fn a_cell_carried_as_a_value_and_empty_at_a_turn_is_refused() {
    assert_eq!(carried_as_value(Turn::Forgets), vec![(4005, 22)]);
}

#[test]
fn a_cell_carried_as_a_value_it_does_not_hold_is_not_built() {
    assert_eq!(carried_as_value(Turn::Changes), vec![(9001, 22)]);
}

/// `function (a: 0 Place, p: Ptr(Heap, heap, whole, a)) { loop L(q:
/// Ptr(Heap)) { x = q.deref; L(q) }(p); 0 }`: a pointer state whose cell the
/// turn empties. With `twinned`, a twin state holds the content of
/// `q.deref`, and `self` gives it `.Uninit`.
fn pointer_state(twinned: bool) -> Vec<(u16, u32)> {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let heap = s.m.heap_ty;
    // Under a and p.
    let alloc = s.m.b.var(1);
    let ptr = s.m.ptr_of(heap, s.m.heap, alloc);
    let mut states = vec![s.m.b.written(Written::None, "q", ptr)];
    if twinned {
        let content = s.m.cell_of(heap);
        let place = pointee(&mut s, 0);
        states.push(s.m.b.twin("c", content, place));
    }
    // The body stands under a, p, the states and L.
    let depth: u32 = if twinned { 5 } else { 4 };
    let inner = depth + 2;
    let l = s.m.b.var(inner - 1 - (depth - 1));
    let q = s.m.b.var(inner - 1 - 2);
    let mut args = vec![q];
    if twinned {
        args.push(s.m.uninit_of(heap));
    }
    let turn = s.m.b.app(l, &args);
    let turn = on_line(&mut s, turn, 23);
    let place = pointee(&mut s, depth - 2);
    let empty = s.m.uninit_of(heap);
    let after = twin_cell(&mut s, place, heap, empty, turn);
    let from = s.m.b.cell(depth - 3);
    let from = s.m.b.val_place(from);
    let read = at(&mut s, Term::Read(from), 20);
    let body = let_in(&mut s, "x", heap, read, after);
    let mut start = vec![s.m.b.var(0)];
    if twinned {
        let pointer = s.m.b.cell(0);
        start.push(s.m.b.val(pointer));
    }
    let tail = s.m.b.u64_lit(0);
    let body = loop_then(&mut s, &states, body, &start, tail);
    let body = s.m.b.lam(&params, body);
    found(s, body, &*variables())
}

#[test]
fn a_pointer_state_given_an_empty_cell_is_refused() {
    assert_eq!(pointer_state(false), vec![(4005, 23)]);
}

#[test]
fn a_pointer_state_whose_content_a_twin_state_holds_passes() {
    assert_eq!(pointer_state(true), vec![]);
}

// ---- what leaves a function ------------------------------------------------------

/// What the result of `take` says of the cell behind its pointer.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Leaves {
    /// Nothing.
    Silent,
    /// Its content, `.Uninit`, as it is.
    Stated,
    /// A content it does not hold.
    Misstated,
}

/// `take = function (a: 0 Place, p: Ptr(Heap, heap, whole, a)) -> (x: Heap,
/// q: Ptr(Heap)) { x = p.deref; (x, p) }`: the pointer leaves with its cell
/// emptied.
fn take(leaves: Leaves) -> Vec<(u16, u32)> {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.heap_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let heap = s.m.heap_ty;
    // The tail, under a, p, x and the twin; `q` under one more.
    let x_field = s.m.b.written(Written::None, "x", heap);
    let alloc = s.m.b.var(4);
    let ptr = s.m.ptr_of(heap, s.m.heap, alloc);
    let q_field = s.m.b.written(Written::None, "q", ptr);
    let mut binders = vec![x_field, q_field];
    if leaves != Leaves::Silent {
        let content = s.m.cell_of(heap);
        let place = pointee(&mut s, 0);
        binders.push(s.m.b.twin("q_in", content, place));
    }
    let ty = s.m.b.tuple_ty(&binders);
    let x = s.m.b.var(1);
    let p = s.m.b.var(2);
    let mut fields = vec![x, p];
    match leaves {
        Leaves::Silent => {}
        Leaves::Stated => fields.push(s.m.uninit_of(heap)),
        Leaves::Misstated => {
            let x = s.m.b.var(1);
            fields.push(s.m.init_of(heap, x));
        }
    }
    let tail = s.m.b.tuple(ty, &fields);
    let tail = on_line(&mut s, tail, 16);
    let body = moved_out(&mut s, tail);
    let body = s.m.b.lam(&params, body);
    found(s, body, &*nothing())
}

#[test]
fn a_pointer_that_leaves_with_its_cell_emptied_is_refused() {
    assert_eq!(take(Leaves::Silent), vec![(4005, 16)]);
}

#[test]
fn a_pointer_that_leaves_with_its_content_stated_passes() {
    assert_eq!(take(Leaves::Stated), vec![]);
}

#[test]
fn a_pointer_that_leaves_with_a_content_it_does_not_hold_is_not_built() {
    assert_eq!(take(Leaves::Misstated), vec![(9001, 16)]);
}

/// How a writer's body ends, after it moved the content out of the cell.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WriterEnd {
    /// It gives `x` and leaves the cell empty.
    Empty,
    /// It writes `h` into the cell, then gives `x`.
    Refilled,
    /// It gives a result whose out twin is `.Uninit` and whose next field's
    /// type reads it: the result states the content.
    Stated,
    /// It gives a result with the out twin `.Uninit` and nothing that reads
    /// it.
    Unstated,
}

/// `function (c: 0 Place, m: Mut Heap, h: Heap) { x = m.deref; ... }`: a
/// writer's cell emptied, then ended as `end` says.
fn writer(end: WriterEnd) -> Vec<(u16, u32)> {
    let mut s = setup();
    let heap = s.m.heap_ty;
    let content = s.m.cell_of(heap);
    let c_binder = s.m.b.written(Written::None, "c", content);
    let sort = s.m.b.sort();
    let is_ty = s.m.b.pi(&[c_binder], sort);
    let is = s.m.b.declare("Is", is_ty);
    let c = s.m.b.written(Written::Ghost, "c", s.m.place_ty);
    let cell = s.m.b.abstract_place(0);
    let lent = s.m.b.mut_ty(heap, cell);
    let m = s.m.b.written(Written::None, "m", lent);
    let h = s.m.b.written(Written::None, "h", heap);
    // Under c, m, h, x and the twin.
    let rest = match end {
        WriterEnd::Refilled => {
            // Under the write's binder and its twin, x is 3.
            let x = s.m.b.var(3);
            let x = on_line(&mut s, x, 17);
            let value = s.m.b.var(2);
            let shifted = s.m.b.var(3);
            let left = s.m.init_of(heap, shifted);
            written(&mut s, 3, heap, value, left, x, 12)
        }
        WriterEnd::Empty => {
            let x = s.m.b.var(1);
            on_line(&mut s, x, 17)
        }
        WriterEnd::Stated | WriterEnd::Unstated => {
            let content = s.m.cell_of(heap);
            let place = pointee(&mut s, 3);
            let out = s.m.b.twin("m_out", content, place);
            let x_field = s.m.b.written(Written::None, "x", heap);
            let last = if end == WriterEnd::Stated {
                // Under the out twin and `x`.
                let is = s.m.b.global(is);
                let read = s.m.b.var(1);
                s.m.b.app(is, &[read])
            } else {
                s.unit_ty
            };
            let last = s.m.b.written(Written::Ghost, "s", last);
            let ty = s.m.b.tuple_ty(&[out, x_field, last]);
            let empty = s.m.uninit_of(heap);
            let x = s.m.b.var(1);
            let unit = s.m.b.ctor(s.unit_value);
            let tail = s.m.b.tuple(ty, &[empty, x, unit]);
            on_line(&mut s, tail, 17)
        }
    };
    let place = pointee(&mut s, 2);
    let empty = s.m.uninit_of(heap);
    let after = twin_cell(&mut s, place, heap, empty, rest);
    let from = s.m.b.cell(1);
    let from = s.m.b.val_place(from);
    let read = at(&mut s, Term::Read(from), 10);
    let body = let_in(&mut s, "x", heap, read, after);
    let body = s.m.b.lam(&[c, m, h], body);
    found(s, body, &*nothing())
}

#[test]
fn a_writer_that_leaves_its_cell_empty_is_refused() {
    assert_eq!(writer(WriterEnd::Empty), vec![(4011, 17)]);
}

#[test]
fn a_writer_that_fills_its_cell_again_passes() {
    assert_eq!(writer(WriterEnd::Refilled), vec![]);
}

#[test]
fn a_writer_whose_result_states_an_empty_cell_passes() {
    assert_eq!(writer(WriterEnd::Stated), vec![]);
}

#[test]
fn a_writer_whose_out_twin_nothing_reads_must_leave_the_cell_full() {
    assert_eq!(writer(WriterEnd::Unstated), vec![(4011, 17)]);
}

// ---- a pointer stored away ------------------------------------------------------

/// `function (a: 0 Place, p: Ptr(Heap, heap, whole, a), b: 0 Place, q:
/// Ptr(Ptr(Heap), heap, whole, b)) { <x = p.deref;> y = q.deref; mut q.deref
/// = p; ... }`: a pointer written into a cell, with its own cell emptied
/// first or not. What reads it back out of `q.deref` reads its cell as full.
fn stores_pointer(moved: bool) -> Vec<(u16, u32)> {
    let mut s = setup();
    let heap = s.m.heap_ty;
    let mut params = {
        let region = s.m.heap;
        pointer_params(&mut s, heap, region)
    };
    // `b` and `q`, under a and p.
    let b = s.m.b.written(Written::Ghost, "b", s.m.place_ty);
    let alloc = s.m.b.var(2);
    let inner = s.m.ptr_of(heap, s.m.heap, alloc);
    let alloc = s.m.b.var(0);
    let outer = s.m.ptr_of(inner, s.m.heap, alloc);
    let q = s.m.b.written(Written::None, "q", outer);
    params.push(b);
    params.push(q);
    // What `x` and its twin add under the parameters.
    let d: u32 = if moved { 2 } else { 0 };
    // The pointer type of `p`, under `depth` binders.
    let ptr_at = |s: &mut Setup, depth: u32| {
        let alloc = s.m.b.var(depth - 1);
        s.m.ptr_of(heap, s.m.heap, alloc)
    };
    // The tail, under the parameters, x and its twin, y and its twin, the
    // write and its twin: `x`, or `unit`.
    let tail = if moved {
        s.m.b.var(5)
    } else {
        s.m.b.ctor(s.unit_value)
    };
    // The write, under the parameters, x and its twin, y and its twin.
    let depth = 4 + d + 2;
    let value = s.m.b.var(depth - 1 - 1);
    let value = on_line(&mut s, value, 30);
    // The twin after the write stands under one more binder.
    let elem = ptr_at(&mut s, depth + 1);
    let stored = s.m.b.var(depth + 1 - 1 - 1);
    let left = s.m.init_of(elem, stored);
    let rest = written(&mut s, depth - 1 - 3, elem, value, left, tail, 12);
    // `y = q.deref;` and its twin.
    let depth = 4 + d;
    let elem = ptr_at(&mut s, depth + 1);
    let place = pointee(&mut s, depth + 1 - 1 - 3);
    let empty = s.m.uninit_of(elem);
    let rest = twin_cell(&mut s, place, elem, empty, rest);
    let from = s.m.b.cell(depth - 1 - 3);
    let from = s.m.b.val_place(from);
    let read = at(&mut s, Term::Read(from), 20);
    let elem = ptr_at(&mut s, depth);
    let mut body = let_in(&mut s, "y", elem, read, rest);
    if moved {
        // `x = p.deref;` and its twin, under the parameters.
        let place = pointee(&mut s, 5 - 1 - 1);
        let empty = s.m.uninit_of(heap);
        body = twin_cell(&mut s, place, heap, empty, body);
        let from = s.m.b.cell(4 - 1 - 1);
        let from = s.m.b.val_place(from);
        let read = at(&mut s, Term::Read(from), 10);
        body = let_in(&mut s, "x", heap, read, body);
    }
    let body = s.m.b.lam(&params, body);
    found(s, body, &*nothing())
}

#[test]
fn a_pointer_to_an_empty_cell_written_into_a_cell_is_refused() {
    assert_eq!(stores_pointer(true), vec![(4005, 30)]);
}

#[test]
fn a_pointer_to_a_full_cell_written_into_a_cell_passes() {
    assert_eq!(stores_pointer(false), vec![]);
}

/// `function (a: 0 Place, p: Ptr(Heap, heap, whole, a)) { x = p.deref;
/// _ = Boxed(a, p); unit }`: a pointer to an emptied cell put in a
/// constructor's field. With `stated`, a later field of the constructor is the twin of
/// `ptr.deref`, given `.Uninit`.
fn boxes_pointer(stated: bool) -> Vec<(u16, u32)> {
    let mut s = setup();
    let heap = s.m.heap_ty;
    let a = s.m.b.written(Written::Ghost, "a", s.m.place_ty);
    let boxed_id = s.m.b.declare_type("Boxed", &[a], &[]);
    let alloc = s.m.b.var(0);
    let ptr = s.m.ptr_of(heap, s.m.heap, alloc);
    let mut fields = vec![s.m.b.written(Written::None, "ptr", ptr)];
    if stated {
        let content = s.m.cell_of(heap);
        let place = pointee(&mut s, 0);
        fields.push(s.m.b.twin("held", content, place));
    }
    let ctor = s.m.b.declare_ctor(boxed_id, "Boxed", &fields, &[]);
    let params = {
        let region = s.m.heap;
        pointer_params(&mut s, heap, region)
    };
    // Under a, p, x and the twin.
    let head = s.m.b.ctor(ctor);
    let a = s.m.b.var(3);
    let p = s.m.b.var(2);
    let p = on_line(&mut s, p, 30);
    let mut args = vec![a, p];
    if stated {
        args.push(s.m.uninit_of(heap));
    }
    let boxed = s.m.b.app(head, &args);
    let boxed_ty = {
        let a = s.m.b.var(3);
        let head = s.m.b.type_con(boxed_id);
        s.m.b.app(head, &[a])
    };
    let unit = s.m.b.ctor(s.unit_value);
    let tail = let_in(&mut s, "_", boxed_ty, boxed, unit);
    let body = moved_out(&mut s, tail);
    let body = s.m.b.lam(&params, body);
    found(s, body, &*nothing())
}

#[test]
fn a_pointer_to_an_empty_cell_in_a_constructor_field_is_refused() {
    assert_eq!(boxes_pointer(false), vec![(4005, 30)]);
}

#[test]
fn a_pointer_whose_content_a_later_field_states_passes() {
    assert_eq!(boxes_pointer(true), vec![]);
}

// ---- a block inside a block ------------------------------------------------------

/// `function (a: 0 Place, p: Ptr(u64, heap, whole, a)) { v = { w = { write
/// p.deref = 5; .. }; ... }; p }`: the inner block hands its change out to
/// the outer one, which hands it on or not.
fn nested_block(handed_on: bool) -> Vec<u16> {
    let mut s = setup();
    let params = {
        let (elem, region) = (s.m.u64_ty, s.m.heap);
        pointer_params(&mut s, elem, region)
    };
    let u64_ty = s.m.u64_ty;
    // The inner block, under a and p.
    let ty = handed_ty(&mut s);
    let unit_value = s.m.b.ctor(s.unit_value);
    let five = s.m.b.u64_lit(5);
    let full = s.m.init_of(u64_ty, five);
    let handed = s.m.b.tuple(ty, &[unit_value, full]);
    let five = s.m.b.u64_lit(5);
    let five_again = s.m.b.u64_lit(5);
    let left = s.m.init_of(u64_ty, five_again);
    let inner = written(&mut s, 0, u64_ty, five, left, handed, 12);
    // The rest of the outer block, under a, p, w and the twin.
    let unit_value = s.m.b.ctor(s.unit_value);
    let (outer_tail, outer_ty) = if handed_on {
        let ty = handed_ty(&mut s);
        let content = s.m.b.var(0);
        let tail = s.m.b.tuple(ty, &[unit_value, content]);
        (tail, handed_ty(&mut s))
    } else {
        (unit_value, s.unit_ty)
    };
    // Under a, p and w.
    let w = s.m.b.var(0);
    let from_w = s.m.b.proj(w, 1, "content");
    let place = pointee(&mut s, 1);
    let outer_rest = twin_cell(&mut s, place, u64_ty, from_w, outer_tail);
    let w_ty = handed_ty(&mut s);
    let outer = let_in(&mut s, "w", w_ty, inner, outer_rest);
    // After the outer block, under a, p and v.
    let tail = if handed_on {
        let p = s.m.b.var(2);
        let v = s.m.b.var(0);
        let from_v = s.m.b.proj(v, 1, "content");
        let place = pointee(&mut s, 1);
        twin_cell(&mut s, place, u64_ty, from_v, p)
    } else {
        s.m.b.var(1)
    };
    let body = let_in(&mut s, "v", outer_ty, outer, tail);
    let body = s.m.b.lam(&params, body);
    codes(s, body)
}

#[test]
fn a_change_a_block_does_not_hand_out_is_not_built() {
    assert_eq!(nested_block(false), vec![9001]);
}

#[test]
fn a_change_handed_out_through_two_blocks_passes() {
    assert_eq!(nested_block(true), vec![]);
}

// ---- array cells at a variable index ---------------------------------------------

/// `nat`, `update`, `content_at`, `Eq` and `Lt`, set as the builtins an array is
/// read with. The answer is `Eq`.
fn array_builtins(s: &mut Setup) -> TypeConId {
    let nat_ty = s.m.nat_ty;
    let i = s.m.b.binder(Mark::Many, "i", s.m.u64_ty);
    let nat_of = s.m.b.pi(&[i], nat_ty);
    let nat = s.m.b.declare("nat", nat_of);
    // update: function (T: Type, l: List(Content(T)), n: Nat, c: Content(T))
    //     -> List(Content(T))
    let sort = s.m.b.sort();
    let t = s.m.b.erased("T", sort);
    let elem = s.m.b.var(0);
    let cell = s.m.cell_of(elem);
    let list = s.m.list_of(cell);
    let l = s.m.b.binder(Mark::Many, "l", list);
    let n = s.m.b.binder(Mark::Many, "n", nat_ty);
    let elem = s.m.b.var(2);
    let cell = s.m.cell_of(elem);
    let c = s.m.b.binder(Mark::Many, "c", cell);
    let elem = s.m.b.var(3);
    let cell = s.m.cell_of(elem);
    let result = s.m.list_of(cell);
    let update_ty = s.m.b.pi(&[t, l, n, c], result);
    let update = s.m.b.declare("update", update_ty);
    // content_at: function (T: Type, l: List(Content(T)), n: Nat) -> Content(T)
    let sort = s.m.b.sort();
    let t = s.m.b.erased("T", sort);
    let elem = s.m.b.var(0);
    let cell = s.m.cell_of(elem);
    let list = s.m.list_of(cell);
    let l = s.m.b.binder(Mark::Many, "l", list);
    let n = s.m.b.binder(Mark::Many, "n", nat_ty);
    let elem = s.m.b.var(2);
    let result = s.m.cell_of(elem);
    let content_at_ty = s.m.b.pi(&[t, l, n], result);
    let content_at = s.m.b.declare("content_at", content_at_ty);
    // Eq = type (T: Type, a: T) (b: T)
    let sort = s.m.b.sort();
    let t = s.m.b.erased("T", sort);
    let a_ty = s.m.b.var(0);
    let a = s.m.b.binder(Mark::Many, "a", a_ty);
    let b_ty = s.m.b.var(1);
    let b = s.m.b.binder(Mark::Many, "b", b_ty);
    let eq = s.m.b.declare_type("Eq", &[t, a], &[b]);
    // Lt: function (m: Nat, n: Nat) -> Type
    let m = s.m.b.binder(Mark::Many, "m", nat_ty);
    let n = s.m.b.binder(Mark::Many, "n", nat_ty);
    let sort = s.m.b.sort();
    let lt_ty = s.m.b.pi(&[m, n], sort);
    let lt = s.m.b.declare("Lt", lt_ty);
    let builtins = s.m.b.signature.builtins_mut();
    builtins.lt = Some(lt);
    builtins.nat_of_u64 = Some(nat);
    builtins.update = Some(update);
    builtins.content_at = Some(content_at);
    builtins.eq = Some(eq);
    eq
}

/// `nat(i)` of the variable at `ix`.
fn nat_of(s: &mut Setup, ix: u32) -> TermId {
    let Some(nat) = s.m.b.signature.builtins().nat_of_u64 else {
        panic!("the fixture declares `nat`");
    };
    let head = s.m.b.global(nat);
    let index = s.m.b.var(ix);
    s.m.b.app(head, &[index])
}

/// `update(Heap, content, index, cell)`.
fn updated(s: &mut Setup, content: TermId, index: TermId, cell: TermId) -> TermId {
    let Some(update) = s.m.b.signature.builtins().update else {
        panic!("the fixture declares `update`");
    };
    let head = s.m.b.global(update);
    let heap = s.m.heap_ty;
    s.m.b.app(head, &[heap, content, index, cell])
}

/// The type of the twin of an array of `Heap`.
fn heap_cells(s: &mut Setup) -> TermId {
    let heap = s.m.heap_ty;
    let cell = s.m.cell_of(heap);
    s.m.list_of(cell)
}

/// `Lt(nat(i), 2)` of the variable at `ix`.
fn below_two(s: &mut Setup, ix: u32) -> TermId {
    let Some(lt) = s.m.b.signature.builtins().lt else {
        panic!("the fixture declares `Lt`");
    };
    let head = s.m.b.global(lt);
    let index = nat_of(s, ix);
    let two = s.m.b.nat_lit(2);
    s.m.b.app(head, &[index, two])
}

/// `function (h, g, k: Heap, i, j: u64, e: <Eq(nat(i), nat(j)) or u64>,
/// oki: Lt(nat(i), 2), okj: Lt(nat(j), 2)) { buf = [h, g]; a = buf[i]; mut
/// buf[j] = k; (a, buf) }`: a cell moved out and written again at an index
/// a hypothesis equates to it, or at one nothing relates to it.
fn written_at_an_equal_index(equal: bool) -> Vec<(u16, u32)> {
    let mut s = setup();
    let eq = array_builtins(&mut s);
    let heap = s.m.heap_ty;
    let u64_ty = s.m.u64_ty;
    let h = s.m.b.written(Written::None, "h", heap);
    let g = s.m.b.written(Written::None, "g", heap);
    let k = s.m.b.written(Written::None, "k", heap);
    let i = s.m.b.written(Written::None, "i", u64_ty);
    let j = s.m.b.written(Written::None, "j", u64_ty);
    let e_ty = if equal {
        // Under h, g, k, i and j.
        let one = nat_of(&mut s, 1);
        let other = nat_of(&mut s, 0);
        let head = s.m.b.type_con(eq);
        let nat_ty = s.m.nat_ty;
        s.m.b.app(head, &[nat_ty, one, other])
    } else {
        u64_ty
    };
    let e = s.m.b.written(Written::Ghost, "e", e_ty);
    // Under h, g, k, i, j and e; then under one more.
    let oki_ty = below_two(&mut s, 2);
    let oki = s.m.b.written(Written::Ghost, "oki", oki_ty);
    let okj_ty = below_two(&mut s, 2);
    let okj = s.m.b.written(Written::Ghost, "okj", okj_ty);
    // Levels: h 0, g 1, k 2, i 3, j 4, e 5, oki 6, okj 7, buf 8, its twin
    // 9, a 10, its twin 11, the write 12, its twin 13.
    let ix = |depth: u32, level: u32| depth - 1 - level;
    // The tail, under 14.
    let a_field = s.m.b.written(Written::None, "a", heap);
    let two = s.m.b.nat_lit(2);
    let array = s.m.b.array(heap, two);
    let rest_field = s.m.b.written(Written::None, "rest", array);
    let ty = s.m.b.tuple_ty(&[a_field, rest_field]);
    let a = s.m.b.var(ix(14, 10));
    let buf = s.m.b.var(ix(14, 8));
    let tail = s.m.b.tuple(ty, &[a, buf]);
    let tail = on_line(&mut s, tail, 16);
    // The twin after the write, under 13.
    let before = s.m.b.var(ix(13, 11));
    let index = nat_of(&mut s, ix(13, 4));
    let written_k = s.m.b.var(ix(13, 2));
    let full = s.m.init_of(heap, written_k);
    let content = updated(&mut s, before, index, full);
    let list_ty = heap_cells(&mut s);
    let rest = twin(&mut s, Place::Cell(Ix(ix(13, 8))), list_ty, content, tail);
    // The write, under 12.
    let target = s.m.b.cell(ix(12, 8));
    let index = s.m.b.var(ix(12, 4));
    let target = s.m.b.index_place(target, index);
    let value = s.m.b.var(ix(12, 2));
    let write = at(&mut s, Term::Write(target, value), 12);
    let unit = s.unit_ty;
    let rest = let_in(&mut s, "_", unit, write, rest);
    // The twin after the move, under 11.
    let before = s.m.b.var(ix(11, 9));
    let index = nat_of(&mut s, ix(11, 3));
    let empty = s.m.uninit_of(heap);
    let content = updated(&mut s, before, index, empty);
    let list_ty = heap_cells(&mut s);
    let rest = twin(&mut s, Place::Cell(Ix(ix(11, 8))), list_ty, content, rest);
    // The move, under 10.
    let from = s.m.b.cell(ix(10, 8));
    let index = s.m.b.var(ix(10, 3));
    let from = s.m.b.index_place(from, index);
    let read = at(&mut s, Term::Read(from), 10);
    let rest = let_in(&mut s, "a", heap, read, rest);
    // The array and its first twin, under 8 and 9.
    let h9 = s.m.b.var(ix(9, 0));
    let g9 = s.m.b.var(ix(9, 1));
    let items = s.m.list_ctors(heap, &[h9, g9]);
    let first = s.m.cells_of(heap, items);
    let list_ty = heap_cells(&mut s);
    let rest = twin(&mut s, Place::Cell(Ix(0)), list_ty, first, rest);
    let h8 = s.m.b.var(ix(8, 0));
    let g8 = s.m.b.var(ix(8, 1));
    let literal = s.m.b.list(heap, &[h8, g8]);
    let two = s.m.b.nat_lit(2);
    let array = s.m.b.array(heap, two);
    let body = let_in(&mut s, "buf", array, literal, rest);
    let body = s.m.b.lam(&[h, g, k, i, j, e, oki, okj], body);
    found(s, body, &*nothing())
}

#[test]
fn a_cell_written_again_at_an_index_a_hypothesis_equates_passes() {
    assert_eq!(written_at_an_equal_index(true), vec![]);
}

#[test]
fn a_cell_written_at_an_index_nothing_relates_is_refused() {
    assert_eq!(
        written_at_an_equal_index(false),
        vec![(4005, 12), (4005, 16)]
    );
}
