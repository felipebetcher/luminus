//! The rule of lends (`lang.md` 4.6), on terms made by hand with
//! `lus_core::testing`.
//!
//! Each test builds the body of one function as the elaborator would build
//! it and reads the errors the pass gives, as the code and the origin each
//! stands at. An origin is the line a term would stand on.

use lus_core::check::lends::check_body;
use lus_core::check::usage;
use lus_core::check::{CheckCode, CheckError, CheckInfo};
use lus_core::ids::{Class, GlobalId, Ix, Origin, PlaceId, TermId};
use lus_core::term::{Binder, FixKind, LendKind, LetData, Term, Unfold, Written};
use lus_core::testing::Memory;

// ---- making terms --------------------------------------------------------------

/// The memory fixture, with `Unit` declared `* type` as the prelude does.
fn fixture() -> Memory {
    let mut m = Memory::new();
    let unit = m.b.declare_type_of("Unit", &[], &[], Some(Class::Many));
    let _ = m.b.declare_ctor(unit, "unit", &[], &[]);
    m.b.signature.builtins_mut().unit = Some(unit);
    m
}

fn unit(m: &mut Memory) -> TermId {
    match m.b.signature.builtins().unit {
        Some(id) => m.b.type_con(id),
        None => panic!("the fixture declares `Unit`"),
    }
}

fn at(m: &mut Memory, term: Term, origin: u32) -> TermId {
    m.b.add_at(term, Origin(origin))
}

fn var(m: &mut Memory, ix: u32) -> TermId {
    m.b.var(ix)
}

fn let_of(
    m: &mut Memory,
    written: Written,
    name: &str,
    ty: TermId,
    value: TermId,
    body: TermId,
) -> TermId {
    let name = m.b.name(name);
    let id = m.b.store.add_let(LetData {
        name,
        ty,
        written,
        twin_of: None,
        value,
        body,
    });
    m.b.add(Term::Let(id))
}

fn let_in(m: &mut Memory, name: &str, ty: TermId, value: TermId, body: TermId) -> TermId {
    let_of(m, Written::None, name, ty, value, body)
}

/// `_ = write place value;` then `body`, the write standing at `origin`.
fn write_then(m: &mut Memory, place: PlaceId, value: TermId, origin: u32, body: TermId) -> TermId {
    let write = at(m, Term::Write(place, value), origin);
    let ty = unit(m);
    let_in(m, "_", ty, write, body)
}

/// `Ref(u64, place)` and `Mut(u64, place)`.
fn reader(m: &mut Memory, place: PlaceId) -> TermId {
    m.b.ref_ty(m.u64_ty, place)
}

fn writer(m: &mut Memory, place: PlaceId) -> TermId {
    m.b.mut_ty(m.u64_ty, place)
}

/// `p.deref` read, where `p` is the variable at `ix` and holds a lend.
fn deref(m: &mut Memory, ix: u32, origin: u32) -> TermId {
    let cell = m.b.cell(ix);
    let pointee = m.b.val_place(cell);
    at(m, Term::Read(pointee), origin)
}

fn lend(m: &mut Memory, kind: LendKind, place: PlaceId, origin: u32) -> TermId {
    at(m, Term::Lend(kind, place), origin)
}

/// `function (x: u64) { body }`.
fn over_x(m: &mut Memory, body: TermId) -> TermId {
    let x = m.b.binder(lus_core::ids::Mark::Many, "x", m.u64_ty);
    m.b.lam(&[x], body)
}

fn runtime(m: &mut Memory, name: &str, ty: TermId) -> Binder {
    m.b.written(Written::None, name, ty)
}

fn errors(mut m: Memory, body: TermId) -> Vec<CheckError> {
    let mut levels = m.b.level_graph();
    let mut cx = m.b.take_cx();
    match check_body(&mut cx, &mut levels, body) {
        Ok(errors) => errors,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// Each error as its code and the line it stands on.
fn found(errors: &[CheckError]) -> Vec<(u16, u32)> {
    errors
        .iter()
        .map(|error| (error.code.number(), error.origin.0))
        .collect()
}

/// `b = x; r = ref b;` then `rest`, which stands under `x`, `b` and `r`.
fn lent_local(m: &mut Memory, kind: LendKind, rest: TermId) -> TermId {
    let b = m.b.cell(0);
    let made = lend(m, kind, b, 11);
    let b = m.b.cell(0);
    let ty = match kind {
        LendKind::Ref => reader(m, b),
        LendKind::Mut => writer(m, b),
    };
    let inner = let_in(m, "r", ty, made, rest);
    let x = var(m, 0);
    let u64_ty = m.u64_ty;
    let body = let_in(m, "b", u64_ty, x, inner);
    over_x(m, body)
}

// ---- alive -----------------------------------------------------------------------

#[test]
fn a_write_after_the_last_use_of_a_reader_passes() {
    let mut m = fixture();
    // y = r.deref; write b = 5; y
    let back = var(&mut m, 1);
    let five = m.b.u64_lit(5);
    let b = m.b.cell(2);
    let tail = write_then(&mut m, b, five, 30, back);
    let read = deref(&mut m, 0, 20);
    let u64_ty = m.u64_ty;
    let rest = let_in(&mut m, "y", u64_ty, read, tail);
    let body = lent_local(&mut m, LendKind::Ref, rest);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_write_before_the_last_use_of_a_reader_is_refused() {
    let mut m = fixture();
    // write b = 5; y = r.deref; y
    let back = var(&mut m, 0);
    let read = deref(&mut m, 1, 20);
    let u64_ty = m.u64_ty;
    let tail = let_in(&mut m, "y", u64_ty, read, back);
    let five = m.b.u64_lit(5);
    let b = m.b.cell(1);
    let rest = write_then(&mut m, b, five, 30, tail);
    let body = lent_local(&mut m, LendKind::Ref, rest);
    let errors = errors(m, body);
    assert_eq!(found(&errors), vec![(4012, 30)]);
    assert_eq!(errors[0].related, vec![(Origin(20), "still used here")]);
}

#[test]
fn a_mention_in_a_ghost_does_not_keep_a_lend_alive() {
    let mut m = fixture();
    // write b = 5; k: 0 Ref(u64, b) = r; x
    let back = var(&mut m, 4);
    let r = var(&mut m, 1);
    let b = m.b.cell(3);
    let ty = reader(&mut m, b);
    let tail = let_of(&mut m, Written::Ghost, "k", ty, r, back);
    let five = m.b.u64_lit(5);
    let b = m.b.cell(1);
    let rest = write_then(&mut m, b, five, 30, tail);
    let body = lent_local(&mut m, LendKind::Ref, rest);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- cites -----------------------------------------------------------------------

#[test]
fn a_tuple_that_holds_a_reader_cites_its_cell() {
    let mut m = fixture();
    // t = (f = r); write b = 5; u = t; x
    let back = var(&mut m, 4);
    let t = at(&mut m, Term::Var(Ix(1)), 40);
    let b = m.b.cell(3);
    let field_ty = reader(&mut m, b);
    let field = m.b.written(Written::None, "f", field_ty);
    let pair_ty = m.b.tuple_ty(&[field]);
    let tail = let_in(&mut m, "u", pair_ty, t, back);
    let five = m.b.u64_lit(5);
    let b = m.b.cell(2);
    let rest = write_then(&mut m, b, five, 30, tail);
    let r = var(&mut m, 0);
    let b = m.b.cell(1);
    let field_ty = reader(&mut m, b);
    let field = m.b.written(Written::None, "f", field_ty);
    let pair_ty = m.b.tuple_ty(&[field]);
    let tuple = m.b.tuple(pair_ty, &[r]);
    let b = m.b.cell(1);
    let field_ty = reader(&mut m, b);
    let field = m.b.written(Written::None, "f", field_ty);
    let pair_ty = m.b.tuple_ty(&[field]);
    let rest = let_in(&mut m, "t", pair_ty, tuple, rest);
    let body = lent_local(&mut m, LendKind::Ref, rest);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

// ---- the rule --------------------------------------------------------------------

/// `y = b; w = r; x`, under `x`, `b` and `r`: a read of `b` while `r` lives.
fn read_beside(m: &mut Memory, kind: LendKind) -> TermId {
    let back = var(m, 4);
    let r = var(m, 1);
    let b = m.b.cell(2);
    let ty = match kind {
        LendKind::Ref => reader(m, b),
        LendKind::Mut => writer(m, b),
    };
    let tail = let_in(m, "w", ty, r, back);
    let b = m.b.cell(1);
    let read = at(m, Term::Read(b), 20);
    let u64_ty = m.u64_ty;
    let rest = let_in(m, "y", u64_ty, read, tail);
    lent_local(m, kind, rest)
}

#[test]
fn a_read_beside_a_live_reader_passes() {
    let mut m = fixture();
    let body = read_beside(&mut m, LendKind::Ref);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_read_beside_a_live_writer_is_refused() {
    let mut m = fixture();
    let body = read_beside(&mut m, LendKind::Mut);
    assert_eq!(found(&errors(m, body)), vec![(4012, 20)]);
}

#[test]
fn a_mut_beside_two_live_readers_is_refused() {
    let mut m = fixture();
    // s = ref b; w = mut b; y = r.deref; x
    let back = var(&mut m, 5);
    let read = deref(&mut m, 2, 40);
    let u64_ty = m.u64_ty;
    let tail = let_in(&mut m, "y", u64_ty, read, back);
    let b = m.b.cell(2);
    let made = lend(&mut m, LendKind::Mut, b, 30);
    let b = m.b.cell(2);
    let ty = writer(&mut m, b);
    let rest = let_in(&mut m, "w", ty, made, tail);
    let b = m.b.cell(1);
    let made = lend(&mut m, LendKind::Ref, b, 20);
    let b = m.b.cell(1);
    let ty = reader(&mut m, b);
    let rest = let_in(&mut m, "s", ty, made, rest);
    let body = lent_local(&mut m, LendKind::Ref, rest);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

/// `function (buf: Array(u64, 2), i: u64, j: u64, [apart: 0 Not(Eq(Nat, i, j))])
/// { r = ref buf[first]; write buf[second] = 5; y = r.deref; y }`.
fn two_cells(m: &mut Memory, proof: bool, first: Index, second: Index) -> TermId {
    let sort = m.b.sort();
    let not = m.b.declare("Not", sort);
    let eq_params = {
        let sort = m.b.sort();
        let t = m.b.erased("T", sort);
        let a = m.b.var(0);
        let a = m.b.erased("a", a);
        let bty = m.b.var(1);
        let b = m.b.erased("b", bty);
        vec![t, a, b]
    };
    let eq = m.b.declare_type("Eq", &eq_params, &[]);
    m.b.signature.builtins_mut().eq = Some(eq);
    m.b.signature.builtins_mut().not = Some(not);
    let two = m.b.nat_lit(2);
    let array = m.b.array(m.u64_ty, two);
    let mut params = vec![
        runtime(m, "buf", array),
        runtime(m, "i", m.u64_ty),
        runtime(m, "j", m.u64_ty),
    ];
    if proof {
        let eq_head = m.b.type_con(eq);
        let i = m.b.var(1);
        let j = m.b.var(0);
        let nat = m.nat_ty;
        let equal = m.b.app(eq_head, &[nat, i, j]);
        let not_head = m.b.global(not);
        let fact = m.b.app(not_head, &[equal]);
        params.push(m.b.erased("apart", fact));
    }
    let above = u32::from(proof);
    let index = |m: &mut Memory, which: Index, extra: u32| -> TermId {
        match which {
            Index::Lit(n) => m.b.u64_lit(n),
            Index::I => m.b.var(1 + above + extra),
            Index::J => m.b.var(above + extra),
        }
    };
    // Under the parameters, then `r`, then `_`, then `y`.
    let back = var(m, 0);
    let read = deref(m, 1, 40);
    let u64_ty = m.u64_ty;
    let tail = let_in(m, "y", u64_ty, read, back);
    let buf = m.b.cell(3 + above);
    let at_second = index(m, second, 1);
    let cell = m.b.index_place(buf, at_second);
    let five = m.b.u64_lit(5);
    let rest = write_then(m, cell, five, 30, tail);
    let buf = m.b.cell(2 + above);
    let at_first = index(m, first, 0);
    let cell = m.b.index_place(buf, at_first);
    let made = lend(m, LendKind::Ref, cell, 20);
    let buf = m.b.cell(2 + above);
    let at_first = index(m, first, 0);
    let cell = m.b.index_place(buf, at_first);
    let ty = reader(m, cell);
    let body = let_in(m, "r", ty, made, rest);
    m.b.lam(&params, body)
}

#[derive(Clone, Copy)]
enum Index {
    Lit(u64),
    I,
    J,
}

#[test]
fn cells_at_two_closed_indices_are_apart() {
    let mut m = fixture();
    let body = two_cells(&mut m, false, Index::Lit(0), Index::Lit(1));
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_cell_at_one_closed_index_overlaps_itself() {
    let mut m = fixture();
    let body = two_cells(&mut m, false, Index::Lit(1), Index::Lit(1));
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn cells_at_two_indices_nothing_decides_overlap() {
    let mut m = fixture();
    let body = two_cells(&mut m, false, Index::I, Index::J);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn cells_at_two_indices_a_proof_decides_are_apart() {
    let mut m = fixture();
    let body = two_cells(&mut m, true, Index::I, Index::J);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_consumed_pointer_frees_the_cell_a_live_reader_cites() {
    let mut m = fixture();
    // function (a: 0 Place, p: Ptr(u64, heap, whole, a)) {
    //     r = ref p.deref; _ = drop(p); y = r.deref; y
    // }
    let unit_ty = unit(&mut m);
    let a = m.b.erased("a", m.place_ty);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let q = runtime(&mut m, "q", ptr);
    let drop_ty = m.b.pi(&[a, q], unit_ty);
    let drop = m.b.declare("drop", drop_ty);
    let a = m.b.erased("a", m.place_ty);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = runtime(&mut m, "p", ptr);
    // Under a, p, r, _: y = r.deref; y
    let back = var(&mut m, 0);
    let read = deref(&mut m, 1, 40);
    let u64_ty = m.u64_ty;
    let tail = let_in(&mut m, "y", u64_ty, read, back);
    // Under a, p, r: _ = drop(a, p)
    let head = m.b.global(drop);
    let alloc = var(&mut m, 2);
    let p_now = var(&mut m, 1);
    let call = at_app(&mut m, head, &[alloc, p_now], 30);
    let unit_ty = unit(&mut m);
    let rest = let_in(&mut m, "_", unit_ty, call, tail);
    let p_cell = m.b.cell(0);
    let pointee = m.b.val_place(p_cell);
    let made = lend(&mut m, LendKind::Ref, pointee, 20);
    let p_cell = m.b.cell(0);
    let pointee = m.b.val_place(p_cell);
    let ty = reader(&mut m, pointee);
    let body = let_in(&mut m, "r", ty, made, rest);
    let body = m.b.lam(&[a, p], body);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

fn at_app(m: &mut Memory, fun: TermId, args: &[TermId], origin: u32) -> TermId {
    let range = m.b.store.add_terms(args);
    m.b.add_at(Term::App(fun, range), Origin(origin))
}

#[test]
fn a_write_through_a_reader_is_refused() {
    let mut m = fixture();
    // function (c: 0 Place, r: Ref(u64, c)) { write r.deref = 1; 0 }
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = reader(&mut m, place);
    let r = runtime(&mut m, "r", ty);
    let zero = m.b.u64_lit(0);
    let r_cell = m.b.cell(0);
    let pointee = m.b.val_place(r_cell);
    let one = m.b.u64_lit(1);
    let body = write_then(&mut m, pointee, one, 30, zero);
    let body = m.b.lam(&[c, r], body);
    assert_eq!(found(&errors(m, body)), vec![(4010, 30)]);
}

// ---- calls -----------------------------------------------------------------------

/// A function of two lends of `u64`, each over a cell of its own.
fn two_lends(m: &mut Memory, first: LendKind, second: LendKind) -> GlobalId {
    let c1 = m.b.erased("c1", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = match first {
        LendKind::Ref => reader(m, place),
        LendKind::Mut => writer(m, place),
    };
    let one = runtime(m, "one", ty);
    let c2 = m.b.erased("c2", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = match second {
        LendKind::Ref => reader(m, place),
        LendKind::Mut => writer(m, place),
    };
    let other = runtime(m, "other", ty);
    let result = m.b.pi(&[c1, one, c2, other], m.u64_ty);
    m.b.declare("two", result)
}

fn call_two(m: &mut Memory, first: LendKind, second: LendKind) -> TermId {
    let two = two_lends(m, first, second);
    // function (x: u64) { b = x; two(b, first b, b, second b) }
    let b = m.b.cell(0);
    let c1 = m.b.place_term(b);
    let b = m.b.cell(0);
    let one = lend(m, first, b, 21);
    let b = m.b.cell(0);
    let c2 = m.b.place_term(b);
    let b = m.b.cell(0);
    let other = lend(m, second, b, 22);
    let head = m.b.global(two);
    let call = at_app(m, head, &[c1, one, c2, other], 20);
    let x = var(m, 0);
    let u64_ty = m.u64_ty;
    let body = let_in(m, "b", u64_ty, x, call);
    over_x(m, body)
}

#[test]
fn two_readers_of_one_cell_in_one_call_pass() {
    let mut m = fixture();
    let body = call_two(&mut m, LendKind::Ref, LendKind::Ref);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_mut_beside_a_reader_of_one_cell_in_one_call_is_refused() {
    let mut m = fixture();
    let body = call_two(&mut m, LendKind::Mut, LendKind::Ref);
    assert_eq!(found(&errors(m, body)), vec![(4009, 22)]);
}

#[test]
fn a_writer_stored_twice_is_unique() {
    let mut m = fixture();
    // function (c: 0 Place, w: Mut(u64, c)) { (w, w) }
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(&mut m, place);
    let w = runtime(&mut m, "w", ty);
    let place = m.b.abstract_place(1);
    let first_ty = writer(&mut m, place);
    let first = m.b.written(Written::None, "first", first_ty);
    let place = m.b.abstract_place(2);
    let second_ty = writer(&mut m, place);
    let second = m.b.written(Written::None, "second", second_ty);
    let pair = m.b.tuple_ty(&[first, second]);
    let one = var(&mut m, 0);
    let other = at(&mut m, Term::Var(Ix(0)), 31);
    let body = m.b.tuple(pair, &[one, other]);
    let body = m.b.lam(&[c, w], body);
    let mut levels = m.b.level_graph();
    let mut cx = m.b.take_cx();
    let mut info = CheckInfo::default();
    let found = match usage::check_body(&mut cx, &mut levels, &mut info, body) {
        Ok(found) => found,
        Err(error) => panic!("the core said: {error}"),
    };
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].error.code, CheckCode::Usage);
    assert!(
        found[0]
            .error
            .notes
            .iter()
            .any(|note| note.contains("unique"))
    );
}

// ---- scope -----------------------------------------------------------------------

#[test]
fn a_lend_of_a_parameter_held_by_value_that_is_returned_is_refused() {
    let mut m = fixture();
    // function (x: u64) { ref x }
    let x = m.b.cell(0);
    let body = lend(&mut m, LendKind::Ref, x, 10);
    let body = over_x(&mut m, body);
    assert_eq!(found(&errors(m, body)), vec![(4013, 10)]);
}

#[test]
fn a_reader_parameter_that_is_returned_passes() {
    let mut m = fixture();
    // function (c: 0 Place, r: Ref(u64, c)) { r }
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = reader(&mut m, place);
    let r = runtime(&mut m, "r", ty);
    let body = var(&mut m, 0);
    let body = m.b.lam(&[c, r], body);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- loops -----------------------------------------------------------------------

/// `b = x; r = ref b; y = loop (n: u64 = 0) { inner }; after`, where `inner`
/// stands under `x, b, r, n, loop` and `after` under `x, b, r, y`.
fn with_loop(m: &mut Memory, inner: TermId, after: TermId) -> TermId {
    let n = runtime(m, "n", m.u64_ty);
    let u64_ty = m.u64_ty;
    let looped = m.b.fix_of_kind(
        "again",
        FixKind::Loop,
        &[n],
        u64_ty,
        inner,
        Unfold::Transparent,
    );
    let zero = m.b.u64_lit(0);
    let run = m.b.app(looped, &[zero]);
    let rest = let_in(m, "y", u64_ty, run, after);
    lent_local(m, LendKind::Ref, rest)
}

#[test]
fn a_lend_used_inside_a_loop_dies_after_it() {
    let mut m = fixture();
    // loop { r.deref }; write b = 5; y
    let inner = deref(&mut m, 2, 40);
    let back = var(&mut m, 1);
    let five = m.b.u64_lit(5);
    let b = m.b.cell(2);
    let after = write_then(&mut m, b, five, 50, back);
    let body = with_loop(&mut m, inner, after);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_write_in_a_loop_is_refused_by_the_next_turn() {
    let mut m = fixture();
    // loop { z = r.deref; write b = n; z }: the next turn reads r again.
    let back = var(&mut m, 1);
    let n = var(&mut m, 2);
    let b = m.b.cell(4);
    let tail = write_then(&mut m, b, n, 45, back);
    let read = deref(&mut m, 2, 40);
    let u64_ty = m.u64_ty;
    let inner = let_in(&mut m, "z", u64_ty, read, tail);
    let after = var(&mut m, 0);
    let body = with_loop(&mut m, inner, after);
    assert_eq!(found(&errors(m, body)), vec![(4012, 45)]);
}

#[test]
fn a_lend_of_a_state_passed_to_the_next_turn_is_refused() {
    let mut m = fixture();
    // function (x: u64) { loop (s: Ref(u64) = ref x) { again(s = ref s) } }:
    // the state `s` dies when the turn ends, so the next turn would read a
    // dead cell.
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = reader(&mut m, place);
    let s = runtime(&mut m, "s", ty);
    let own = m.b.cell(1);
    let made = lend(&mut m, LendKind::Ref, own, 30);
    let own = m.b.cell(1);
    let place_arg = m.b.place_term(own);
    let again = var(&mut m, 0);
    let call = m.b.app(again, &[place_arg, made]);
    let u64_ty = m.u64_ty;
    let looped = m.b.fix_of_kind(
        "again",
        FixKind::Loop,
        &[c, s],
        u64_ty,
        call,
        Unfold::Transparent,
    );
    let x = m.b.cell(0);
    let first_place = m.b.place_term(x);
    let x = m.b.cell(0);
    let first = m.b.lend(LendKind::Ref, x);
    let body = m.b.app(looped, &[first_place, first]);
    let body = over_x(&mut m, body);
    let found = found(&errors(m, body));
    assert!(found.contains(&(4013, 30)), "{found:?}");
}

#[test]
fn a_body_with_no_memory_is_not_walked() {
    let mut m = fixture();
    let body = var(&mut m, 0);
    let body = over_x(&mut m, body);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- branches ----------------------------------------------------------------------

/// `function (x: u64, flag: Flag) { b = x; r = ref b; match flag {
/// .Yes => { write b = 5; then } .No => r.deref } }`, with `then` the value
/// of the first branch: `x`, or `r.deref` again.
fn branch_after_a_write(m: &mut Memory, reads_again: bool) -> TermId {
    let flag = m.b.declare_type_of("Flag", &[], &[], Some(Class::Many));
    let yes = m.b.declare_ctor(flag, "Yes", &[], &[]);
    let no = m.b.declare_ctor(flag, "No", &[], &[]);
    // Under x, flag, b, r, _.
    let then = if reads_again {
        deref(m, 1, 40)
    } else {
        var(m, 4)
    };
    let five = m.b.u64_lit(5);
    let b = m.b.cell(1);
    let first = write_then(m, b, five, 30, then);
    let second = deref(m, 0, 50);
    let scrutinee = var(m, 2);
    let u64_ty = m.u64_ty;
    let body =
        m.b.match_on(scrutinee, flag, u64_ty, &[(yes, first), (no, second)]);
    let b = m.b.cell(0);
    let made = lend(m, LendKind::Ref, b, 11);
    let b = m.b.cell(0);
    let ty = reader(m, b);
    let body = let_in(m, "r", ty, made, body);
    let x = var(m, 1);
    let body = let_in(m, "b", u64_ty, x, body);
    let x = runtime(m, "x", u64_ty);
    let flag_ty = m.b.type_con(flag);
    let flag = runtime(m, "flag", flag_ty);
    m.b.lam(&[x, flag], body)
}

#[test]
fn a_branch_that_does_not_mention_a_lend_again_may_write_its_cell() {
    let mut m = fixture();
    let body = branch_after_a_write(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_branch_that_mentions_a_lend_again_may_not_write_its_cell() {
    let mut m = fixture();
    let body = branch_after_a_write(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}
