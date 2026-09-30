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

/// The errors of a body that is no definition's.
fn errors(m: Memory, body: TermId) -> Vec<CheckError> {
    errors_in(m, &[], body)
}

/// The errors of the body of a definition, with the definition and the
/// others of its cycle.
fn errors_in(mut m: Memory, cycle: &[GlobalId], body: TermId) -> Vec<CheckError> {
    let mut levels = m.b.level_graph();
    let mut cx = m.b.take_cx();
    match check_body(&mut cx, &mut levels, cycle, body) {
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

// ---- every body ----------------------------------------------------------------------

/// `drop: (a: 0 Place, q: Ptr(u64, heap, whole, a)) -> Unit`.
fn drop_fn(m: &mut Memory) -> GlobalId {
    let unit_ty = unit(m);
    let a = m.b.erased("a", m.place_ty);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let q = runtime(m, "q", ptr);
    let drop_ty = m.b.pi(&[a, q], unit_ty);
    m.b.declare("drop", drop_ty)
}

/// `function (a: 0 Place, p: Ptr(u64, heap, whole, a), r: Ref(u64,
/// p.deref)) { _ = drop(a, p); tail }`, `tail` under `a, p, r, _`.
fn drop_beside_reader(m: &mut Memory, tail: TermId) -> TermId {
    let drop = drop_fn(m);
    let a = m.b.erased("a", m.place_ty);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = runtime(m, "p", ptr);
    let p_cell = m.b.cell(0);
    let pointee = m.b.val_place(p_cell);
    let rty = reader(m, pointee);
    let r = runtime(m, "r", rty);
    let head = m.b.global(drop);
    let alloc = var(m, 2);
    let p_now = var(m, 1);
    let call = at_app(m, head, &[alloc, p_now], 30);
    let unit_ty = unit(m);
    let body = let_in(m, "_", unit_ty, call, tail);
    m.b.lam(&[a, p, r], body)
}

#[test]
fn a_body_with_no_read_write_or_lend_still_frees_a_cell_a_reader_cites() {
    let mut m = fixture();
    // The reader is returned after its cell is freed.
    let tail = var(&mut m, 1);
    let body = drop_beside_reader(&mut m, tail);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_body_with_no_read_write_or_lend_that_drops_the_reader_passes() {
    let mut m = fixture();
    let tail = m.b.u64_lit(0);
    let body = drop_beside_reader(&mut m, tail);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a writer parameter --------------------------------------------------------------

/// `function (c: 0 Place, w: Mut(u64, c)) { body }`, `body` under `c, w`.
fn over_writer(m: &mut Memory, body: TermId) -> TermId {
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    m.b.lam(&[c, w], body)
}

#[test]
fn a_writer_parameter_written_twice_and_returned_passes() {
    let mut m = fixture();
    // write w.deref = 5; write w.deref = 6; w
    let back = var(&mut m, 1);
    let cell = m.b.cell(1);
    let pointee = m.b.val_place(cell);
    let six = m.b.u64_lit(6);
    let second = write_then(&mut m, pointee, six, 31, back);
    let cell = m.b.cell(0);
    let pointee = m.b.val_place(cell);
    let five = m.b.u64_lit(5);
    let first = write_then(&mut m, pointee, five, 30, second);
    let body = over_writer(&mut m, first);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_writer_parameter_read_then_returned_passes() {
    let mut m = fixture();
    // y = w.deref; w
    let back = var(&mut m, 1);
    let read = deref(&mut m, 0, 30);
    let u64_ty = m.u64_ty;
    let body = let_in(&mut m, "y", u64_ty, read, back);
    let body = over_writer(&mut m, body);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `r2 = ref w.deref; middle; r2.deref`, `middle` under `c, w, r2` and
/// standing at line 40.
fn reader_of_writer(m: &mut Memory, middle: TermId, reads_after: bool) -> TermId {
    let back = if reads_after {
        deref(m, 1, 50)
    } else {
        m.b.u64_lit(0)
    };
    let unit_ty = unit(m);
    let rest = let_in(m, "_", unit_ty, middle, back);
    let w_cell = m.b.cell(0);
    let pointee = m.b.val_place(w_cell);
    let made = lend(m, LendKind::Ref, pointee, 30);
    let w_cell = m.b.cell(0);
    let pointee = m.b.val_place(w_cell);
    let rty = reader(m, pointee);
    let body = let_in(m, "r2", rty, made, rest);
    over_writer(m, body)
}

#[test]
fn a_write_through_a_writer_while_a_reader_of_it_lives_is_refused() {
    let mut m = fixture();
    let w_cell = m.b.cell(1);
    let pointee = m.b.val_place(w_cell);
    let five = m.b.u64_lit(5);
    let write = at(&mut m, Term::Write(pointee, five), 40);
    let body = reader_of_writer(&mut m, write, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 40)]);
}

#[test]
fn a_read_through_a_reader_of_a_writer_then_the_writer_passes() {
    let mut m = fixture();
    // r2 = ref w.deref; y = r2.deref; write w.deref = 5; 0
    let zero = m.b.u64_lit(0);
    let w_cell = m.b.cell(2);
    let pointee = m.b.val_place(w_cell);
    let five = m.b.u64_lit(5);
    let tail = write_then(&mut m, pointee, five, 40, zero);
    let read = deref(&mut m, 0, 35);
    let u64_ty = m.u64_ty;
    let rest = let_in(&mut m, "y", u64_ty, read, tail);
    let w_cell = m.b.cell(0);
    let pointee = m.b.val_place(w_cell);
    let made = lend(&mut m, LendKind::Ref, pointee, 30);
    let w_cell = m.b.cell(0);
    let pointee = m.b.val_place(w_cell);
    let rty = reader(&mut m, pointee);
    let body = let_in(&mut m, "r2", rty, made, rest);
    let body = over_writer(&mut m, body);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a lend passed bare ------------------------------------------------------------

/// `g: (c: 0 Place, w: Mut(u64, c)) -> Unit`.
fn takes_writer(m: &mut Memory) -> GlobalId {
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let unit_ty = unit(m);
    let g_ty = m.b.pi(&[c, w], unit_ty);
    m.b.declare("g", g_ty)
}

/// `g(c, w)` under `c, w, r2`.
fn pass_writer(m: &mut Memory) -> TermId {
    let g = takes_writer(m);
    let head = m.b.global(g);
    let c = var(m, 2);
    let w = var(m, 1);
    at_app(m, head, &[c, w], 40)
}

#[test]
fn a_writer_passed_bare_while_a_reader_of_its_cell_lives_is_refused() {
    let mut m = fixture();
    let call = pass_writer(&mut m);
    let body = reader_of_writer(&mut m, call, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 40)]);
}

#[test]
fn a_writer_passed_bare_after_the_last_use_of_a_reader_passes() {
    let mut m = fixture();
    let call = pass_writer(&mut m);
    let body = reader_of_writer(&mut m, call, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_writer_passed_bare_beside_a_reader_parameter_of_its_cell_is_refused() {
    let mut m = fixture();
    // function (c, w: Mut(u64, c), r2: Ref(u64, c)) { _ = g(c, w); r2.deref }
    let call = pass_writer(&mut m);
    let back = deref(&mut m, 1, 50);
    let unit_ty = unit(&mut m);
    let body = let_in(&mut m, "_", unit_ty, call, back);
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(&mut m, place);
    let w = runtime(&mut m, "w", ty);
    let place = m.b.abstract_place(1);
    let rty = reader(&mut m, place);
    let r2 = runtime(&mut m, "r2", rty);
    let body = m.b.lam(&[c, w, r2], body);
    assert_eq!(found(&errors(m, body)), vec![(4012, 40)]);
}

// ---- a scrutinee -------------------------------------------------------------------

/// `function (x: u64, flag: Flag) { b = x; r = ref b; match { write b = 5;
/// flag } { .Yes => yes .No => 0 } }`, `yes` under `x, flag, b, r`.
fn scrutinee_writes(m: &mut Memory, reads: bool) -> TermId {
    let flag = m.b.declare_type_of("Flag", &[], &[], Some(Class::Many));
    let yes = m.b.declare_ctor(flag, "Yes", &[], &[]);
    let no = m.b.declare_ctor(flag, "No", &[], &[]);
    let first = if reads {
        deref(m, 0, 50)
    } else {
        m.b.u64_lit(1)
    };
    let second = m.b.u64_lit(0);
    let flag_now = var(m, 3);
    let five = m.b.u64_lit(5);
    let b = m.b.cell(1);
    let scrutinee = write_then(m, b, five, 30, flag_now);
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
fn a_scrutinee_that_writes_a_cell_a_branch_reads_a_lend_of_is_refused() {
    let mut m = fixture();
    let body = scrutinee_writes(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_scrutinee_that_writes_a_cell_no_branch_reads_a_lend_of_passes() {
    let mut m = fixture();
    let body = scrutinee_writes(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a match on a path ---------------------------------------------------------------

/// `Box(a: 0 Place)` of class `1` with one field `p: Ptr(u64, heap, whole,
/// a)`.
fn boxed(m: &mut Memory) -> (lus_core::ids::TypeConId, lus_core::ids::CtorId) {
    let place_ty = m.place_ty;
    let a = m.b.erased("a", place_ty);
    let boxt = m.b.declare_type_of("Box", &[a], &[], Some(Class::One));
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = runtime(m, "p", ptr);
    let boxc = m.b.declare_ctor(boxt, "Box", &[p], &[]);
    (boxt, boxc)
}

/// `function (a: 0 Place, s: Box(a)) { r = ref s.p.deref; match s {
/// .Box(b) => branch } }`, `branch` under `a, s, r, b`.
fn match_on_box(m: &mut Memory, branch: TermId, tail: Option<TermId>) -> TermId {
    let (boxt, boxc) = boxed(m);
    let place_ty = m.place_ty;
    let a = m.b.erased("a", place_ty);
    let head = m.b.type_con(boxt);
    let av = m.b.var(0);
    let s_ty = m.b.app(head, &[av]);
    let s = runtime(m, "s", s_ty);
    let scrutinee = var(m, 1);
    let u64_ty = m.u64_ty;
    let matched = m.b.match_on(scrutinee, boxt, u64_ty, &[(boxc, branch)]);
    let body = match tail {
        Some(tail) => let_in(m, "y", u64_ty, matched, tail),
        None => matched,
    };
    let s_cell = m.b.cell(0);
    let field = m.b.proj_place(s_cell, 0, "p");
    let pointee = m.b.val_place(field);
    let made = lend(m, LendKind::Ref, pointee, 11);
    let s_cell = m.b.cell(0);
    let field = m.b.proj_place(s_cell, 0, "p");
    let pointee = m.b.val_place(field);
    let rty = reader(m, pointee);
    let body = let_in(m, "r", rty, made, body);
    m.b.lam(&[a, s], body)
}

#[test]
fn a_match_on_a_path_that_holds_a_pointer_frees_nothing() {
    let mut m = fixture();
    // y = match s { .Box(b) => 0 }; r.deref
    let zero = m.b.u64_lit(0);
    let tail = deref(&mut m, 1, 50);
    let body = match_on_box(&mut m, zero, Some(tail));
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_field_bound_by_a_match_on_a_path_and_freed_frees_its_cell() {
    let mut m = fixture();
    // match s { .Box(b) => { _ = drop(a, b); r.deref } }
    let drop = drop_fn(&mut m);
    let read = deref(&mut m, 2, 50);
    let head = m.b.global(drop);
    let alloc = var(&mut m, 3);
    let b = var(&mut m, 0);
    let call = at_app(&mut m, head, &[alloc, b], 40);
    let unit_ty = unit(&mut m);
    let branch = let_in(&mut m, "_", unit_ty, call, read);
    let body = match_on_box(&mut m, branch, None);
    assert_eq!(found(&errors(m, body)), vec![(4012, 40)]);
}

// ---- a reader held in a value --------------------------------------------------------

/// `function (c: 0 Place, s: (r: Ref(u64, c))) { body }`, the write or the
/// read standing at line 30.
fn reader_in_field(m: &mut Memory, writes: bool) -> TermId {
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let rty = reader(m, place);
    let field = m.b.written(Written::None, "r", rty);
    let tty = m.b.tuple_ty(&[field]);
    let s = runtime(m, "s", tty);
    let s_cell = m.b.cell(0);
    let field = m.b.proj_place(s_cell, 0, "r");
    let pointee = m.b.val_place(field);
    let body = if writes {
        let zero = m.b.u64_lit(0);
        let one = m.b.u64_lit(1);
        write_then(m, pointee, one, 30, zero)
    } else {
        at(m, Term::Read(pointee), 30)
    };
    m.b.lam(&[c, s], body)
}

#[test]
fn a_write_through_a_reader_held_in_a_field_is_refused() {
    let mut m = fixture();
    let body = reader_in_field(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4010, 30)]);
}

#[test]
fn a_read_through_a_reader_held_in_a_field_passes() {
    let mut m = fixture();
    let body = reader_in_field(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_mut_through_a_reader_is_refused() {
    let mut m = fixture();
    // function (c: 0 Place, r: Ref(u64, c)) { mut r.deref }
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = reader(&mut m, place);
    let r = runtime(&mut m, "r", ty);
    let r_cell = m.b.cell(0);
    let pointee = m.b.val_place(r_cell);
    let made = lend(&mut m, LendKind::Mut, pointee, 30);
    let body = m.b.lam(&[c, r], made);
    assert_eq!(found(&errors(m, body)), vec![(4010, 30)]);
}

#[test]
fn an_applied_lambda_that_writes_its_own_parameter_passes() {
    let mut m = fixture();
    // b = x; r = ref b; z = (function (y: u64) { write y = 5; y })(b); r.deref
    let back = deref(&mut m, 1, 60);
    let u64_ty = m.u64_ty;
    let y = var(&mut m, 1);
    let five = m.b.u64_lit(5);
    let y_cell = m.b.cell(0);
    let inner = write_then(&mut m, y_cell, five, 40, y);
    let y = m.b.binder(lus_core::ids::Mark::Many, "y", u64_ty);
    let lam = m.b.lam(&[y], inner);
    let b = var(&mut m, 1);
    let applied = m.b.app(lam, &[b]);
    let rest = let_in(&mut m, "z", u64_ty, applied, back);
    let body = lent_local(&mut m, LendKind::Ref, rest);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- the fields of a type --------------------------------------------------------------

/// `View(c: 0 Place)` of class `1` whose one field is `w: Mut(u64, c)`, and
/// `view: (c: 0 Place, w: Mut(u64, c)) -> View(c)`.
fn view(m: &mut Memory) -> (lus_core::ids::TypeConId, GlobalId) {
    let place_ty = m.place_ty;
    let c = m.b.erased("c", place_ty);
    let viewt = m.b.declare_type_of("View", &[c], &[], Some(Class::One));
    let place = m.b.abstract_place(0);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let _ = m.b.declare_ctor(viewt, "View", &[w], &[]);
    let c = m.b.erased("c", place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let head = m.b.type_con(viewt);
    let c_now = m.b.var(1);
    let result = m.b.app(head, &[c_now]);
    let make_ty = m.b.pi(&[c, w], result);
    (viewt, m.b.declare("view", make_ty))
}

/// `function (x: u64) { b = x; v = view(b, mut b); y = b; z = v; 0 }`, or
/// the same with `y` in place of `z = v; 0` when `used` does not hold.
fn view_of_local(m: &mut Memory, used: bool) -> TermId {
    let (viewt, make) = view(m);
    let u64_ty = m.u64_ty;
    // Under x, b, v, y.
    let tail = if used {
        let zero = m.b.u64_lit(0);
        let v = var(m, 1);
        let viewh = m.b.type_con(viewt);
        let b_cell = m.b.cell(2);
        let place = m.b.place_term(b_cell);
        let v_ty = m.b.app(viewh, &[place]);
        let_in(m, "z", v_ty, v, zero)
    } else {
        var(m, 0)
    };
    let read = at(m, Term::Var(Ix(1)), 40);
    let rest = let_in(m, "y", u64_ty, read, tail);
    let head = m.b.global(make);
    let b_cell = m.b.cell(0);
    let place = m.b.place_term(b_cell);
    let b_cell = m.b.cell(0);
    let lent = lend(m, LendKind::Mut, b_cell, 30);
    let call = at_app(m, head, &[place, lent], 30);
    let viewh = m.b.type_con(viewt);
    let b_cell = m.b.cell(0);
    let place = m.b.place_term(b_cell);
    let v_ty = m.b.app(viewh, &[place]);
    let rest = let_in(m, "v", v_ty, call, rest);
    let x = var(m, 0);
    let body = let_in(m, "b", u64_ty, x, rest);
    over_x(m, body)
}

#[test]
fn a_read_of_a_cell_a_live_record_lends_by_its_field_is_refused() {
    let mut m = fixture();
    let body = view_of_local(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 40)]);
}

#[test]
fn a_read_of_a_cell_a_dead_record_lends_by_its_field_passes() {
    let mut m = fixture();
    let body = view_of_local(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `function (a: 0 Place, q: Ptr(u64, heap, whole, a)) { s = (f, r); 0 }`
/// where `r` lends the cell of `f`: `f: u64` and `r: Ref(u64, f)` when
/// `inline` holds, else `f: Ptr(u64, heap, whole, a)` and `r: Ref(u64,
/// f.deref)`.
fn lend_into_itself(m: &mut Memory, inline: bool) -> TermId {
    let u64_ty = m.u64_ty;
    let a = m.b.erased("a", m.place_ty);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(u64_ty, m.heap, alloc);
    let q = runtime(m, "q", ptr);
    // The fields stand under `a, q`, the second under the first too.
    let first_ty = if inline {
        u64_ty
    } else {
        let alloc = m.b.var(1);
        m.ptr_of(u64_ty, m.heap, alloc)
    };
    let first = m.b.written(Written::None, "f", first_ty);
    let f_cell = m.b.cell(0);
    let lent_place = if inline {
        f_cell
    } else {
        m.b.val_place(f_cell)
    };
    let rty = reader(m, lent_place);
    let second = m.b.written(Written::None, "r", rty);
    let s_ty = m.b.tuple_ty(&[first, second]);
    let first = if inline { m.b.u64_lit(0) } else { var(m, 0) };
    let q_cell = m.b.cell(0);
    let pointee = m.b.val_place(q_cell);
    let second = lend(m, LendKind::Ref, pointee, 21);
    let value = m.b.tuple(s_ty, &[first, second]);
    let tail = m.b.u64_lit(0);
    let body = let_of(m, Written::None, "s", s_ty, value, tail);
    m.b.lam(&[a, q], body)
}

#[test]
fn a_field_that_lends_an_earlier_field_held_inline_is_refused() {
    let mut m = fixture();
    let body = lend_into_itself(&mut m, true);
    let errors = errors(m, body);
    assert_eq!(
        errors.iter().map(|e| e.code.number()).collect::<Vec<_>>(),
        vec![4013]
    );
}

#[test]
fn a_field_that_lends_what_an_earlier_field_points_to_passes() {
    let mut m = fixture();
    let body = lend_into_itself(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- erased arguments ----------------------------------------------------------------

/// `function (x: u64) { b = x; r = ref b; write b = 5; y = see(r); 0 }`
/// where `see` takes the reader erased or at runtime.
fn reader_passed_after_a_write(m: &mut Memory, erased: bool) -> TermId {
    let unit_ty = unit(m);
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = reader(m, place);
    let r = if erased {
        m.b.erased("r", ty)
    } else {
        runtime(m, "r", ty)
    };
    let see_ty = m.b.pi(&[c, r], unit_ty);
    let see = m.b.declare("see", see_ty);
    // Under x, b, r, _.
    let head = m.b.global(see);
    let b_cell = m.b.cell(2);
    let place = m.b.place_term(b_cell);
    let r_now = var(m, 1);
    let call = at_app(m, head, &[place, r_now], 40);
    let tail = m.b.u64_lit(0);
    let unit_ty = unit(m);
    let rest = let_in(m, "y", unit_ty, call, tail);
    let five = m.b.u64_lit(5);
    let b_cell = m.b.cell(1);
    let rest = write_then(m, b_cell, five, 30, rest);
    lent_local(m, LendKind::Ref, rest)
}

#[test]
fn a_reader_in_an_erased_argument_is_no_runtime_mention() {
    let mut m = fixture();
    let body = reader_passed_after_a_write(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_reader_in_a_runtime_argument_keeps_its_cell_lent() {
    let mut m = fixture();
    let body = reader_passed_after_a_write(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

// ---- the cell of a writer parameter ----------------------------------------------------

/// `function (c: 0 Place, a: 0 Place, w: Mut(u64, c), q: Ptr(u64, heap,
/// whole, c or a)) { tail }`, `tail` under `c, a, w, q`.
fn writer_and_pointer(m: &mut Memory, same: bool, tail: TermId) -> TermId {
    let c = m.b.erased("c", m.place_ty);
    let a = m.b.erased("a", m.place_ty);
    let place = m.b.abstract_place(1);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let alloc = m.b.var(if same { 2 } else { 1 });
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let q = runtime(m, "q", ptr);
    m.b.lam(&[c, a, w, q], tail)
}

/// `_ = drop(c or a, q); 0` under `c, a, w, q`.
fn drop_q(m: &mut Memory, same: bool) -> TermId {
    let drop = drop_fn(m);
    let head = m.b.global(drop);
    let alloc = var(m, if same { 3 } else { 2 });
    let q = var(m, 0);
    let call = at_app(m, head, &[alloc, q], 30);
    let zero = m.b.u64_lit(0);
    let unit_ty = unit(m);
    let_in(m, "_", unit_ty, call, zero)
}

#[test]
fn freeing_the_cell_of_a_writer_parameter_is_refused() {
    let mut m = fixture();
    let tail = drop_q(&mut m, true);
    let body = writer_and_pointer(&mut m, true, tail);
    assert_eq!(found(&errors(m, body)), vec![(4010, 30)]);
}

#[test]
fn freeing_another_cell_beside_a_writer_parameter_passes() {
    let mut m = fixture();
    let tail = drop_q(&mut m, false);
    let body = writer_and_pointer(&mut m, false, tail);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn storing_the_cell_of_a_writer_parameter_is_refused() {
    let mut m = fixture();
    let tail = at(&mut m, Term::Var(Ix(0)), 30);
    let body = writer_and_pointer(&mut m, true, tail);
    assert_eq!(found(&errors(m, body)), vec![(4010, 30)]);
}

// ---- what the errors say --------------------------------------------------------------

fn text_of(error: &CheckError, key: &str) -> Option<&'static str> {
    error.data.iter().find_map(|(at, datum)| match datum {
        lus_core::check::Datum::Text(text) if *at == key => Some(*text),
        _ => None,
    })
}

#[test]
fn a_cell_used_while_lent_says_what_was_done_to_it() {
    let mut m = fixture();
    let body = scrutinee_writes(&mut m, true);
    let errors = errors(m, body);
    let said: Vec<_> = errors.iter().map(|e| text_of(e, "done")).collect();
    assert_eq!(said, vec![Some("written")]);
}

#[test]
fn a_lend_that_leaves_says_where_it_goes() {
    let mut m = fixture();
    // function (x: u64) { b = x; ref b }
    let b = m.b.cell(0);
    let made = lend(&mut m, LendKind::Ref, b, 20);
    let x = var(&mut m, 0);
    let u64_ty = m.u64_ty;
    let body = let_in(&mut m, "b", u64_ty, x, made);
    let body = over_x(&mut m, body);
    let errors = errors(m, body);
    let said: Vec<_> = errors.iter().map(|e| text_of(e, "lent into")).collect();
    assert_eq!(said, vec![Some("a result")]);
}

// ---- a place given by a `match` ------------------------------------------------------

/// `function (x: u64, flag: Flag, other: Flag) { b1 = x; b2 = x; r: Ref(u64,
/// match flag { .Yes => b1 .No => match other { .Yes => b2 .No => b1 } }) =
/// ref b1; write b2 = 5; r.deref }`, the inner `match` giving `b1` in both
/// branches unless `nested` holds.
fn nested_place(m: &mut Memory, nested: bool) -> TermId {
    let flag = m.b.declare_type_of("Flag", &[], &[], Some(Class::Many));
    let yes = m.b.declare_ctor(flag, "Yes", &[], &[]);
    let no = m.b.declare_ctor(flag, "No", &[], &[]);
    let u64_ty = m.u64_ty;
    let place_ty = m.place_ty;
    // The type of `r`, under x, flag, other, b1, b2.
    let b1 = m.b.cell(1);
    let b1 = m.b.place_term(b1);
    let b2 = m.b.cell(if nested { 0 } else { 1 });
    let b2 = m.b.place_term(b2);
    let b1_again = m.b.cell(1);
    let b1_again = m.b.place_term(b1_again);
    let other = var(m, 2);
    let inner =
        m.b.match_on(other, flag, place_ty, &[(yes, b2), (no, b1_again)]);
    let outer_flag = var(m, 3);
    let chosen =
        m.b.match_on(outer_flag, flag, place_ty, &[(yes, b1), (no, inner)]);
    let chosen = m.b.place(lus_core::term::Place::Term(chosen));
    let r_ty = reader(m, chosen);
    // Under x, flag, other, b1, b2, r.
    let back = deref(m, 1, 50);
    let five = m.b.u64_lit(5);
    let b2_cell = m.b.cell(1);
    let rest = write_then(m, b2_cell, five, 30, back);
    let b1_cell = m.b.cell(1);
    let made = lend(m, LendKind::Ref, b1_cell, 20);
    let rest = let_in(m, "r", r_ty, made, rest);
    let x = var(m, 3);
    let rest = let_in(m, "b2", u64_ty, x, rest);
    let x = var(m, 2);
    let rest = let_in(m, "b1", u64_ty, x, rest);
    let x = runtime(m, "x", u64_ty);
    let flag_ty = m.b.type_con(flag);
    let flag_b = runtime(m, "flag", flag_ty);
    let flag_ty = m.b.type_con(flag);
    let other_b = runtime(m, "other", flag_ty);
    m.b.lam(&[x, flag_b, other_b], rest)
}

#[test]
fn a_nested_match_of_places_cites_every_place_it_names() {
    let mut m = fixture();
    let body = nested_place(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_nested_match_of_places_cites_no_place_it_does_not_name() {
    let mut m = fixture();
    let body = nested_place(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- one call -----------------------------------------------------------------------

/// `f: (c: 0 Place, w: Mut(u64, c), n: u64) -> Unit`, and `function (a: 0
/// Place, p: Ptr(u64, heap, whole, a)) { f(p.deref, mut p.deref, second) }`
/// where `second` reads `p.deref` or is `0`.
fn mut_beside_read(m: &mut Memory, reads: bool) -> TermId {
    let unit_ty = unit(m);
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let n = runtime(m, "n", m.u64_ty);
    let f_ty = m.b.pi(&[c, w, n], unit_ty);
    let f = m.b.declare("f", f_ty);
    let a = m.b.erased("a", m.place_ty);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = runtime(m, "p", ptr);
    let head = m.b.global(f);
    let p_cell = m.b.cell(0);
    let pointee = m.b.val_place(p_cell);
    let place = m.b.place_term(pointee);
    let p_cell = m.b.cell(0);
    let pointee = m.b.val_place(p_cell);
    let lent = lend(m, LendKind::Mut, pointee, 31);
    let second = if reads {
        let p_cell = m.b.cell(0);
        let pointee = m.b.val_place(p_cell);
        at(m, Term::Read(pointee), 32)
    } else {
        m.b.u64_lit(0)
    };
    let call = at_app(m, head, &[place, lent, second], 30);
    m.b.lam(&[a, p], call)
}

#[test]
fn a_read_beside_a_mut_of_one_cell_in_one_call_is_refused() {
    let mut m = fixture();
    let body = mut_beside_read(&mut m, true);
    let found = found(&errors(m, body));
    assert!(found.contains(&(4009, 32)), "{found:?}");
}

#[test]
fn a_mut_alone_in_one_call_passes() {
    let mut m = fixture();
    let body = mut_beside_read(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_lend_in_an_argument_of_a_type_former_locks_nothing() {
    let mut m = fixture();
    // Ends(R: Type) with one field `n: u64`; function (x: u64) { b = x;
    // t: Ends(Ref(u64, b)) = make(b); write b = 5; t }
    let u64_ty = m.u64_ty;
    let sort = m.b.sort();
    let param = m.b.erased("R", sort);
    let ends =
        m.b.declare_type_of("Ends", &[param], &[], Some(Class::Many));
    let n = runtime(&mut m, "n", u64_ty);
    let _ = m.b.declare_ctor(ends, "Ends", &[n], &[]);
    // make: (c: 0 Place) -> Ends(Ref(u64, c))
    let c = m.b.erased("c", m.place_ty);
    let head = m.b.type_con(ends);
    let place = m.b.abstract_place(0);
    let lent = reader(&mut m, place);
    let result = m.b.app(head, &[lent]);
    let make_ty = m.b.pi(&[c], result);
    let make = m.b.declare("make", make_ty);
    // Under x, b, t.
    let back = var(&mut m, 1);
    let five = m.b.u64_lit(5);
    let b_cell = m.b.cell(1);
    let rest = write_then(&mut m, b_cell, five, 30, back);
    let head = m.b.global(make);
    let b_cell = m.b.cell(0);
    let place = m.b.place_term(b_cell);
    let call = at_app(&mut m, head, &[place], 20);
    let head = m.b.type_con(ends);
    let b_cell = m.b.cell(0);
    let lent = reader(&mut m, b_cell);
    let t_ty = m.b.app(head, &[lent]);
    let rest = let_in(&mut m, "t", t_ty, call, rest);
    let x = var(&mut m, 0);
    let body = let_in(&mut m, "b", u64_ty, x, rest);
    let body = over_x(&mut m, body);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a type stuck on a variable ---------------------------------------------------------

/// `function (x: u64, flag: Flag) { b1 = x; b2 = x; r: T = ref b1; write
/// b2 = 5; z: T = r; 0 }`, where `T` is ten `match flag` one inside the
/// other, the innermost `.Yes` giving `Ref(u64, b2)`, or `Ref(u64, b1)`
/// when `deep` does not hold, and every other branch `Unit`.
fn deep_stuck(m: &mut Memory, deep: bool) -> TermId {
    let flag = m.b.declare_type_of("Flag", &[], &[], Some(Class::Many));
    let yes = m.b.declare_ctor(flag, "Yes", &[], &[]);
    let no = m.b.declare_ctor(flag, "No", &[], &[]);
    let u64_ty = m.u64_ty;
    // The type, under x, flag, b1, b2, and `shift` binders more.
    let stuck = |m: &mut Memory, shift: u32| -> TermId {
        let named = m.b.cell(shift + if deep { 0 } else { 1 });
        let mut ty = reader(m, named);
        for _ in 0..10 {
            let sort = m.b.sort();
            let scrutinee = var(m, shift + 2);
            let other = unit(m);
            ty =
                m.b.match_on(scrutinee, flag, sort, &[(yes, ty), (no, other)]);
        }
        ty
    };
    // Under x, flag, b1, b2, r, _; the write under r.
    let zero = m.b.u64_lit(0);
    let r = var(m, 1);
    let z_ty = stuck(m, 2);
    let tail = let_in(m, "z", z_ty, r, zero);
    let five = m.b.u64_lit(5);
    let b2_cell = m.b.cell(1);
    let rest = write_then(m, b2_cell, five, 30, tail);
    // Under x, flag, b1, b2.
    let b1_cell = m.b.cell(1);
    let made = lend(m, LendKind::Ref, b1_cell, 20);
    let r_ty = stuck(m, 0);
    let rest = let_in(m, "r", r_ty, made, rest);
    let x = var(m, 2);
    let rest = let_in(m, "b2", u64_ty, x, rest);
    let x = var(m, 1);
    let rest = let_in(m, "b1", u64_ty, x, rest);
    let x = runtime(m, "x", u64_ty);
    let flag_ty = m.b.type_con(flag);
    let flag_b = runtime(m, "flag", flag_ty);
    m.b.lam(&[x, flag_b], rest)
}

#[test]
fn a_place_named_deep_in_a_stuck_type_is_cited() {
    let mut m = fixture();
    let body = deep_stuck(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_stuck_type_cites_no_place_it_does_not_name() {
    let mut m = fixture();
    let body = deep_stuck(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `Deep: (n: Nat, c: 0 Place) -> Type`, `match n { .Zero => Mut(u64, c)
/// .Succ(k) => Deep(k, c) }`, which recurses on its variable.
fn deep_fn(m: &mut Memory) -> GlobalId {
    let builtins = *m.b.signature.builtins();
    let (Some(nat), Some(zero), Some(succ)) = (builtins.nat, builtins.zero, builtins.succ) else {
        panic!("the fixture declares `Nat`");
    };
    let nat_ty = m.b.type_con(nat);
    let n = runtime(m, "n", nat_ty);
    let c = m.b.erased("c", m.place_ty);
    let sort = m.b.sort();
    let fn_ty = m.b.pi(&[n, c], sort);
    let id = m.b.declare_global(
        "Deep",
        fn_ty,
        None,
        Unfold::Transparent,
        lus_core::signature::GlobalKind::Def,
    );
    // Under n, c; the `.Succ` branch under k too.
    let place = m.b.abstract_place(0);
    let zero_branch = writer(m, place);
    let head = m.b.global(id);
    let k = var(m, 0);
    let c_now = var(m, 1);
    let succ_branch = m.b.app(head, &[k, c_now]);
    let scrutinee = var(m, 1);
    let sort = m.b.sort();
    let body = m.b.match_on(
        scrutinee,
        nat,
        sort,
        &[(zero, zero_branch), (succ, succ_branch)],
    );
    let n = runtime(m, "n", nat_ty);
    let c = m.b.erased("c", m.place_ty);
    let body = m.b.lam(&[n, c], body);
    if let Err(error) = m.b.signature.set_global_body(id, body) {
        panic!("the core said: {error}");
    }
    id
}

/// `function (x: u64, n: Nat) { b1 = x; b2 = x; r: Deep(n, b1) = x; write
/// b = 5; z: Deep(n, b1) = r; 0 }`, where `b` is `b1` when `named` holds
/// and `b2` when it does not.
fn recursive_stuck(m: &mut Memory, named: bool) -> TermId {
    let deep = deep_fn(m);
    let u64_ty = m.u64_ty;
    let deep_of = |m: &mut Memory, n: u32, b1: u32| -> TermId {
        let head = m.b.global(deep);
        let n = var(m, n);
        let cell = m.b.cell(b1);
        let place = m.b.place_term(cell);
        m.b.app(head, &[n, place])
    };
    // Under x, n, b1, b2, r, _; the write under r.
    let zero = m.b.u64_lit(0);
    let r = var(m, 1);
    let z_ty = deep_of(m, 4, 3);
    let tail = let_in(m, "z", z_ty, r, zero);
    let five = m.b.u64_lit(5);
    let cell = m.b.cell(if named { 2 } else { 1 });
    let rest = write_then(m, cell, five, 30, tail);
    // Under x, n, b1, b2.
    let x = var(m, 3);
    let r_ty = deep_of(m, 2, 1);
    let rest = let_in(m, "r", r_ty, x, rest);
    let x = var(m, 2);
    let rest = let_in(m, "b2", u64_ty, x, rest);
    let x = var(m, 1);
    let rest = let_in(m, "b1", u64_ty, x, rest);
    let x = runtime(m, "x", u64_ty);
    let nat_ty = match m.b.signature.builtins().nat {
        Some(nat) => m.b.type_con(nat),
        None => panic!("the fixture declares `Nat`"),
    };
    let n = runtime(m, "n", nat_ty);
    m.b.lam(&[x, n], rest)
}

#[test]
fn a_type_that_recurses_on_a_variable_cites_the_place_it_is_given() {
    let mut m = fixture();
    let body = recursive_stuck(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_type_that_recurses_on_a_variable_cites_no_other_place() {
    let mut m = fixture();
    let body = recursive_stuck(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a parameter lent on from another ------------------------------------------------

/// `function (c: 0 Place, w: Mut(u64, c), s: Mut(u64, w.deref)) { body }`,
/// `body` under `c, w, s`.
fn over_lent_on(m: &mut Memory, body: TermId) -> TermId {
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let w_cell = m.b.cell(0);
    let pointee = m.b.val_place(w_cell);
    let ty = writer(m, pointee);
    let s = runtime(m, "s", ty);
    m.b.lam(&[c, w, s], body)
}

#[test]
fn a_write_through_a_parameter_lent_on_while_the_other_lives_passes() {
    let mut m = fixture();
    // write s.deref = 5; w
    let back = var(&mut m, 1);
    let s_cell = m.b.cell(0);
    let pointee = m.b.val_place(s_cell);
    let five = m.b.u64_lit(5);
    let body = write_then(&mut m, pointee, five, 30, back);
    let body = over_lent_on(&mut m, body);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_write_through_a_parameter_while_one_lent_on_from_it_lives_is_refused() {
    let mut m = fixture();
    // write w.deref = 5; y = s.deref; y
    let back = var(&mut m, 0);
    let read = deref(&mut m, 1, 40);
    let u64_ty = m.u64_ty;
    let rest = let_in(&mut m, "y", u64_ty, read, back);
    let w_cell = m.b.cell(1);
    let pointee = m.b.val_place(w_cell);
    let five = m.b.u64_lit(5);
    let body = write_then(&mut m, pointee, five, 30, rest);
    let body = over_lent_on(&mut m, body);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

// ---- a type former nested in itself --------------------------------------------------

/// `Wrap(T: Type) { Wrap(v: T) }`.
fn wrap_type(m: &mut Memory) -> lus_core::ids::TypeConId {
    let sort = m.b.sort();
    let t = m.b.erased("T", sort);
    let wrap = m.b.declare_type_of("Wrap", &[t], &[], Some(Class::Many));
    let t = m.b.var(0);
    let v = runtime(m, "v", t);
    let _ = m.b.declare_ctor(wrap, "Wrap", &[v], &[]);
    wrap
}

/// `function (c: 0 Place, d: 0 Place, w: Mut(u64, c), s: Wrap(Wrap(Ref(u64,
/// e)))) { write w.deref = 5; s }`, where `e` is `c` when `same` holds and
/// `d` when it does not.
fn wrapped_twice(m: &mut Memory, same: bool) -> TermId {
    let wrap = wrap_type(m);
    let c = m.b.erased("c", m.place_ty);
    let d = m.b.erased("d", m.place_ty);
    let place = m.b.abstract_place(1);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let place = m.b.abstract_place(if same { 2 } else { 1 });
    let mut ty = reader(m, place);
    for _ in 0..2 {
        let head = m.b.type_con(wrap);
        ty = m.b.app(head, &[ty]);
    }
    let s = runtime(m, "s", ty);
    let back = var(m, 1);
    let w_cell = m.b.cell(1);
    let pointee = m.b.val_place(w_cell);
    let five = m.b.u64_lit(5);
    let body = write_then(m, pointee, five, 30, back);
    m.b.lam(&[c, d, w, s], body)
}

#[test]
fn a_lend_in_a_type_former_nested_in_itself_is_cited() {
    let mut m = fixture();
    let body = wrapped_twice(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_type_former_nested_in_itself_cites_no_other_cell() {
    let mut m = fixture();
    let body = wrapped_twice(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `function (c: 0 Place, w: Mut(u64, c), s: Nest(Ref(u64, c))) { write
/// w.deref = 5; s }`, where `Nest(T) { Nest(v: T, next: Nest(Wrap(T))) }`
/// holds itself at a new argument each time.
#[test]
fn a_type_that_holds_itself_at_new_arguments_is_read_to_an_end() {
    let mut m = fixture();
    let wrap = wrap_type(&mut m);
    let sort = m.b.sort();
    let t = m.b.erased("T", sort);
    let nest = m.b.declare_type_of("Nest", &[t], &[], Some(Class::Many));
    let t = m.b.var(0);
    let v = runtime(&mut m, "v", t);
    let head = m.b.type_con(wrap);
    let t = m.b.var(1);
    let wrapped = m.b.app(head, &[t]);
    let head = m.b.type_con(nest);
    let next_ty = m.b.app(head, &[wrapped]);
    let next = runtime(&mut m, "next", next_ty);
    let _ = m.b.declare_ctor(nest, "Nest", &[v, next], &[]);
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(&mut m, place);
    let w = runtime(&mut m, "w", ty);
    let place = m.b.abstract_place(1);
    let ty = reader(&mut m, place);
    let head = m.b.type_con(nest);
    let ty = m.b.app(head, &[ty]);
    let s = runtime(&mut m, "s", ty);
    let back = var(&mut m, 1);
    let w_cell = m.b.cell(1);
    let pointee = m.b.val_place(w_cell);
    let five = m.b.u64_lit(5);
    let body = write_then(&mut m, pointee, five, 30, back);
    let body = m.b.lam(&[c, w, s], body);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

// ---- an argument or a field already evaluated ----------------------------------------

/// `g: (c: 0 Place, w: Mut(u64, c), q: Ptr(u64, heap, c)) -> Unit`, and
/// `function (a: 0 Place, b: 0 Place, p: Ptr(u64, heap, a), q: Ptr(u64, heap,
/// b)) { _ = g(a, mut p.deref, r); 0 }`, where `r` is `p` when `same` holds
/// and `q` when it does not.
fn lend_then_move(m: &mut Memory, same: bool) -> TermId {
    let unit_ty = unit(m);
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let alloc = m.b.var(1);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let q = runtime(m, "q", ptr);
    let g_ty = m.b.pi(&[c, w, q], unit_ty);
    let g = m.b.declare("g", g_ty);
    let a = m.b.erased("a", m.place_ty);
    let b = m.b.erased("b", m.place_ty);
    let alloc = m.b.var(1);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = runtime(m, "p", ptr);
    let alloc = m.b.var(1);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let q = runtime(m, "q", ptr);
    // Under a, b, p, q.
    let head = m.b.global(g);
    let a_now = var(m, 3);
    let p_cell = m.b.cell(1);
    let pointee = m.b.val_place(p_cell);
    let lent = lend(m, LendKind::Mut, pointee, 31);
    let moved = at(m, Term::Var(Ix(if same { 1 } else { 0 })), 32);
    let call = at_app(m, head, &[a_now, lent, moved], 30);
    let zero = m.b.u64_lit(0);
    let unit_ty = unit(m);
    let body = let_in(m, "_", unit_ty, call, zero);
    m.b.lam(&[a, b, p, q], body)
}

#[test]
fn a_pointer_moved_after_a_lend_of_its_cell_in_one_call_is_refused() {
    let mut m = fixture();
    let body = lend_then_move(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4009, 32)]);
}

#[test]
fn another_pointer_moved_after_a_lend_in_one_call_passes() {
    let mut m = fixture();
    let body = lend_then_move(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `h: (c: 0 Place, w: Mut(u64, c), n: u64) -> Unit`, and `function (x: u64)
/// { b = x; o = x; _ = h(b, mut b, { write e = 5; 0 }); 0 }`, where `e` is
/// `b` when `same` holds and `o` when it does not.
fn write_in_a_later_argument(m: &mut Memory, same: bool) -> TermId {
    let unit_ty = unit(m);
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = writer(m, place);
    let w = runtime(m, "w", ty);
    let n = runtime(m, "n", m.u64_ty);
    let h_ty = m.b.pi(&[c, w, n], unit_ty);
    let h = m.b.declare("h", h_ty);
    // Under x, b, o.
    let head = m.b.global(h);
    let b_cell = m.b.cell(1);
    let place = m.b.place_term(b_cell);
    let b_cell = m.b.cell(1);
    let lent = lend(m, LendKind::Mut, b_cell, 31);
    let zero = m.b.u64_lit(0);
    // The write runs under x, b, o.
    let target = m.b.cell(if same { 1 } else { 0 });
    let five = m.b.u64_lit(5);
    let later = write_then(m, target, five, 32, zero);
    let call = at_app(m, head, &[place, lent, later], 30);
    let zero = m.b.u64_lit(0);
    let unit_ty = unit(m);
    let rest = let_in(m, "_", unit_ty, call, zero);
    let x = var(m, 1);
    let u64_ty = m.u64_ty;
    let rest = let_in(m, "o", u64_ty, x, rest);
    let x = var(m, 0);
    let rest = let_in(m, "b", u64_ty, x, rest);
    over_x(m, rest)
}

#[test]
fn a_write_in_a_later_argument_of_a_cell_an_earlier_one_lends_is_refused() {
    let mut m = fixture();
    let body = write_in_a_later_argument(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4009, 32)]);
}

#[test]
fn a_write_in_a_later_argument_of_another_cell_passes() {
    let mut m = fixture();
    let body = write_in_a_later_argument(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `function (x: u64) { b = x; o = x; t = (mut b, { write e = 5; 0 }); 0 }`,
/// where `e` is `b` when `same` holds and `o` when it does not.
fn write_in_a_later_field(m: &mut Memory, same: bool) -> TermId {
    // The type of the tuple, under x, b, o.
    let b_cell = m.b.cell(1);
    let first_ty = writer(m, b_cell);
    let first = runtime(m, "first", first_ty);
    let second = runtime(m, "second", m.u64_ty);
    let ty = m.b.tuple_ty(&[first, second]);
    let b_cell = m.b.cell(1);
    let lent = lend(m, LendKind::Mut, b_cell, 31);
    let zero = m.b.u64_lit(0);
    let target = m.b.cell(if same { 1 } else { 0 });
    let five = m.b.u64_lit(5);
    let later = write_then(m, target, five, 32, zero);
    let pair = m.b.tuple(ty, &[lent, later]);
    let zero = m.b.u64_lit(0);
    let rest = let_in(m, "t", ty, pair, zero);
    let x = var(m, 1);
    let u64_ty = m.u64_ty;
    let rest = let_in(m, "o", u64_ty, x, rest);
    let x = var(m, 0);
    let rest = let_in(m, "b", u64_ty, x, rest);
    over_x(m, rest)
}

#[test]
fn a_write_in_a_later_field_of_a_cell_an_earlier_one_lends_is_refused() {
    let mut m = fixture();
    let body = write_in_a_later_field(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 32)]);
}

#[test]
fn a_write_in_a_later_field_of_another_cell_passes() {
    let mut m = fixture();
    let body = write_in_a_later_field(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a chain of lends lent on ----------------------------------------------------------

/// `function (c: 0 Place, w: Mut(u64, c)) { s = mut w.deref; t = mut
/// s.deref; write t.deref = 3; u = s.deref; v = w.deref; v }`, or with the
/// read through `s` before the write through `t` when `broken` holds: a
/// chain of lends lent on, each one used again once the next is dead.
fn writer_lent_on_twice(m: &mut Memory, broken: bool) -> TermId {
    let u64_ty = m.u64_ty;
    // Under c, w, s, t, then `u` and `_` in the order they run, then `v`.
    let back = var(m, 0);
    let read_w = deref(m, 4, 50);
    let tail = let_in(m, "v", u64_ty, read_w, back);
    let three = m.b.u64_lit(3);
    let rest = if broken {
        let t_cell = m.b.cell(1);
        let pointee = m.b.val_place(t_cell);
        let rest = write_then(m, pointee, three, 40, tail);
        let read = deref(m, 1, 30);
        let_in(m, "u", u64_ty, read, rest)
    } else {
        let read = deref(m, 2, 40);
        let rest = let_in(m, "u", u64_ty, read, tail);
        let t_cell = m.b.cell(0);
        let pointee = m.b.val_place(t_cell);
        write_then(m, pointee, three, 30, rest)
    };
    // Under c, w, s.
    let s_cell = m.b.cell(0);
    let pointee = m.b.val_place(s_cell);
    let t_ty = writer(m, pointee);
    let s_cell = m.b.cell(0);
    let pointee = m.b.val_place(s_cell);
    let made = lend(m, LendKind::Mut, pointee, 20);
    let rest = let_in(m, "t", t_ty, made, rest);
    // Under c, w.
    let w_cell = m.b.cell(0);
    let pointee = m.b.val_place(w_cell);
    let s_ty = writer(m, pointee);
    let w_cell = m.b.cell(0);
    let pointee = m.b.val_place(w_cell);
    let made = lend(m, LendKind::Mut, pointee, 10);
    let rest = let_in(m, "s", s_ty, made, rest);
    over_writer(m, rest)
}

#[test]
fn a_chain_of_writers_lent_on_used_in_turn_passes() {
    let mut m = fixture();
    let body = writer_lent_on_twice(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_read_through_a_writer_while_a_writer_lent_on_from_it_lives_is_refused() {
    let mut m = fixture();
    let body = writer_lent_on_twice(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

// ---- a whole read of a record that lends into itself ----------------------------------

/// `(f: u64, r: Ref(u64, e))`, standing under a place `a`: `e` is the field
/// `f` when `inline` holds, and `a` when it does not.
fn lending_record(m: &mut Memory, inline: bool) -> TermId {
    let first = runtime(m, "f", m.u64_ty);
    let place = if inline {
        m.b.cell(0)
    } else {
        m.b.abstract_place(1)
    };
    let r_ty = reader(m, place);
    let second = runtime(m, "r", r_ty);
    m.b.tuple_ty(&[first, second])
}

/// `function (a: 0 Place, q: Ptr(record, heap, a)) { match q.deref { _ => 0
/// } }`, the record lending into itself when `inline` holds.
fn record_read_as_scrutinee(m: &mut Memory, inline: bool) -> TermId {
    let a = m.b.erased("a", m.place_ty);
    let record = lending_record(m, inline);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(record, m.heap, alloc);
    let q = runtime(m, "q", ptr);
    let read = deref(m, 0, 30);
    let zero = m.b.u64_lit(0);
    let u64_ty = m.u64_ty;
    let body = m.b.match_full(read, None, "s", u64_ty, &[], Some(zero));
    m.b.lam(&[a, q], body)
}

#[test]
fn a_record_that_lends_into_itself_read_whole_as_a_scrutinee_is_refused() {
    let mut m = fixture();
    let body = record_read_as_scrutinee(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4013, 30)]);
}

#[test]
fn a_record_that_lends_a_cell_around_it_read_whole_as_a_scrutinee_passes() {
    let mut m = fixture();
    let body = record_read_as_scrutinee(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

#[test]
fn a_record_that_lends_into_itself_read_whole_as_an_argument_is_refused() {
    let mut m = fixture();
    // keep: (t: (f: u64, r: Ref(u64, f))) -> Unit
    let unit_ty = unit(&mut m);
    let record = lending_record(&mut m, true);
    let t = runtime(&mut m, "t", record);
    let keep_ty = m.b.pi(&[t], unit_ty);
    let keep = m.b.declare("keep", keep_ty);
    // function (a: 0 Place, q: Ptr(record, heap, a)) { keep(q.deref) }
    let a = m.b.erased("a", m.place_ty);
    let record = lending_record(&mut m, true);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(record, m.heap, alloc);
    let q = runtime(&mut m, "q", ptr);
    let read = deref(&mut m, 0, 30);
    let head = m.b.global(keep);
    let call = at_app(&mut m, head, &[read], 30);
    let body = m.b.lam(&[a, q], call);
    assert_eq!(found(&errors(m, body)), vec![(4013, 30)]);
}

// ---- the name of a field a branch binds -------------------------------------------------

/// `Holder(c: 0 Place) { Holder(r: Ref(u64, c)) }`, and `function (c: 0
/// Place, s: Holder(c)) { match s { .Holder(names) => { write r.deref = 1;
/// 0 } } }`.
fn write_through_a_branch_field(m: &mut Memory, names: &[&str]) -> TermId {
    let c = m.b.erased("c", m.place_ty);
    let holder = m.b.declare_type_of("Holder", &[c], &[], Some(Class::Many));
    let place = m.b.abstract_place(0);
    let r_ty = reader(m, place);
    let r = runtime(m, "r", r_ty);
    let ctor = m.b.declare_ctor(holder, "Holder", &[r], &[]);
    let c = m.b.erased("c", m.place_ty);
    let head = m.b.type_con(holder);
    let c_now = m.b.var(0);
    let s_ty = m.b.app(head, &[c_now]);
    let s = runtime(m, "s", s_ty);
    let zero = m.b.u64_lit(0);
    let r_cell = m.b.cell(0);
    let pointee = m.b.val_place(r_cell);
    let one = m.b.u64_lit(1);
    let branch = write_then(m, pointee, one, 30, zero);
    let scrutinee = var(m, 0);
    let u64_ty = m.u64_ty;
    let arm = lus_core::testing::Arm {
        ctor: Some(ctor),
        names,
        body: branch,
    };
    let body =
        m.b.match_full(scrutinee, Some(holder), "s", u64_ty, &[arm], None);
    m.b.lam(&[c, s], body)
}

fn reader_named(errors: &[CheckError]) -> Vec<Option<lus_core::ids::Name>> {
    errors
        .iter()
        .map(|error| {
            error.data.iter().find_map(|(at, datum)| match datum {
                lus_core::check::Datum::Name(name) if *at == "reader" => Some(*name),
                _ => None,
            })
        })
        .collect()
}

#[test]
fn a_write_through_a_branch_field_names_the_field_it_declares() {
    let mut m = fixture();
    let body = write_through_a_branch_field(&mut m, &[]);
    let r = m.b.name("r");
    let errors = errors(m, body);
    assert_eq!(found(&errors), vec![(4010, 30)]);
    assert_eq!(reader_named(&errors), vec![Some(r)]);
}

#[test]
fn a_write_through_a_branch_field_names_the_field_as_the_pattern_does() {
    let mut m = fixture();
    let body = write_through_a_branch_field(&mut m, &["mine"]);
    let mine = m.b.name("mine");
    let errors = errors(m, body);
    assert_eq!(found(&errors), vec![(4010, 30)]);
    assert_eq!(reader_named(&errors), vec![Some(mine)]);
}

/// `Own(T: Type) { Own(v: T) }`, of class `1`.
fn own_type(m: &mut Memory) -> lus_core::ids::TypeConId {
    let sort = m.b.sort();
    let t = m.b.erased("T", sort);
    let own = m.b.declare_type_of("Own", &[t], &[], Some(Class::One));
    let t = m.b.var(0);
    let v = runtime(m, "v", t);
    let _ = m.b.declare_ctor(own, "Own", &[v], &[]);
    own
}

/// `function (a: 0 Place, b: 0 Place, s: Own(Own(Ptr(u64, heap, a))), r:
/// Ref(u64, e)) { z = s; r.deref }`, where `e` is `a`, the cell behind
/// `s.v.v`, when `same` holds and `b` when it does not.
fn moved_while_read(m: &mut Memory, same: bool) -> TermId {
    let own = own_type(m);
    let owned = |m: &mut Memory, alloc: u32| -> TermId {
        let alloc = m.b.var(alloc);
        let mut ty = m.ptr_of(m.u64_ty, m.heap, alloc);
        for _ in 0..2 {
            let head = m.b.type_con(own);
            ty = m.b.app(head, &[ty]);
        }
        ty
    };
    let a = m.b.erased("a", m.place_ty);
    let b = m.b.erased("b", m.place_ty);
    let s_ty = owned(m, 1);
    let s = runtime(m, "s", s_ty);
    let place = m.b.abstract_place(if same { 2 } else { 1 });
    let r_ty = reader(m, place);
    let r = runtime(m, "r", r_ty);
    // Under a, b, s, r, then z.
    let back = deref(m, 1, 40);
    let moved = at(m, Term::Var(Ix(1)), 30);
    let z_ty = owned(m, 3);
    let body = let_in(m, "z", z_ty, moved, back);
    m.b.lam(&[a, b, s, r], body)
}

#[test]
fn a_move_frees_a_pointer_in_a_type_former_nested_in_itself() {
    let mut m = fixture();
    let body = moved_while_read(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_move_of_a_pointer_nested_in_a_type_former_frees_no_other_cell() {
    let mut m = fixture();
    let body = moved_while_read(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a place or a type computed by recursion --------------------------------------------

fn nat_parts(
    m: &mut Memory,
) -> (
    lus_core::ids::TypeConId,
    lus_core::ids::CtorId,
    lus_core::ids::CtorId,
) {
    let builtins = *m.b.signature.builtins();
    let (Some(nat), Some(zero), Some(succ)) = (builtins.nat, builtins.zero, builtins.succ) else {
        panic!("the fixture declares `Nat`");
    };
    (nat, zero, succ)
}

/// `At: (n: Nat, c: 0 Place) -> Place`, `match n { .Zero => c .Succ(k) =>
/// At(k, c) }`, a place computed by recursion on a variable.
fn place_fn(m: &mut Memory) -> GlobalId {
    let (nat, zero, succ) = nat_parts(m);
    let nat_ty = m.b.type_con(nat);
    let n = runtime(m, "n", nat_ty);
    let c = m.b.erased("c", m.place_ty);
    let fn_ty = m.b.pi(&[n, c], m.place_ty);
    let id = m.b.declare_global(
        "At",
        fn_ty,
        None,
        Unfold::Transparent,
        lus_core::signature::GlobalKind::Def,
    );
    let zero_branch = var(m, 0);
    let head = m.b.global(id);
    let k = var(m, 0);
    let c_now = var(m, 1);
    let succ_branch = m.b.app(head, &[k, c_now]);
    let scrutinee = var(m, 1);
    let body = m.b.match_on(
        scrutinee,
        nat,
        m.place_ty,
        &[(zero, zero_branch), (succ, succ_branch)],
    );
    let n = runtime(m, "n", nat_ty);
    let c = m.b.erased("c", m.place_ty);
    let body = m.b.lam(&[n, c], body);
    if let Err(error) = m.b.signature.set_global_body(id, body) {
        panic!("the core said: {error}");
    }
    id
}

/// `function (x: u64, n: Nat) { b1 = x; b2 = x; r: Ref(u64, At(n, b1)) = ref
/// b1; write b = 5; r.deref }`, where `b` is `b1` when `named` holds and `b2`
/// when it does not.
fn place_by_recursion(m: &mut Memory, named: bool) -> TermId {
    let at_fn = place_fn(m);
    let u64_ty = m.u64_ty;
    // Under x, n, b1, b2, r, _.
    let back = deref(m, 1, 40);
    let five = m.b.u64_lit(5);
    let cell = m.b.cell(if named { 2 } else { 1 });
    let rest = write_then(m, cell, five, 30, back);
    // Under x, n, b1, b2.
    let head = m.b.global(at_fn);
    let n = var(m, 2);
    let b1 = m.b.cell(1);
    let b1 = m.b.place_term(b1);
    let computed = m.b.app(head, &[n, b1]);
    let place = m.b.place(lus_core::term::Place::Term(computed));
    let r_ty = reader(m, place);
    let b1 = m.b.cell(1);
    let made = lend(m, LendKind::Ref, b1, 20);
    let rest = let_in(m, "r", r_ty, made, rest);
    let x = var(m, 2);
    let rest = let_in(m, "b2", u64_ty, x, rest);
    let x = var(m, 1);
    let rest = let_in(m, "b1", u64_ty, x, rest);
    let x = runtime(m, "x", u64_ty);
    let (nat, _, _) = nat_parts(m);
    let nat_ty = m.b.type_con(nat);
    let n = runtime(m, "n", nat_ty);
    m.b.lam(&[x, n], rest)
}

#[test]
fn a_place_computed_by_recursion_on_a_variable_cites_the_place_it_is_given() {
    let mut m = fixture();
    let body = place_by_recursion(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_place_computed_by_recursion_on_a_variable_cites_no_other_place() {
    let mut m = fixture();
    let body = place_by_recursion(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `F(k: Nat) -> Type`, local and never unfolded, standing under `outer`
/// binders of which `b1` is the index `b1`: `match k { .Zero => Mut(u64, b1)
/// .Succ(j) => F(j) }`, applied to the variable `n`.
fn local_type_fn(m: &mut Memory, b1: u32, n: u32) -> TermId {
    let (nat, zero, succ) = nat_parts(m);
    // The body stands under k and F.
    let cell = m.b.cell(b1 + 2);
    let zero_branch = writer(m, cell);
    let itself = var(m, 1);
    let j = var(m, 0);
    let succ_branch = m.b.app(itself, &[j]);
    let k = var(m, 1);
    let sort = m.b.sort();
    let body =
        m.b.match_on(k, nat, sort, &[(zero, zero_branch), (succ, succ_branch)]);
    let nat_ty = m.b.type_con(nat);
    let k = runtime(m, "k", nat_ty);
    let sort = m.b.sort();
    let local = m.b.fix("F", &[k], sort, body, Unfold::Opaque);
    let n = var(m, n);
    m.b.app(local, &[n])
}

/// `function (x: u64, n: Nat) { b1 = x; b2 = x; r: F(n) = x; write b = 5; z:
/// F(n) = r; 0 }`, where `b` is `b1` when `named` holds and `b2` when it does
/// not.
fn local_recursive_type(m: &mut Memory, named: bool) -> TermId {
    let u64_ty = m.u64_ty;
    // Under x, n, b1, b2, r, _.
    let zero = m.b.u64_lit(0);
    let r = var(m, 1);
    let z_ty = local_type_fn(m, 3, 4);
    let tail = let_in(m, "z", z_ty, r, zero);
    let five = m.b.u64_lit(5);
    let cell = m.b.cell(if named { 2 } else { 1 });
    let rest = write_then(m, cell, five, 30, tail);
    // Under x, n, b1, b2.
    let x = var(m, 3);
    let r_ty = local_type_fn(m, 1, 2);
    let rest = let_in(m, "r", r_ty, x, rest);
    let x = var(m, 2);
    let rest = let_in(m, "b2", u64_ty, x, rest);
    let x = var(m, 1);
    let rest = let_in(m, "b1", u64_ty, x, rest);
    let x = runtime(m, "x", u64_ty);
    let (nat, _, _) = nat_parts(m);
    let nat_ty = m.b.type_con(nat);
    let n = runtime(m, "n", nat_ty);
    m.b.lam(&[x, n], rest)
}

#[test]
fn a_local_type_function_that_names_a_cell_around_it_cites_it() {
    let mut m = fixture();
    let body = local_recursive_type(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_local_type_function_cites_no_cell_it_does_not_name() {
    let mut m = fixture();
    let body = local_recursive_type(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a move frees through a type's fields --------------------------------------------

/// `drop_box: (a: 0 Place, q: Box(a)) -> Unit`.
fn drop_box_fn(m: &mut Memory, boxt: lus_core::ids::TypeConId) -> GlobalId {
    let unit_ty = unit(m);
    let a = m.b.erased("a", m.place_ty);
    let head = m.b.type_con(boxt);
    let av = m.b.var(0);
    let q_ty = m.b.app(head, &[av]);
    let q = runtime(m, "q", q_ty);
    let drop_ty = m.b.pi(&[a, q], unit_ty);
    m.b.declare("drop_box", drop_ty)
}

/// `s.p.deref`, where `s` is the variable at `ix` of type `Box(a)`.
fn box_pointee(m: &mut Memory, ix: u32) -> PlaceId {
    let s_cell = m.b.cell(ix);
    let field = m.b.proj_place(s_cell, 0, "p");
    m.b.val_place(field)
}

/// `function (a: 0 Place, s: Box(a), r: Ref(u64, a)) { _ =
/// drop_box(a, s); tail }`, `tail` under `a, s, r, _`.
fn move_box_beside_reader(m: &mut Memory, tail: TermId) -> TermId {
    let (boxt, _) = boxed(m);
    move_beside_reader(m, boxt, tail)
}

/// As `move_box_beside_reader`, `s` of the type former `boxt` at `a`.
fn move_beside_reader(m: &mut Memory, boxt: lus_core::ids::TypeConId, tail: TermId) -> TermId {
    let drop = drop_box_fn(m, boxt);
    let place_ty = m.place_ty;
    let a = m.b.erased("a", place_ty);
    let head = m.b.type_con(boxt);
    let av = m.b.var(0);
    let s_ty = m.b.app(head, &[av]);
    let s = runtime(m, "s", s_ty);
    let pointee = m.b.abstract_place(1);
    let rty = reader(m, pointee);
    let r = runtime(m, "r", rty);
    let head = m.b.global(drop);
    let alloc = var(m, 2);
    let s_now = var(m, 1);
    let call = at_app(m, head, &[alloc, s_now], 30);
    let unit_ty = unit(m);
    let body = let_in(m, "_", unit_ty, call, tail);
    m.b.lam(&[a, s, r], body)
}

#[test]
fn a_moved_value_frees_the_pointer_in_its_field_a_live_reader_cites() {
    let mut m = fixture();
    // The reader is returned after the move of `s` frees its cell.
    let tail = var(&mut m, 1);
    let body = move_box_beside_reader(&mut m, tail);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_moved_value_that_holds_a_pointer_passes_once_the_reader_is_dead() {
    let mut m = fixture();
    let tail = m.b.u64_lit(0);
    let body = move_box_beside_reader(&mut m, tail);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `function (a: 0 Place, s: Box(a)) { r = ref s.p.deref; _ = drop_box(a,
/// s); tail }`, `tail` under `a, s, r, _`.
fn move_box_beside_local_reader(m: &mut Memory, tail: TermId) -> TermId {
    let (boxt, _) = boxed(m);
    let drop = drop_box_fn(m, boxt);
    let place_ty = m.place_ty;
    let a = m.b.erased("a", place_ty);
    let head = m.b.type_con(boxt);
    let av = m.b.var(0);
    let s_ty = m.b.app(head, &[av]);
    let s = runtime(m, "s", s_ty);
    let head = m.b.global(drop);
    let alloc = var(m, 2);
    let s_now = var(m, 1);
    let call = at_app(m, head, &[alloc, s_now], 30);
    let unit_ty = unit(m);
    let rest = let_in(m, "_", unit_ty, call, tail);
    let pointee = box_pointee(m, 0);
    let made = lend(m, LendKind::Ref, pointee, 20);
    let pointee = box_pointee(m, 0);
    let rty = reader(m, pointee);
    let body = let_in(m, "r", rty, made, rest);
    m.b.lam(&[a, s], body)
}

#[test]
fn a_move_of_a_value_a_live_local_reader_lends_through_is_refused() {
    let mut m = fixture();
    let back = var(&mut m, 0);
    let read = deref(&mut m, 1, 40);
    let u64_ty = m.u64_ty;
    let tail = let_in(&mut m, "y", u64_ty, read, back);
    let body = move_box_beside_local_reader(&mut m, tail);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_move_of_a_value_a_dead_local_reader_lent_through_passes() {
    let mut m = fixture();
    let tail = m.b.u64_lit(0);
    let body = move_box_beside_local_reader(&mut m, tail);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `Chain(a: 0 Place)` of class `1`, `End` or `Link(p: Ptr(u64, heap,
/// whole, a), rest: Chain(a))`: a type that holds itself.
fn chain(m: &mut Memory) -> lus_core::ids::TypeConId {
    let place_ty = m.place_ty;
    let a = m.b.erased("a", place_ty);
    let chaint = m.b.declare_type_of("Chain", &[a], &[], Some(Class::One));
    let _ = m.b.declare_ctor(chaint, "End", &[], &[]);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = runtime(m, "p", ptr);
    let head = m.b.type_con(chaint);
    let av = m.b.var(1);
    let rest_ty = m.b.app(head, &[av]);
    let rest = runtime(m, "rest", rest_ty);
    let _ = m.b.declare_ctor(chaint, "Link", &[p, rest], &[]);
    chaint
}

#[test]
fn a_moved_value_of_a_type_that_holds_itself_frees_its_pointers() {
    let mut m = fixture();
    let chaint = chain(&mut m);
    let tail = var(&mut m, 1);
    let body = move_beside_reader(&mut m, chaint, tail);
    assert_eq!(found(&errors(m, body)), vec![(4012, 30)]);
}

#[test]
fn a_moved_value_of_a_type_that_holds_itself_passes_once_the_reader_is_dead() {
    let mut m = fixture();
    let chaint = chain(&mut m);
    let tail = m.b.u64_lit(0);
    let body = move_beside_reader(&mut m, chaint, tail);
    assert_eq!(found(&errors(m, body)), vec![]);
}

// ---- a branch that cannot be read ----------------------------------------------------

/// `function (n: Nat, r: F(n)) { r }`, where `F(k: Nat) -> Type` is local
/// and never unfolded: `match k { .Zero => zero .Succ(j) => F(j) }`, and
/// `zero` is `Unit` when `readable` holds and a variable out of scope when
/// it does not.
fn local_type_with_branch(m: &mut Memory, readable: bool) -> TermId {
    let (nat, zero, succ) = nat_parts(m);
    // The body stands under n, k and F.
    let zero_branch = if readable { unit(m) } else { var(m, 99) };
    let itself = var(m, 1);
    let j = var(m, 0);
    let succ_branch = m.b.app(itself, &[j]);
    let k = var(m, 1);
    let sort = m.b.sort();
    let body =
        m.b.match_on(k, nat, sort, &[(zero, zero_branch), (succ, succ_branch)]);
    let nat_ty = m.b.type_con(nat);
    let k = runtime(m, "k", nat_ty);
    let sort = m.b.sort();
    let local = m.b.fix("F", &[k], sort, body, Unfold::Opaque);
    let n = var(m, 0);
    let r_ty = m.b.app(local, &[n]);
    let r = runtime(m, "r", r_ty);
    let nat_ty = m.b.type_con(nat);
    let n = runtime(m, "n", nat_ty);
    let back = var(m, 0);
    m.b.lam(&[n, r], back)
}

fn outcome(mut m: Memory, body: TermId) -> Result<Vec<CheckError>, String> {
    let mut levels = m.b.level_graph();
    let mut cx = m.b.take_cx();
    check_body(&mut cx, &mut levels, &[], body).map_err(|error| error.to_string())
}

#[test]
fn a_branch_of_a_stuck_type_that_cannot_be_read_is_an_error() {
    let mut m = fixture();
    let body = local_type_with_branch(&mut m, false);
    assert!(outcome(m, body).is_err());
}

#[test]
fn a_stuck_type_whose_branches_are_read_passes() {
    let mut m = fixture();
    let body = local_type_with_branch(&mut m, true);
    assert_eq!(outcome(m, body).map(|errors| found(&errors)), Ok(vec![]));
}

// ---- a tail call of a definition ---------------------------------------------------

/// The type `(c: 0 Place, r: Ref(u64, c), x: u64) -> u64`.
fn walker_ty(m: &mut Memory) -> TermId {
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = reader(m, place);
    let r = runtime(m, "r", ty);
    let x = runtime(m, "x", m.u64_ty);
    m.b.pi(&[c, r, x], m.u64_ty)
}

/// A definition of type `walker_ty` whose body is set later.
fn walker(m: &mut Memory, name: &str) -> GlobalId {
    let ty = walker_ty(m);
    m.b.declare_global(
        name,
        ty,
        None,
        Unfold::Transparent,
        lus_core::signature::GlobalKind::Def,
    )
}

/// `callee(<y or c>, <ref y or r>, n)`, with `y`, `c` and `n` at the indices
/// given and `r` just under `c`; the lend or the reader stands at line 30.
fn call_walker(
    m: &mut Memory,
    callee: GlobalId,
    local: bool,
    (y_ix, c_ix, n_ix): (u32, u32, u32),
) -> TermId {
    let (place, lent) = if local {
        let y = m.b.cell(y_ix);
        let place = m.b.place_term(y);
        let y = m.b.cell(y_ix);
        (place, lend(m, LendKind::Ref, y, 30))
    } else {
        let place = var(m, c_ix);
        (place, at(m, Term::Var(Ix(c_ix - 1)), 30))
    };
    let n = var(m, n_ix);
    let head = m.b.global(callee);
    at_app(m, head, &[place, lent, n], 40)
}

/// `function (c: 0 Place, r: Ref(u64, c), x: u64) { y = x; inner }`, `inner`
/// under `c, r, x, y`, set as the body of `id`.
fn walker_body(m: &mut Memory, id: GlobalId, inner: TermId) -> TermId {
    walker_body_of(m, Some(id), inner)
}

/// As `walker_body`, the body of `id` when there is one.
fn walker_body_of(m: &mut Memory, id: Option<GlobalId>, inner: TermId) -> TermId {
    let c = m.b.erased("c", m.place_ty);
    let place = m.b.abstract_place(0);
    let ty = reader(m, place);
    let r = runtime(m, "r", ty);
    let x = runtime(m, "x", m.u64_ty);
    let x_now = var(m, 0);
    let u64_ty = m.u64_ty;
    let body = let_in(m, "y", u64_ty, x_now, inner);
    let body = m.b.lam(&[c, r, x], body);
    if let Some(id) = id
        && let Err(error) = m.b.signature.set_global_body(id, body)
    {
        panic!("the fixture sets a body: {error}");
    }
    body
}

/// `f = function (c: 0 Place, r: Ref(u64, c), x: u64) -> u64 { y = x;
/// f(<y or c>, <ref y or r>, x) }`: a tail call of the definition itself
/// reuses its frame, where `y` lives (`lang.md` 5).
fn lend_to_itself(m: &mut Memory, local: bool) -> (TermId, Vec<GlobalId>) {
    let f = walker(m, "f");
    let call = call_walker(m, f, local, (0, 3, 1));
    (walker_body(m, f, call), vec![f])
}

#[test]
fn a_lend_of_a_local_passed_to_a_tail_call_of_the_definition_itself_is_refused() {
    let mut m = fixture();
    let (body, cycle) = lend_to_itself(&mut m, true);
    assert_eq!(found(&errors_in(m, &cycle, body)), vec![(4013, 30)]);
}

#[test]
fn a_lend_the_caller_holds_passed_to_a_tail_call_of_the_definition_itself_passes() {
    let mut m = fixture();
    let (body, cycle) = lend_to_itself(&mut m, false);
    assert_eq!(found(&errors_in(m, &cycle, body)), vec![]);
}

/// `f = function (..) { y = x; g(y, ref y, x) }` with `g = function (..) {
/// y = x; <f(c, r, x) or x> }`: `g` is in the cycle of `f` when its body
/// calls `f`, and the cycle is the one the caller of the pass finds.
fn lend_to_another(m: &mut Memory, cycle: bool) -> (TermId, Vec<GlobalId>) {
    let f = walker(m, "f");
    let g = walker(m, "g");
    let inner = if cycle {
        call_walker(m, f, false, (0, 3, 1))
    } else {
        var(m, 1)
    };
    let _ = walker_body(m, g, inner);
    let call = call_walker(m, g, true, (0, 3, 1));
    let found = if cycle { vec![f, g] } else { vec![f] };
    (walker_body(m, f, call), found)
}

#[test]
fn a_lend_of_a_local_passed_to_a_tail_call_of_a_definition_of_the_cycle_is_refused() {
    let mut m = fixture();
    let (body, cycle) = lend_to_another(&mut m, true);
    assert_eq!(found(&errors_in(m, &cycle, body)), vec![(4013, 30)]);
}

#[test]
fn a_lend_of_a_local_passed_to_a_tail_call_of_a_definition_out_of_the_cycle_passes() {
    let mut m = fixture();
    let (body, cycle) = lend_to_another(&mut m, false);
    assert_eq!(found(&errors_in(m, &cycle, body)), vec![]);
}

#[test]
fn a_lend_of_a_local_passed_to_a_tail_call_from_a_body_that_is_no_definition_passes() {
    let mut m = fixture();
    // The same call, in a body that is not the body of `f`: a body that is
    // no definition's has no cycle.
    let f = walker(&mut m, "f");
    let call = call_walker(&mut m, f, true, (0, 3, 1));
    let body = walker_body_of(&mut m, None, call);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `f = function (..) { y = x; <z = >loop (n: u64 = x) { f(y, ref y, n) }<;
/// z> }`: the body of a loop in tail position is in tail position of the
/// definition (`lang.md` 2.14).
fn lend_from_a_loop(m: &mut Memory, in_tail: bool) -> (TermId, Vec<GlobalId>) {
    let f = walker(m, "f");
    // Under c, r, x, y, n, again.
    let call = call_walker(m, f, true, (2, 5, 1));
    let n = runtime(m, "n", m.u64_ty);
    let u64_ty = m.u64_ty;
    let looped = m.b.fix_of_kind(
        "again",
        FixKind::Loop,
        &[n],
        u64_ty,
        call,
        Unfold::Transparent,
    );
    let x_now = var(m, 1);
    let run = m.b.app(looped, &[x_now]);
    let inner = if in_tail {
        run
    } else {
        let z = var(m, 0);
        let u64_ty = m.u64_ty;
        let_in(m, "z", u64_ty, run, z)
    };
    (walker_body(m, f, inner), vec![f])
}

#[test]
fn a_lend_of_a_local_passed_from_a_loop_in_tail_position_to_the_definition_is_refused() {
    let mut m = fixture();
    let (body, cycle) = lend_from_a_loop(&mut m, true);
    assert_eq!(found(&errors_in(m, &cycle, body)), vec![(4013, 30)]);
}

#[test]
fn a_lend_of_a_local_passed_from_a_loop_not_in_tail_position_to_the_definition_passes() {
    let mut m = fixture();
    let (body, cycle) = lend_from_a_loop(&mut m, false);
    assert_eq!(found(&errors_in(m, &cycle, body)), vec![]);
}

// ---- the cell behind a pointer -------------------------------------------------------

/// `function (a: 0 Place, b: 0 Place, s: Box(a)) { r = ref s.p.deref; w =
/// mut <a or b>; y = r.deref; y }`: the cell behind `s.p` is the allocation
/// its type names, whatever path reaches it.
fn lend_beside_a_pointee(m: &mut Memory, same: bool) -> TermId {
    let (boxt, _) = boxed(m);
    let place_ty = m.place_ty;
    let a = m.b.erased("a", place_ty);
    let b = m.b.erased("b", place_ty);
    let head = m.b.type_con(boxt);
    let av = m.b.var(1);
    let s_ty = m.b.app(head, &[av]);
    let s = runtime(m, "s", s_ty);
    // Under a, b, s, r, w.
    let back = var(m, 0);
    let read = deref(m, 1, 40);
    let u64_ty = m.u64_ty;
    let rest = let_in(m, "y", u64_ty, read, back);
    // Under a, b, s, r.
    let other = if same { 3 } else { 2 };
    let target = m.b.abstract_place(other);
    let made = lend(m, LendKind::Mut, target, 20);
    let target = m.b.abstract_place(other);
    let wty = writer(m, target);
    let rest = let_in(m, "w", wty, made, rest);
    let pointee = box_pointee(m, 0);
    let made = lend(m, LendKind::Ref, pointee, 11);
    let pointee = box_pointee(m, 0);
    let rty = reader(m, pointee);
    let body = let_in(m, "r", rty, made, rest);
    m.b.lam(&[a, b, s], body)
}

#[test]
fn a_mut_of_the_allocation_a_live_reader_of_a_pointee_reads_is_refused() {
    let mut m = fixture();
    let body = lend_beside_a_pointee(&mut m, true);
    assert_eq!(found(&errors(m, body)), vec![(4012, 20)]);
}

#[test]
fn a_mut_of_another_place_beside_a_live_reader_of_a_pointee_passes() {
    let mut m = fixture();
    let body = lend_beside_a_pointee(&mut m, false);
    assert_eq!(found(&errors(m, body)), vec![]);
}

/// `function (a: 0 Place, s: Box(a)) { ref <s.p.deref or s.p> }`: what the
/// pointer points to is in the heap and outlives the frame; the pointer is
/// a field of a local.
fn reader_of_a_box_returned(behind: bool) -> Vec<(u16, u32)> {
    let mut m = fixture();
    let (boxt, _) = boxed(&mut m);
    let place_ty = m.place_ty;
    let a = m.b.erased("a", place_ty);
    let head = m.b.type_con(boxt);
    let av = m.b.var(0);
    let s_ty = m.b.app(head, &[av]);
    let s = runtime(&mut m, "s", s_ty);
    let place = if behind {
        box_pointee(&mut m, 0)
    } else {
        let s_cell = m.b.cell(0);
        m.b.proj_place(s_cell, 0, "p")
    };
    let made = lend(&mut m, LendKind::Ref, place, 10);
    let body = m.b.lam(&[a, s], made);
    found(&errors(m, body))
}

#[test]
fn a_reader_of_what_a_parameter_points_to_that_is_returned_passes() {
    assert_eq!(reader_of_a_box_returned(true), vec![]);
}

#[test]
fn a_reader_of_a_pointer_a_parameter_holds_that_is_returned_is_refused() {
    assert_eq!(reader_of_a_box_returned(false), vec![(4013, 10)]);
}

/// `function (a: 0 Place, p: Ptr(u64, heap, whole, a), x: u64) { b = x;
/// <write p.deref = ref b; or write b = ref b> 0 }`, with `a` given as a
/// place and not a variable, so that the allocation is not known: a cell
/// behind a pointer is in the heap, and a lend stored there leaves the
/// frame.
fn lend_stored_behind_a_pointer(behind: bool) -> Vec<(u16, u32)> {
    let mut m = fixture();
    let a = m.b.erased("a", m.place_ty);
    let alloc = m.b.abstract_place(0);
    let alloc = m.b.place_term(alloc);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = runtime(&mut m, "p", ptr);
    let u64_ty = m.u64_ty;
    let x = runtime(&mut m, "x", u64_ty);
    // Under a, p, x, b.
    let zero = m.b.u64_lit(0);
    let b = m.b.cell(0);
    let value = lend(&mut m, LendKind::Ref, b, 20);
    let target = if behind {
        let p_cell = m.b.cell(2);
        m.b.val_place(p_cell)
    } else {
        m.b.cell(0)
    };
    let body = write_then(&mut m, target, value, 30, zero);
    let x_now = var(&mut m, 0);
    let u64_ty = m.u64_ty;
    let body = let_in(&mut m, "b", u64_ty, x_now, body);
    let body = m.b.lam(&[a, p, x], body);
    found(&errors(m, body))
}

#[test]
fn a_lend_of_a_local_stored_behind_a_pointer_is_refused() {
    assert_eq!(lend_stored_behind_a_pointer(true), vec![(4013, 30)]);
}

#[test]
fn a_lend_of_a_local_stored_in_a_local_passes() {
    assert_eq!(lend_stored_behind_a_pointer(false), vec![]);
}

// ---- a place given to a type that does not unfold --------------------------------------

/// `Opaque = extern function (c: 0 Place) -> Type`, `mk = extern function
/// (c: 0 Place) -> Opaque(c)` and `keep = extern function (c: 0 Place, v:
/// Opaque(c)) -> u64`.
fn opaque(m: &mut Memory) -> (GlobalId, GlobalId, GlobalId) {
    let c = m.b.erased("c", m.place_ty);
    let sort = m.b.sort();
    let ty = m.b.pi(&[c], sort);
    let opaque = m.b.declare("Opaque", ty);
    let c = m.b.erased("c", m.place_ty);
    let head = m.b.global(opaque);
    let cv = m.b.var(0);
    let made = m.b.app(head, &[cv]);
    let ty = m.b.pi(&[c], made);
    let mk = m.b.declare("mk", ty);
    let c = m.b.erased("c", m.place_ty);
    let head = m.b.global(opaque);
    let cv = m.b.var(0);
    let v_ty = m.b.app(head, &[cv]);
    let v = runtime(m, "v", v_ty);
    let ty = m.b.pi(&[c, v], m.u64_ty);
    let keep = m.b.declare("keep", ty);
    (opaque, mk, keep)
}

/// `function (x: u64) { b = x; y = x; v: Opaque(b) = mk(b); z = read <b or
/// y>; keep(b, v) }`: nothing says how `Opaque` lends the place it is
/// given, so `v` may write it.
fn read_beside_an_opaque_value(same: bool) -> Vec<(u16, u32)> {
    let mut m = fixture();
    let (opaque, mk, keep) = opaque(&mut m);
    // Under x, b, y, v, z.
    let b = m.b.cell(3);
    let place = m.b.place_term(b);
    let v = var(&mut m, 1);
    let head = m.b.global(keep);
    let last = m.b.app(head, &[place, v]);
    // Under x, b, y, v.
    let read_ix = if same { 2 } else { 1 };
    let cell = m.b.cell(read_ix);
    let read = at(&mut m, Term::Read(cell), 30);
    let u64_ty = m.u64_ty;
    let rest = let_in(&mut m, "z", u64_ty, read, last);
    // Under x, b, y.
    let b = m.b.cell(1);
    let place = m.b.place_term(b);
    let head = m.b.global(opaque);
    let v_ty = m.b.app(head, &[place]);
    let b = m.b.cell(1);
    let place = m.b.place_term(b);
    let head = m.b.global(mk);
    let made = m.b.app(head, &[place]);
    let rest = let_in(&mut m, "v", v_ty, made, rest);
    let x_now = var(&mut m, 1);
    let u64_ty = m.u64_ty;
    let rest = let_in(&mut m, "y", u64_ty, x_now, rest);
    let x_now = var(&mut m, 0);
    let u64_ty = m.u64_ty;
    let body = let_in(&mut m, "b", u64_ty, x_now, rest);
    let body = over_x(&mut m, body);
    found(&errors(m, body))
}

#[test]
fn a_read_of_a_place_a_live_opaque_value_is_given_is_refused() {
    assert_eq!(read_beside_an_opaque_value(true), vec![(4012, 30)]);
}

#[test]
fn a_read_of_another_place_beside_a_live_opaque_value_passes() {
    assert_eq!(read_beside_an_opaque_value(false), vec![]);
}

/// `function (c: 0 Place, d: 0 Place, r: Ref(u64, c), v: Opaque(<c or d>))
/// { y = r.deref; keep(<c or d>, v) }`: a variable of type `Place` given
/// to `Opaque` is cited as a writer too.
fn read_through_beside_an_opaque_value(same: bool) -> Vec<(u16, u32)> {
    let mut m = fixture();
    let (opaque, _, keep) = opaque(&mut m);
    let c = m.b.erased("c", m.place_ty);
    let d = m.b.erased("d", m.place_ty);
    let place = m.b.abstract_place(1);
    let ty = reader(&mut m, place);
    let r = runtime(&mut m, "r", ty);
    // Under c, d, r.
    let given = if same { 2 } else { 1 };
    let head = m.b.global(opaque);
    let gv = m.b.var(given);
    let v_ty = m.b.app(head, &[gv]);
    let v = runtime(&mut m, "v", v_ty);
    // Under c, d, r, v, y.
    let head = m.b.global(keep);
    let gv = m.b.var(given + 2);
    let vv = m.b.var(1);
    let last = m.b.app(head, &[gv, vv]);
    let read = deref(&mut m, 1, 30);
    let u64_ty = m.u64_ty;
    let body = let_in(&mut m, "y", u64_ty, read, last);
    let body = m.b.lam(&[c, d, r, v], body);
    found(&errors(m, body))
}

#[test]
fn a_read_through_a_reader_of_a_place_variable_a_live_opaque_value_is_given_is_refused() {
    assert_eq!(read_through_beside_an_opaque_value(true), vec![(4012, 30)]);
}

#[test]
fn a_read_through_a_reader_beside_an_opaque_value_of_another_place_passes() {
    assert_eq!(read_through_beside_an_opaque_value(false), vec![]);
}

// ---- a stack address passed to a tail call ----------------------------------------------

/// `f = function (a: 0 Place, q: Ptr(u64, <stack or heap>, whole, a), x:
/// u64) -> u64 { f(a, q, x) }`: a tail call of the definition itself
/// reuses its frame, where the cell a `Ptr(T, stack)` points to dies
/// (`lang.md` 4.2).
fn stack_to_itself(stack: bool) -> Vec<(u16, u32)> {
    let mut m = fixture();
    let region = if stack {
        let region_ty = m.region_ty;
        let id = m.b.declare("stack", region_ty);
        m.b.signature.builtins_mut().stack = Some(id);
        id
    } else {
        m.heap
    };
    let params = |m: &mut Memory| {
        let a = m.b.erased("a", m.place_ty);
        let alloc = m.b.var(0);
        let ptr = m.ptr_of(m.u64_ty, region, alloc);
        let q = runtime(m, "q", ptr);
        let x = runtime(m, "x", m.u64_ty);
        vec![a, q, x]
    };
    let binders = params(&mut m);
    let ty = m.b.pi(&binders, m.u64_ty);
    let f = m.b.declare_global(
        "f",
        ty,
        None,
        Unfold::Transparent,
        lus_core::signature::GlobalKind::Def,
    );
    let a = var(&mut m, 2);
    let q = at(&mut m, Term::Var(Ix(1)), 30);
    let x = var(&mut m, 0);
    let head = m.b.global(f);
    let call = at_app(&mut m, head, &[a, q, x], 40);
    let binders = params(&mut m);
    let body = m.b.lam(&binders, call);
    if let Err(error) = m.b.signature.set_global_body(f, body) {
        panic!("the fixture sets a body: {error}");
    }
    found(&errors_in(m, &[f], body))
}

#[test]
fn a_stack_address_passed_to_a_tail_call_of_the_definition_is_refused() {
    assert_eq!(stack_to_itself(true), vec![(4013, 30)]);
}

#[test]
fn a_heap_address_passed_to_a_tail_call_of_the_definition_passes() {
    assert_eq!(stack_to_itself(false), vec![]);
}

// ---- an allocation given as a place ------------------------------------------------------

/// `function (a: 0 Place, b: 0 Place, p: Ptr(u64, heap, whole, place a)) {
/// r = ref p.deref; w = mut <a or b>; y = r.deref; y }`: the allocation of
/// `p` is given as a place value, and names the cell that place names.
fn lend_beside_a_placed_allocation(same: bool) -> Vec<(u16, u32)> {
    let mut m = fixture();
    let place_ty = m.place_ty;
    let a = m.b.erased("a", place_ty);
    let b = m.b.erased("b", place_ty);
    let alloc = m.b.abstract_place(1);
    let alloc = m.b.place_term(alloc);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = runtime(&mut m, "p", ptr);
    // Under a, b, p, r, w.
    let back = var(&mut m, 0);
    let read = deref(&mut m, 1, 40);
    let u64_ty = m.u64_ty;
    let rest = let_in(&mut m, "y", u64_ty, read, back);
    // Under a, b, p, r.
    let other = if same { 3 } else { 2 };
    let target = m.b.abstract_place(other);
    let made = lend(&mut m, LendKind::Mut, target, 20);
    let target = m.b.abstract_place(other);
    let wty = writer(&mut m, target);
    let rest = let_in(&mut m, "w", wty, made, rest);
    // Under a, b, p.
    let p_cell = m.b.cell(0);
    let pointee = m.b.val_place(p_cell);
    let made = lend(&mut m, LendKind::Ref, pointee, 11);
    let p_cell = m.b.cell(0);
    let pointee = m.b.val_place(p_cell);
    let rty = reader(&mut m, pointee);
    let body = let_in(&mut m, "r", rty, made, rest);
    let body = m.b.lam(&[a, b, p], body);
    found(&errors(m, body))
}

#[test]
fn a_mut_of_an_allocation_given_as_a_place_beside_a_reader_of_its_pointee_is_refused() {
    assert_eq!(lend_beside_a_placed_allocation(true), vec![(4012, 20)]);
}

#[test]
fn a_mut_of_another_place_beside_a_reader_of_a_pointee_placed_elsewhere_passes() {
    assert_eq!(lend_beside_a_placed_allocation(false), vec![]);
}
