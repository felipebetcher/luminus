//! Programs the rule of lends accepts (`lang.md` 4.6): what stays alive only
//! as long as a later term mentions it, what a writer does through itself,
//! and the readers that stand together. Each one is a hand-built function
//! over the same blocks of bindings as the refusals of `refuse/lends.rs`, whose
//! cases run again here with the kit they are written with.

#[allow(dead_code)]
#[path = "refuse/fixture.rs"]
mod fixture;

#[allow(dead_code)]
#[path = "refuse/lends.rs"]
mod kit;

use kit::{Blk, Cell, Lw};
use lus_core::term::{LendKind, Unfold, Written};

/// `f = function (x: u64) -> u64 { r = ref x; s = ref x; a = read r.deref; b =
/// read s.deref; c = read x; write x = 1; a }`: any number of readers stand
/// together, the cell is read while they live, and it is written once none is
/// used later.
#[test]
fn readers_stand_together_and_the_cell_is_written_after_them() {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let (held, other) = (m.word(), m.word());
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    m.ref_of(&mut blk, "s", other, Cell::Var("x"));
    let word = m.word();
    m.read_into(&mut blk, "a", word, Cell::Deref("r"));
    let word = m.word();
    m.read_into(&mut blk, "b", word, Cell::Deref("s"));
    let word = m.word();
    m.read_into(&mut blk, "c", word, Cell::Var("x"));
    let one = m.fx.u64_lit(1);
    m.write_to(&mut blk, Cell::Var("x"), one);
    let tail = blk.var(&mut m, "a");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f).accepted();
}

/// `f = function (x: u64) -> u64 { w = mut x; write w.deref = 1; v = read
/// w.deref; write w.deref = 2; u = read x; u }`: the writer reads and writes
/// its cell through itself, and once it is not used the cell is read again.
#[test]
fn a_writer_reads_and_writes_through_itself_and_gives_the_cell_back() {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.mut_of(&mut blk, "w", held, Cell::Var("x"));
    let one = m.fx.u64_lit(1);
    m.write_to(&mut blk, Cell::Deref("w"), one);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("w"));
    let two = m.fx.u64_lit(2);
    m.write_to(&mut blk, Cell::Deref("w"), two);
    let word = m.word();
    m.read_into(&mut blk, "u", word, Cell::Var("x"));
    let tail = blk.var(&mut m, "u");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f).accepted();
}

/// `f = function (x: u64) -> u64 { y = read x; r = ref y; v = read r.deref;
/// v }`: a lend of a local that dies with it, inside the block that made it.
#[test]
fn a_lend_of_a_local_used_inside_its_block_passes() {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let word = m.word();
    m.read_into(&mut blk, "y", word, Cell::Var("x"));
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("y"));
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f).accepted();
}

/// `g = extern function (c: 0 Place, d: 0 Place, a: Ref(u64, c), b: Ref(u64,
/// d)) -> Unit` and `f = function (x: u64) -> Unit { g(x, x, ref x, ref x)
/// }`: two readers of one cell in one call.
#[test]
fn two_readers_of_one_cell_in_one_call_pass() {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let reader = m.fx.b.ref_ty(word, at_c);
    let a = m.fx.many("a", reader);
    let (word, at_d) = (m.word(), m.fx.b.abstract_place(1));
    let other = m.fx.b.ref_ty(word, at_d);
    let b = m.fx.many("b", other);
    let unit = m.unit();
    let g = m.extern_fn("g", &[c, d, a, b], unit);

    let word = m.word();
    let x = m.fx.many("x", word);
    let blk = Blk::new(&["x"]);
    let mut args = Vec::new();
    for _ in 0..2 {
        let cell = Cell::Var("x").make(&mut m, &blk);
        args.push(m.fx.b.place_term(cell));
    }
    for _ in 0..2 {
        let cell = Cell::Var("x").make(&mut m, &blk);
        args.push(m.fx.b.lend(LendKind::Ref, cell));
    }
    let body = m.fx.call(g, &args);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    m.case(f).accepted();
}

/// `f = function (x: u64) -> Unit { _ = loop { r = ref x; v = read r.deref;
/// write x = 1; unit }; unit }`: a reader made in the body dies in it, so the
/// write after its last mention is not under it, whatever the next turn does.
#[test]
fn a_reader_made_in_a_loop_dies_in_it() {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    // The body stands under `x` and the name of the loop.
    let mut inner = Blk::new(&["x", "loop"]);
    let held = m.word();
    m.ref_of(&mut inner, "r", held, Cell::Var("x"));
    let word = m.word();
    m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    let one = m.fx.u64_lit(1);
    m.write_to(&mut inner, Cell::Var("x"), one);
    let unit = m.unit_value();
    let body = inner.finish(&mut m, unit);
    let result = m.unit();
    let looped =
        m.fx.loop_fix("loop", &[], result, body, Unfold::Transparent);
    let unit = m.unit();
    blk.bind("done", Written::None, unit, looped);
    let tail = m.unit_value();
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    m.case(f).accepted();
}

/// `f = function (x: u64, y: u64) -> Unit { r = ref y; _ = loop { write x = 1;
/// unit }; v = read r.deref; unit }`: a write in the loop of a cell that no
/// reader alive in it cites.
#[test]
fn a_write_in_a_loop_of_a_cell_no_live_reader_cites_passes() {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let y = m.fx.many("y", word);
    let mut blk = Blk::new(&["x", "y"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("y"));
    // The body stands under `x`, `y`, `r` and the name of the loop.
    let mut inner = Blk::new(&["x", "y", "r", "loop"]);
    let one = m.fx.u64_lit(1);
    m.write_to(&mut inner, Cell::Var("x"), one);
    let unit = m.unit_value();
    let body = inner.finish(&mut m, unit);
    let result = m.unit();
    let looped =
        m.fx.loop_fix("loop", &[], result, body, Unfold::Transparent);
    let unit = m.unit();
    blk.bind("done", Written::None, unit, looped);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = m.unit_value();
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[x, y], result, body);
    m.case(f).accepted();
}

/// `f = function (t: (a: u64, b: u64)) -> u64 { r = ref t.a; s = mut t.b; write
/// s.deref = 1; v = read r.deref; v }`: a writer of one field stands beside a
/// reader of another.
#[test]
fn a_writer_of_one_field_stands_beside_a_reader_of_another() {
    let mut m = Lw::new();
    let (word, other) = (m.word(), m.word());
    let a = m.fx.many("a", word);
    let b = m.fx.many("b", other);
    let ty = m.fx.b.tuple_ty(&[a, b]);
    let t = m.fx.many("t", ty);
    let mut blk = Blk::new(&["t"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Field("t", 0));
    let held = m.word();
    m.mut_of(&mut blk, "s", held, Cell::Field("t", 1));
    let one = m.fx.u64_lit(1);
    m.write_to(&mut blk, Cell::Deref("s"), one);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[t], result, body);
    m.case(f).accepted();
}
