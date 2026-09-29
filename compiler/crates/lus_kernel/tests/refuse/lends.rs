//! The rule of lends (`lang.md` 4.6): what is alive where a cell is written,
//! read, moved, freed or lent, the arguments of one call, the block a lend of
//! a local may not leave, and the loop that is one statement.
//!
//! Each case is built twice, once with the rule broken and once kept. The
//! programs are blocks of bindings, so a small builder keeps the names of the
//! variables and turns each one into its de Bruijn index.

use lus_core::ids::{Class, GlobalId, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, LendKind, SortClass, Unfold, Written};
use lus_kernel::Why;

use crate::fixture::{Case, Fx, HERE};

/// The fixture with the declarations of the prelude and `memory.lus` that the
/// memory terms are read against.
pub struct Lw {
    pub fx: Fx,
    unit_ty: TypeConId,
    not: GlobalId,
    place: GlobalId,
    nat_of: GlobalId,
}

impl Lw {
    pub fn new() -> Lw {
        let mut fx = Fx::new();
        let zero = fx.b.sort_of(SortClass::Zero);
        let place = fx.declare("Place", zero, None, GlobalKind::Extern, false);
        let many = fx.b.sort_of(SortClass::Many);
        let str_ty = fx.declare("Str", many, None, GlobalKind::Extern, false);
        let sort = fx.sort();
        let p = fx.erased("P", sort);
        let zero = fx.b.sort_of(SortClass::Zero);
        let not_ty = fx.b.pi(&[p], zero);
        let not = fx.declare("Not", not_ty, None, GlobalKind::Extern, false);

        // List = 0 type (T: Type) { Nil; Cons(head: T, tail: List(T)); };
        let sort = fx.sort();
        let t = fx.erased("T", sort);
        let list = fx.b.declare_type_of("List", &[t], &[], Some(Class::Zero));
        let nil = fx.b.declare_ctor(list, "Nil", &[], &[]);
        let head_ty = fx.var(0);
        let head = fx.many("head", head_ty);
        let list_head = fx.b.type_con(list);
        let elem = fx.var(1);
        let tail_ty = fx.b.app(list_head, &[elem]);
        let tail = fx.many("tail", tail_ty);
        let cons = fx.b.declare_ctor(list, "Cons", &[head, tail], &[]);

        // nat: function (x: u64) -> Nat, which reads the `u64` index of a
        // place that runs as the `Nat` its bound is asked of (`lang.md` 2.10).
        let word = fx.u64_ty();
        let x = fx.many("x", word);
        let nat = fx.nat_ty();
        let nat_ty = fx.b.pi(&[x], nat);
        let nat_of = fx.declare("nat", nat_ty, None, GlobalKind::Extern, false);

        let builtins = fx.b.signature.builtins_mut();
        builtins.place = Some(place);
        builtins.nat_of_u64 = Some(nat_of);
        builtins.str_type = Some(str_ty);
        builtins.not = Some(not);
        builtins.list = Some(list);
        builtins.nil = Some(nil);
        builtins.cons = Some(cons);
        let (Some(init), Some(unit_ty)) = (builtins.init, builtins.unit) else {
            panic!("the fixture has Content and Unit");
        };
        let content = match fx.b.signature.ctor(init) {
            Some(decl) => decl.type_con,
            None => panic!("the fixture has .Init"),
        };
        fx.b.signature.builtins_mut().content = Some(content);
        Lw {
            fx,
            unit_ty,
            not,
            place,
            nat_of,
        }
    }

    pub fn word(&mut self) -> TermId {
        self.fx.u64_ty()
    }

    pub fn nat(&mut self) -> TermId {
        self.fx.nat_ty()
    }

    pub fn unit(&mut self) -> TermId {
        self.fx.b.type_con(self.unit_ty)
    }

    pub fn unit_value(&mut self) -> TermId {
        self.fx.ctor(self.fx.unit)
    }

    pub fn place_ty(&mut self) -> TermId {
        self.fx.b.global(self.place)
    }

    /// `Not(fact)`.
    pub fn not_of(&mut self, fact: TermId) -> TermId {
        self.fx.call(self.not, &[fact])
    }

    /// The name `name = function (params) -> result { body }`, which runs.
    pub fn func(
        &mut self,
        name: &str,
        params: &[Binder],
        result: TermId,
        body: TermId,
    ) -> GlobalId {
        let ty = self.fx.b.pi(params, result);
        let value = self.fx.b.lam(params, body);
        self.fx.define(name, ty, value, false)
    }

    /// An `extern` that runs, of this type.
    pub fn extern_fn(&mut self, name: &str, params: &[Binder], result: TermId) -> GlobalId {
        let ty = self.fx.b.pi(params, result);
        self.fx.declare(name, ty, None, GlobalKind::Extern, false)
    }

    pub fn case(self, global: GlobalId) -> Case {
        let info = self.fx.info();
        self.fx.case(info, global)
    }

    // ---- the statements of a block ------------------------------------------

    /// `name: Ref(held, place) = ref place`.
    pub fn ref_of(&mut self, blk: &mut Blk, name: &'static str, held: TermId, place: Cell) {
        self.lend_of(blk, name, held, place, LendKind::Ref);
    }

    /// `name: Mut(held, place) = mut place`.
    pub fn mut_of(&mut self, blk: &mut Blk, name: &'static str, held: TermId, place: Cell) {
        self.lend_of(blk, name, held, place, LendKind::Mut);
    }

    pub fn lend_of(
        &mut self,
        blk: &mut Blk,
        name: &'static str,
        held: TermId,
        place: Cell,
        kind: LendKind,
    ) {
        let named = place.make(self, blk);
        let ty = match kind {
            LendKind::Ref => self.fx.b.ref_ty(held, named),
            LendKind::Mut => self.fx.b.mut_ty(held, named),
        };
        let named = place.make(self, blk);
        let value = self.fx.b.lend(kind, named);
        let value = self.fx.here_if(value, blk.mark);
        blk.bind(name, Written::None, ty, value);
    }

    /// `name: ty = read place`.
    pub fn read_into(&mut self, blk: &mut Blk, name: &'static str, ty: TermId, place: Cell) {
        let named = place.make(self, blk);
        let value = self.fx.b.read(named);
        let value = self.fx.here_if(value, blk.mark);
        blk.bind(name, Written::None, ty, value);
    }

    /// `name: ty = <value>`, the value made by the caller under the names so
    /// far.
    pub fn bind_value(&mut self, blk: &mut Blk, name: &'static str, ty: TermId, value: TermId) {
        blk.bind(name, Written::None, ty, value);
    }

    /// `_: Unit = write place = value`.
    pub fn write_to(&mut self, blk: &mut Blk, place: Cell, value: TermId) {
        let named = place.make(self, blk);
        let write = self.fx.b.write(named, value);
        let write = self.fx.here_if(write, blk.mark);
        let unit = self.unit();
        blk.bind("_", Written::None, unit, write);
    }
}

/// `here` for a term that stands at the place a refusal is expected at.
pub trait HereIf {
    fn here_if(&mut self, term: TermId, mark: bool) -> TermId;
}

impl HereIf for Fx {
    fn here_if(&mut self, term: TermId, mark: bool) -> TermId {
        if mark { self.here(term) } else { term }
    }
}

/// A cell, named by the variable that heads it: the cell of the variable, the
/// cell it points to, one of its fields, or one of its elements.
#[derive(Clone, Copy)]
pub enum Cell {
    Var(&'static str),
    Deref(&'static str),
    Field(&'static str, u32),
    Index(&'static str, &'static str),
    ElementOfDeref(&'static str, u64),
}

impl Cell {
    pub fn make(self, lw: &mut Lw, blk: &Blk) -> lus_core::ids::PlaceId {
        match self {
            Cell::Var(name) => lw.fx.b.cell(blk.ix(name)),
            Cell::Deref(name) => {
                let base = lw.fx.b.cell(blk.ix(name));
                lw.fx.b.val_place(base)
            }
            Cell::Field(name, field) => {
                let base = lw.fx.b.cell(blk.ix(name));
                lw.fx.b.proj_place(base, field, "f")
            }
            Cell::Index(name, at) => {
                let base = lw.fx.b.cell(blk.ix(name));
                let base = lw.fx.b.val_place(base);
                let at = lw.fx.var(blk.ix(at));
                lw.fx.b.index_place(base, at)
            }
            Cell::ElementOfDeref(name, at) => {
                let base = lw.fx.b.cell(blk.ix(name));
                let base = lw.fx.b.val_place(base);
                let at = lw.fx.u64_lit(at);
                lw.fx.b.index_place(base, at)
            }
        }
    }
}

/// The bindings of a block, and the names in scope for each one. A term made
/// for a binding stands under the names before it.
pub struct Blk {
    names: Vec<&'static str>,
    lets: Vec<(&'static str, Written, TermId, TermId)>,
    /// Whether the terms made now stand at the place a refusal is expected.
    mark: bool,
}

impl Blk {
    pub fn new(names: &[&'static str]) -> Blk {
        Blk {
            names: names.to_vec(),
            lets: Vec::new(),
            mark: false,
        }
    }

    /// The de Bruijn index of the last variable of that name.
    pub fn ix(&self, name: &str) -> u32 {
        let Some(at) = self.names.iter().rposition(|known| *known == name) else {
            panic!("no variable {name}");
        };
        u32::try_from(self.names.len() - 1 - at).unwrap_or(0)
    }

    pub fn var(&self, lw: &mut Lw, name: &str) -> TermId {
        lw.fx.var(self.ix(name))
    }

    pub fn bind(&mut self, name: &'static str, written: Written, ty: TermId, value: TermId) {
        self.lets.push((name, written, ty, value));
        self.names.push(name);
    }

    /// Marks the terms made until `off` as standing at the expected place.
    pub fn at_fault(&mut self, on: bool) {
        self.mark = on;
    }

    /// The block with `tail` as its last term, under all the names.
    pub fn finish(self, lw: &mut Lw, tail: TermId) -> TermId {
        let mut body = tail;
        for (name, written, ty, value) in self.lets.into_iter().rev() {
            body = lw.fx.binding(name, written, ty, value, body);
        }
        body
    }
}

// ---- a write under a live reader --------------------------------------------------

/// `f = function (x: u64) -> u64 { r = ref x; ...; v = read r.deref; v }`,
/// with the write of `x` before the last mention of `r`, or after it.
fn write_under_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let word = m.word();
    let five = m.fx.u64_lit(5);
    if broken {
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), five);
        blk.at_fault(false);
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    } else {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), five);
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_while_a_reader_of_the_cell_is_used_later_is_refused() {
    write_under_reader(true).refused(Why::LendWrite);
}

#[test]
fn a_write_after_the_last_mention_of_the_reader_passes() {
    write_under_reader(false).accepted();
}

// ---- a read under a live writer ---------------------------------------------------

/// `f = function (x: u64) -> u64 { w = mut x; ...; write w.deref = 1; v }`,
/// with the read of `x` while `w` is used later, or before `w` is made.
fn read_under_writer(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let word = m.word();
    let one = m.fx.u64_lit(1);
    if broken {
        let held = m.word();
        m.mut_of(&mut blk, "w", held, Cell::Var("x"));
        blk.at_fault(true);
        m.read_into(&mut blk, "v", word, Cell::Var("x"));
        blk.at_fault(false);
        m.write_to(&mut blk, Cell::Deref("w"), one);
    } else {
        m.read_into(&mut blk, "v", word, Cell::Var("x"));
        let held = m.word();
        m.mut_of(&mut blk, "w", held, Cell::Var("x"));
        m.write_to(&mut blk, Cell::Deref("w"), one);
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_read_while_a_writer_of_the_cell_is_used_later_is_refused() {
    read_under_writer(true).refused(Why::LendRead);
}

#[test]
fn a_read_before_the_writer_is_made_passes() {
    read_under_writer(false).accepted();
}

// ---- a move under a live reader ---------------------------------------------------

/// `f = function (x: 1 u64) -> u64 { r = ref x; ...; b = read r.deref; a }`,
/// with `a = x`, which moves `x`, before the last mention of `r`, or after it.
fn move_under_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    // take = extern function (v: 1 u64) -> u64
    let word = m.word();
    let v = m.fx.one("v", word);
    let result = m.word();
    let take = m.extern_fn("take", &[v], result);
    let word = m.word();
    let x = m.fx.one("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let (word, other) = (m.word(), m.word());
    let moved = |m: &mut Lw, blk: &Blk| {
        let moved = blk.var(m, "x");
        let moved = m.fx.here(moved);
        m.fx.call(take, &[moved])
    };
    if broken {
        let call = moved(&mut m, &blk);
        m.bind_value(&mut blk, "a", word, call);
        m.read_into(&mut blk, "b", other, Cell::Deref("r"));
    } else {
        m.read_into(&mut blk, "b", other, Cell::Deref("r"));
        let call = moved(&mut m, &blk);
        m.bind_value(&mut blk, "a", word, call);
    }
    let tail = blk.var(&mut m, "a");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_move_while_a_reader_of_the_cell_is_used_later_is_refused() {
    move_under_reader(true).refused(Why::LendMove);
}

#[test]
fn a_move_after_the_last_mention_of_the_reader_passes() {
    move_under_reader(false).accepted();
}

// ---- a free under a live reader ---------------------------------------------------

/// `f = function (p: Ptr(u64)) -> Ptr(u64) { r = ref p.deref; ...; v = read
/// r.deref; q }`, with `q = p`, which hands the allocation over, before the
/// last mention of `r`, or after it.
fn free_under_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.many("p", held);
    let mut blk = Blk::new(&["p"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Deref("p"));
    let (word, ptr) = (m.word(), m.word());
    let ptr = m.fx.ptr_of(ptr);
    if broken {
        let moved = blk.var(&mut m, "p");
        let moved = m.fx.here(moved);
        m.bind_value(&mut blk, "q", ptr, moved);
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    } else {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
        let moved = blk.var(&mut m, "p");
        let moved = m.fx.here(moved);
        m.bind_value(&mut blk, "q", ptr, moved);
    }
    let tail = blk.var(&mut m, "q");
    let body = blk.finish(&mut m, tail);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn giving_away_an_allocation_while_a_reader_of_it_is_used_later_is_refused() {
    free_under_reader(true).refused(Why::LendFree);
}

#[test]
fn giving_away_an_allocation_after_the_last_mention_of_its_reader_passes() {
    free_under_reader(false).accepted();
}

// ---- the arguments of one call ------------------------------------------------------

/// `g = extern function (c: 0 Place, d: 0 Place, a: Ref(u64, c), b: Mut(u64,
/// d)) -> Unit` and `f = function (x: u64, y: u64) -> Unit { g(x, <x or y>,
/// ref x, mut <x or y>) }`: the two arguments lend one cell when the writer is
/// of `x`, and two cells when it is of `y`.
fn alias_in_a_call(broken: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let reader = m.fx.b.ref_ty(word, at_c);
    let a = m.fx.many("a", reader);
    let (word, at_d) = (m.word(), m.fx.b.abstract_place(1));
    let writer = m.fx.b.mut_ty(word, at_d);
    let b = m.fx.many("b", writer);
    let unit = m.unit();
    let g = m.extern_fn("g", &[c, d, a, b], unit);

    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let y = m.fx.many("y", word);
    let blk = Blk::new(&["x", "y"]);
    let other = if broken { "x" } else { "y" };
    let x_cell = Cell::Var("x").make(&mut m, &blk);
    let first = m.fx.b.place_term(x_cell);
    let second_cell = Cell::Var(other).make(&mut m, &blk);
    let second = m.fx.b.place_term(second_cell);
    let x_cell = Cell::Var("x").make(&mut m, &blk);
    let read = m.fx.b.lend(LendKind::Ref, x_cell);
    let read = m.fx.here(read);
    let other_cell = Cell::Var(other).make(&mut m, &blk);
    let write = m.fx.b.lend(LendKind::Mut, other_cell);
    let body = m.fx.call(g, &[first, second, read, write]);
    let result = m.unit();
    let f = m.func("f", &[x, y], result, body);
    m.case(f)
}

#[test]
fn a_call_that_lends_one_cell_to_a_reader_and_a_writer_is_refused() {
    alias_in_a_call(true).refused(Why::LendAlias);
}

#[test]
fn a_call_that_lends_two_cells_passes() {
    alias_in_a_call(false).accepted();
}

// ---- a lend of a local that leaves ---------------------------------------------------

/// `f = function (x: u64, c: 0 Place, r: Ref(u64, c)) -> (p: 0 Place, s:
/// Ref(u64, p)) { y = read x; (<cell>, ref <cell>) }`: a lend of the local
/// `y`, or of the parameter `x` that the frame holds, dies at the return; the
/// cell `r` lends is the caller's to keep.
fn lend_of_a_local(cell: Cell) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, named) = (m.word(), m.fx.b.abstract_place(0));
    let reader = m.fx.b.ref_ty(word, named);
    let r = m.fx.many("r", reader);
    let mut blk = Blk::new(&["x", "c", "r"]);
    let word = m.word();
    m.read_into(&mut blk, "y", word, Cell::Var("x"));
    let named = cell.make(&mut m, &blk);
    let at = m.fx.b.place_term(named);
    let named = cell.make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, named);
    let lent = m.fx.here(lent);
    let ty = tuple_of_a_lend(&mut m);
    let tuple = m.fx.b.tuple(ty, &[at, lent]);
    let tuple = m.fx.here(tuple);
    let body = blk.finish(&mut m, tuple);
    let result = tuple_of_a_lend(&mut m);
    let f = m.func("f", &[x, c, r], result, body);
    m.case(f)
}

/// `(p: 0 Place, r: Ref(u64, p))`.
fn tuple_of_a_lend(m: &mut Lw) -> TermId {
    let place = m.place_ty();
    let p = m.fx.erased("p", place);
    let (word, named) = (m.word(), m.fx.b.abstract_place(0));
    let reader = m.fx.b.ref_ty(word, named);
    let r = m.fx.many("r", reader);
    m.fx.b.tuple_ty(&[p, r])
}

#[test]
fn a_lend_of_a_local_in_the_value_that_leaves_is_refused() {
    lend_of_a_local(Cell::Var("y")).refused(Why::LendScope);
}

#[test]
fn a_lend_of_a_parameter_held_by_value_in_the_value_that_leaves_is_refused() {
    lend_of_a_local(Cell::Var("x")).refused(Why::LendScope);
}

#[test]
fn a_lend_of_the_cell_a_parameter_lends_in_the_value_that_leaves_passes() {
    lend_of_a_local(Cell::Deref("r")).accepted();
}

/// `f = function (x: u64) -> Ref(u64, x) { ref x }`, or `f = function (c: 0
/// Place, r: Ref(u64, c)) -> Ref(u64, c) { ref r.deref }`: the frame holds
/// `x` and dies at the return, and the cell of `c` is the caller's.
fn lend_of_a_parameter(by_value: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let f = if by_value {
        let x = m.fx.many("x", word);
        let promised = m.fx.b.cell(0);
        let result = m.fx.b.ref_ty(word, promised);
        let lent = m.fx.b.cell(0);
        let body = m.fx.b.lend(LendKind::Ref, lent);
        let body = m.fx.here(body);
        m.func("f", &[x], result, body)
    } else {
        let place = m.place_ty();
        let c = m.fx.erased("c", place);
        let named = m.fx.b.abstract_place(0);
        let reader = m.fx.b.ref_ty(word, named);
        let r = m.fx.many("r", reader);
        let word = m.word();
        let promised = m.fx.b.abstract_place(1);
        let result = m.fx.b.ref_ty(word, promised);
        let lent = m.fx.b.cell(0);
        let behind = m.fx.b.val_place(lent);
        let body = m.fx.b.lend(LendKind::Ref, behind);
        m.func("f", &[c, r], result, body)
    };
    m.case(f)
}

#[test]
fn a_function_that_returns_a_lend_of_its_parameter_held_by_value_is_refused() {
    lend_of_a_parameter(true).refused(Why::LendScope);
}

#[test]
fn a_function_that_returns_a_lend_of_the_cell_its_parameter_lends_passes() {
    lend_of_a_parameter(false).accepted();
}

// ---- a loop is one statement --------------------------------------------------------------

/// `f = function (x: u64) -> Unit { r = ref x; _ = loop { v = read r.deref;
/// <write x> unit }; <write x> unit }`, with the write of `x` inside the loop,
/// after the last mention of `r` in the body, or after the loop.
fn loop_is_one_statement(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));

    // The body stands under `x`, `r` and the name of the loop.
    let mut inner = Blk::new(&["x", "r", "loop"]);
    let word = m.word();
    m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    let one = m.fx.u64_lit(1);
    if broken {
        inner.at_fault(true);
        m.write_to(&mut inner, Cell::Var("x"), one);
        inner.at_fault(false);
    }
    let unit = m.unit_value();
    let body = inner.finish(&mut m, unit);
    let result = m.unit();
    let looped =
        m.fx.loop_fix("loop", &[], result, body, Unfold::Transparent);
    let unit = m.unit();
    blk.bind("done", Written::None, unit, looped);
    if !broken {
        let one = m.fx.u64_lit(1);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), one);
    }
    let tail = m.unit_value();
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_in_a_loop_whose_body_mentions_a_reader_made_outside_it_is_refused() {
    loop_is_one_statement(true).refused(Why::LendWrite);
}

#[test]
fn a_write_after_the_loop_that_used_the_reader_passes() {
    loop_is_one_statement(false).accepted();
}

// ---- overlap by prefix ----------------------------------------------------------------------

/// `f = function (t: (a: u64, b: u64)) -> u64 { r = ref t.a; write <t or t.b>
/// = ...; v = read r.deref; v }`: the whole overlaps its field, and another
/// field is another cell.
fn prefix_of_a_field(broken: bool) -> Case {
    let mut m = Lw::new();
    let tuple = |m: &mut Lw| {
        let (word, other) = (m.word(), m.word());
        let a = m.fx.many("a", word);
        let b = m.fx.many("b", other);
        m.fx.b.tuple_ty(&[a, b])
    };
    let ty = tuple(&mut m);
    let t = m.fx.many("t", ty);
    let mut blk = Blk::new(&["t"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Field("t", 0));
    if broken {
        let (one, two) = (m.fx.u64_lit(1), m.fx.u64_lit(2));
        let ty = tuple(&mut m);
        let whole = m.fx.b.tuple(ty, &[one, two]);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("t"), whole);
        blk.at_fault(false);
    } else {
        let one = m.fx.u64_lit(1);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Field("t", 1), one);
        blk.at_fault(false);
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[t], result, body);
    m.case(f)
}

#[test]
fn a_write_of_a_whole_record_while_one_of_its_fields_is_lent_is_refused() {
    prefix_of_a_field(true).refused(Why::LendWrite);
}

#[test]
fn a_write_of_another_field_than_the_lent_one_passes() {
    prefix_of_a_field(false).accepted();
}

/// `f = function (p: Ptr(Array(u64, 4))) -> Ptr(Array(u64, 4)) { r = ref
/// p.deref; write p[<0 or nothing>] = 5; v = read r.deref[0]; p }`: a write
/// to an element is a write to the array it lies in, and a lend of an element
/// is not a lend of the pointer.
fn element_of_a_lent_array(broken: bool) -> Case {
    let mut m = Lw::new();
    let array = |m: &mut Lw| {
        let (word, len) = (m.word(), m.fx.lit(4));
        m.fx.b.array(word, len)
    };
    let array_ty = array(&mut m);
    let held = m.fx.ptr_of(array_ty);
    let p = m.fx.many("p", held);
    let mut blk = Blk::new(&["p"]);
    let held = array(&mut m);
    m.ref_of(&mut blk, "r", held, Cell::Deref("p"));
    let five = m.fx.u64_lit(5);
    let read_ty = m.word();
    if broken {
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::ElementOfDeref("p", 0), five);
        blk.at_fault(false);
        m.read_into(&mut blk, "v", read_ty, Cell::ElementOfDeref("r", 1));
    } else {
        m.read_into(&mut blk, "v", read_ty, Cell::ElementOfDeref("r", 1));
        m.write_to(&mut blk, Cell::ElementOfDeref("p", 0), five);
    }
    let tail = blk.var(&mut m, "p");
    let body = blk.finish(&mut m, tail);
    let array_ty = array(&mut m);
    let result = m.fx.ptr_of(array_ty);
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn a_write_to_an_element_while_the_array_is_lent_and_used_later_is_refused() {
    element_of_a_lent_array(true).refused(Why::LendWrite);
}

#[test]
fn a_write_to_an_element_after_the_last_mention_of_the_reader_passes() {
    element_of_a_lent_array(false).accepted();
}

/// `f = function (buf: Ptr(Array(u64, 4)), i: 0 u64, j: 0 u64[, ne: 0
/// Not(Eq(Nat, nat(i), nat(j)))]) -> Ptr(Array(u64, 4)) { r = ref buf[i];
/// write buf[j] = 1; v = read r.deref; buf }`. The index of a place that runs
/// is a `u64`, and its bound and apartness are asked of `nat(i)` (`lang.md`
/// 2.10).
fn apart_indices(with_proof: bool) -> Case {
    let mut m = Lw::new();
    let nat_of = m.nat_of;
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let buf = m.fx.many("buf", held);
    let word = m.word();
    let i = m.fx.erased("i", word);
    let word = m.word();
    let j = m.fx.erased("j", word);
    // Both indices are in bounds (`lang.md` 2.10).
    let (at_i, four) = (m.fx.var(1), m.fx.lit(4));
    let at_i = m.fx.call(nat_of, &[at_i]);
    let i_in = m.fx.lt_of(at_i, four);
    let ib = m.fx.erased("ib", i_in);
    let (at_j, four) = (m.fx.var(1), m.fx.lit(4));
    let at_j = m.fx.call(nat_of, &[at_j]);
    let j_in = m.fx.lt_of(at_j, four);
    let jb = m.fx.erased("jb", j_in);
    let mut params = vec![buf, i, j, ib, jb];
    let mut names = vec!["buf", "i", "j", "ib", "jb"];
    if with_proof {
        let nat = m.nat();
        let (at_i, at_j) = (m.fx.var(3), m.fx.var(2));
        let at_i = m.fx.call(nat_of, &[at_i]);
        let at_j = m.fx.call(nat_of, &[at_j]);
        let same = m.fx.eq_of(nat, at_i, at_j);
        let apart = m.not_of(same);
        params.push(m.fx.erased("ne", apart));
        names.push("ne");
    }
    let mut blk = Blk::new(&names);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Index("buf", "i"));
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Index("buf", "j"), one);
    blk.at_fault(false);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "buf");
    let body = blk.finish(&mut m, tail);
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    let f = m.func("f", &params, result, body);
    m.case(f)
}

#[test]
fn a_write_to_an_element_that_may_be_the_one_lent_is_refused() {
    apart_indices(false).refused(Why::LendWrite);
}

#[test]
fn a_write_to_an_element_decided_apart_from_the_one_lent_passes() {
    apart_indices(true).accepted();
}

// ---- a type cites what the types of its variables cite ---------------------------------------

/// `f = function (x: u64) -> u64 { r = ref x; s = ref r; ...; t = s; ...; v
/// = read x }`, with the write of `x` while `s` is used later, or after `t`.
/// `s` names the cell of `r`, and cites the cell `r` cites.
fn reader_of_a_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let (word, at_x) = (m.word(), blk.ix("x"));
    let at_x = m.fx.b.cell(at_x);
    let inner = m.fx.b.ref_ty(word, at_x);
    m.ref_of(&mut blk, "s", inner, Cell::Var("r"));
    let one = m.fx.u64_lit(1);
    if broken {
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), one);
        blk.at_fault(false);
        copy_of_s(&mut m, &mut blk);
    } else {
        copy_of_s(&mut m, &mut blk);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), one);
        blk.at_fault(false);
    }
    let tail = m.fx.u64_lit(0);
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

/// `t: Ref(Ref(u64, x), r) = s`.
fn copy_of_s(m: &mut Lw, blk: &mut Blk) {
    let word = m.word();
    let at_x = m.fx.b.cell(blk.ix("x"));
    let inner = m.fx.b.ref_ty(word, at_x);
    let at_r = m.fx.b.cell(blk.ix("r"));
    let copied = m.fx.b.ref_ty(inner, at_r);
    let value = blk.var(m, "s");
    m.bind_value(blk, "t", copied, value);
}

#[test]
fn a_write_while_a_reader_of_a_reader_of_the_cell_is_used_later_is_refused() {
    reader_of_a_reader(true).refused(Why::LendWrite);
}

#[test]
fn a_write_after_the_last_mention_of_the_reader_of_a_reader_passes() {
    reader_of_a_reader(false).accepted();
}

// ---- the rule is read path by path -----------------------------------------------------------

/// `f = function (x: u64, b: Bool) -> Unit { r = ref x; match b { yes => {
/// write x = 1; ...; unit }, no => { v = read r.deref; unit } } }`, with the
/// `yes` branch reading `r` after the write, or not mentioning it again: the
/// other branch's mention does not keep it alive there.
fn branch_mentions_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let boolean = m.fx.b.type_con(m.fx.boolean);
    let b = m.fx.many("b", boolean);
    let mut blk = Blk::new(&["x", "b"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));

    let mut yes = Blk::new(&["x", "b", "r", "same"]);
    let one = m.fx.u64_lit(1);
    yes.at_fault(true);
    m.write_to(&mut yes, Cell::Var("x"), one);
    yes.at_fault(false);
    if broken {
        let word = m.word();
        m.read_into(&mut yes, "v", word, Cell::Deref("r"));
    }
    let unit = m.unit_value();
    let yes = yes.finish(&mut m, unit);

    let mut no = Blk::new(&["x", "b", "r", "same"]);
    let word = m.word();
    m.read_into(&mut no, "v", word, Cell::Deref("r"));
    let unit = m.unit_value();
    let no = no.finish(&mut m, unit);

    let scrutinee = blk.var(&mut m, "b");
    let result = m.unit();
    let (yes_ctor, no_ctor, boolean) = (m.fx.yes, m.fx.no, m.fx.boolean);
    let matched = m.fx.b.match_on(
        scrutinee,
        boolean,
        result,
        &[(yes_ctor, yes), (no_ctor, no)],
    );
    // Each branch knows what it took the scrutinee apart into.
    let mut matched = matched;
    for (number, ctor) in [yes_ctor, no_ctor].into_iter().enumerate() {
        let (boolean_ty, at_b) = (m.fx.b.type_con(boolean), m.fx.var(1));
        let taken = m.fx.ctor(ctor);
        let own = m.fx.eq_of(boolean_ty, at_b, taken);
        let own = m.fx.erased("same", own);
        matched = m.fx.b.with_hypotheses(matched, number, &[own]);
    }
    let body = blk.finish(&mut m, matched);
    let result = m.unit();
    let f = m.func("f", &[x, b], result, body);
    m.case(f)
}

#[test]
fn a_branch_that_reads_the_reader_after_writing_the_cell_is_refused() {
    branch_mentions_reader(true).refused(Why::LendWrite);
}

#[test]
fn a_branch_that_does_not_mention_the_reader_again_may_write_the_cell() {
    branch_mentions_reader(false).accepted();
}

/// `f = function (p: Ptr(Array(u64, 4))) -> Ptr(Array(u64, 4)) { r = ref
/// p[0]; write p[<0 or 1>] = 5; v = read r.deref; p }`: two closed numbers
/// that differ are two cells, and the same number is one.
fn element_by_number(broken: bool) -> Case {
    let mut m = Lw::new();
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let p = m.fx.many("p", held);
    let mut blk = Blk::new(&["p"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::ElementOfDeref("p", 0));
    let five = m.fx.u64_lit(5);
    blk.at_fault(true);
    m.write_to(
        &mut blk,
        Cell::ElementOfDeref("p", if broken { 0 } else { 1 }),
        five,
    );
    blk.at_fault(false);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "p");
    let body = blk.finish(&mut m, tail);
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn a_write_to_the_element_that_is_lent_is_refused() {
    element_by_number(true).refused(Why::LendWrite);
}

#[test]
fn a_write_to_another_element_by_number_passes() {
    element_by_number(false).accepted();
}

/// `f = unbounded function (x: u64) -> Unit { loop (p: 0 Place, r: Ref(u64,
/// p)) { y = read x; loop(<y or x>, ref <y or x>) } (x, ref x) }`: the state
/// of the next turn is a lend of a local of this one, or of a cell that
/// outlives the loop.
fn lend_in_the_next_turn(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let state = |m: &mut Lw| {
        let place = m.place_ty();
        let p = m.fx.erased("p", place);
        let (word, named) = (m.word(), m.fx.b.abstract_place(0));
        let reader = m.fx.b.ref_ty(word, named);
        let r = m.fx.many("r", reader);
        [p, r]
    };
    // The body stands under `x`, the state and the name of the loop.
    let mut inner = Blk::new(&["x", "p", "r", "loop"]);
    let word = m.word();
    m.read_into(&mut inner, "y", word, Cell::Var("x"));
    let named = if broken { "y" } else { "x" };
    let cell = Cell::Var(named).make(&mut m, &inner);
    let at = m.fx.b.place_term(cell);
    let cell = Cell::Var(named).make(&mut m, &inner);
    let lent = m.fx.b.lend(LendKind::Ref, cell);
    let lent = m.fx.here(lent);
    let again = inner.var(&mut m, "loop");
    let call = m.fx.b.app(again, &[at, lent]);
    let body = inner.finish(&mut m, call);
    let (params, result) = (state(&mut m), m.unit());
    let looped = m.fx.loop_fix("loop", &params, result, body, Unfold::Opaque);
    let blk = Blk::new(&["x"]);
    let cell = Cell::Var("x").make(&mut m, &blk);
    let at = m.fx.b.place_term(cell);
    let cell = Cell::Var("x").make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, cell);
    let body = m.fx.b.app(looped, &[at, lent]);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    let mut case = m.case(f);
    if let Some(entry) = case.info.may_not_end.get_mut(f.index() as usize) {
        *entry = true;
    }
    case
}

#[test]
fn a_lend_of_a_local_passed_to_the_next_turn_of_a_loop_is_refused() {
    lend_in_the_next_turn(true).refused(Why::LendScope);
}

#[test]
fn a_lend_of_a_cell_that_outlives_the_loop_may_be_passed_on() {
    lend_in_the_next_turn(false).accepted();
}

// ---- the pointers a value holds ------------------------------------------------------

/// `Box = type { Box(p: Ptr(u64)) }` and `consume = extern function (b: <Box
/// or Ptr(u64)>) -> Unit`: the record, and a function that may free what it
/// is given.
fn boxed(m: &mut Lw, whole: bool) -> (TypeConId, lus_core::ids::CtorId, GlobalId) {
    let boxed = m.fx.b.declare_type("Box", &[], &[]);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let field = m.fx.many("p", ptr);
    let ctor = m.fx.b.declare_ctor(boxed, "Box", &[field], &[]);
    let taken = if whole {
        m.fx.b.type_con(boxed)
    } else {
        let word = m.word();
        m.fx.ptr_of(word)
    };
    let arg = m.fx.many("b", taken);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[arg], unit);
    (boxed, ctor, consume)
}

/// `r: Ref(u64, s.p.deref) = ref s.p.deref`.
fn reader_of_the_box(m: &mut Lw, blk: &mut Blk) {
    let word = m.word();
    let base = m.fx.b.cell(blk.ix("s"));
    let field = m.fx.b.proj_place(base, 0, "p");
    let behind = m.fx.b.val_place(field);
    let ty = m.fx.b.ref_ty(word, behind);
    let base = m.fx.b.cell(blk.ix("s"));
    let field = m.fx.b.proj_place(base, 0, "p");
    let behind = m.fx.b.val_place(field);
    let lent = m.fx.b.lend(LendKind::Ref, behind);
    blk.bind("r", Written::None, ty, lent);
}

/// `_: Unit = consume(<name>)`, the argument at the expected place.
fn consume_of(m: &mut Lw, blk: &mut Blk, consume: GlobalId, name: &str) {
    let given = blk.var(m, name);
    let given = m.fx.here(given);
    let call = m.fx.call(consume, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
}

/// `f = function (s: Box) -> u64 { r = ref s.p.deref; ...; v = read r.deref;
/// v }`, with `consume(s)` before the last mention of `r`, or after it:
/// moving the record hands over the allocation its field points to.
fn record_given_away(broken: bool) -> Case {
    let mut m = Lw::new();
    let (boxed, _, consume) = boxed(&mut m, true);
    let ty = m.fx.b.type_con(boxed);
    let s = m.fx.many("s", ty);
    let mut blk = Blk::new(&["s"]);
    reader_of_the_box(&mut m, &mut blk);
    if broken {
        consume_of(&mut m, &mut blk, consume, "s");
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    if !broken {
        consume_of(&mut m, &mut blk, consume, "s");
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[s], result, body);
    m.case(f)
}

#[test]
fn giving_away_a_record_whose_pointer_a_live_reader_reads_through_is_refused() {
    record_given_away(true).refused(Why::LendFree);
}

#[test]
fn giving_away_a_record_after_the_last_mention_of_the_reader_passes() {
    record_given_away(false).accepted();
}

/// `f = function (s: Box) -> u64 { r = ref s.p.deref; match s { Box(b) => {
/// ...; v = read r.deref; ...; v } } }`, with `consume(b)` before the last
/// mention of `r`, or after it: the field a branch binds is the field of the
/// scrutinee, and taking the record apart frees nothing.
fn field_given_away(free: bool) -> Case {
    let mut m = Lw::new();
    let (boxed, ctor, consume) = boxed(&mut m, false);
    let ty = m.fx.b.type_con(boxed);
    let s = m.fx.many("s", ty);
    let mut blk = Blk::new(&["s"]);
    reader_of_the_box(&mut m, &mut blk);
    // The branch stands under [s, r, b, same].
    let mut inner = Blk::new(&["s", "r", "b", "same"]);
    if free {
        consume_of(&mut m, &mut inner, consume, "b");
    }
    let word = m.word();
    m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    if !free {
        consume_of(&mut m, &mut inner, consume, "b");
    }
    let tail = inner.var(&mut m, "v");
    let branch = inner.finish(&mut m, tail);
    let scrutinee = blk.var(&mut m, "s");
    let result = m.word();
    let matched = m.fx.b.match_on(scrutinee, boxed, result, &[(ctor, branch)]);
    // `same: Eq(Box, s, Box(b))`, under [s, r, b].
    let boxed_ty = m.fx.b.type_con(boxed);
    let (at_s, at_b) = (m.fx.var(2), m.fx.var(0));
    let taken = m.fx.ctor_app(ctor, &[at_b]);
    let own = m.fx.eq_of(boxed_ty, at_s, taken);
    let own = m.fx.erased("same", own);
    let matched = m.fx.b.with_hypotheses(matched, 0, &[own]);
    let body = blk.finish(&mut m, matched);
    let result = m.word();
    let f = m.func("f", &[s], result, body);
    m.case(f)
}

#[test]
fn giving_away_the_field_a_branch_took_out_while_a_reader_through_it_lives_is_refused() {
    field_given_away(true).refused(Why::LendFree);
}

#[test]
fn taking_a_record_apart_while_a_reader_through_its_pointer_lives_passes() {
    field_given_away(false).accepted();
}

/// `f = function (p: Ptr(Ptr(u64))) -> Ptr(Ptr(u64)) { r = ref
/// p.deref.deref; ...; q = read p.deref; n = make(); write p.deref = n; _ =
/// consume(q); ...; p }`, with the read of the inner pointer before the last
/// mention of `r`, or after it: an owned value read out of memory is moved
/// out with the allocation it points to.
fn pointer_read_out(broken: bool) -> Case {
    let mut m = Lw::new();
    let (_, _, consume) = boxed(&mut m, false);
    let word = m.word();
    let made = m.fx.ptr_of(word);
    let make = m.extern_fn("make", &[], made);
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let outer = m.fx.ptr_of(inner);
    let p = m.fx.many("p", outer);
    let mut blk = Blk::new(&["p"]);
    let word = m.word();
    let behind = |m: &mut Lw, blk: &Blk| {
        let base = m.fx.b.cell(blk.ix("p"));
        let at = m.fx.b.val_place(base);
        m.fx.b.val_place(at)
    };
    let named = behind(&mut m, &blk);
    let ty = m.fx.b.ref_ty(word, named);
    let named = behind(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, named);
    blk.bind("r", Written::None, ty, lent);
    let word = m.word();
    if !broken {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    }
    let word_ptr = m.word();
    let inner = m.fx.ptr_of(word_ptr);
    blk.at_fault(true);
    m.read_into(&mut blk, "q", inner, Cell::Deref("p"));
    blk.at_fault(false);
    let word_ptr = m.word();
    let fresh = m.fx.ptr_of(word_ptr);
    let call = m.fx.call(make, &[]);
    blk.bind("n", Written::None, fresh, call);
    let replaced = blk.var(&mut m, "n");
    m.write_to(&mut blk, Cell::Deref("p"), replaced);
    let given = blk.var(&mut m, "q");
    let call = m.fx.call(consume, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    if broken {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    }
    let tail = blk.var(&mut m, "p");
    let body = blk.finish(&mut m, tail);
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let result = m.fx.ptr_of(inner);
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn reading_out_a_pointer_while_a_reader_of_what_it_points_to_lives_is_refused() {
    pointer_read_out(true).refused(Why::LendFree);
}

#[test]
fn reading_out_a_pointer_after_the_last_mention_of_the_reader_passes() {
    pointer_read_out(false).accepted();
}

// ---- a place a `match` stands for --------------------------------------------------------

/// `Ref(u64, match b { yes => x, no => y })`, standing under [b, x, y].
fn reader_of_a_choice(m: &mut Lw) -> TermId {
    let boolean = m.fx.boolean;
    let (yes, no) = (m.fx.yes, m.fx.no);
    // Each branch stands under one more binder, its hypothesis.
    let x = m.fx.b.cell(2);
    let y = m.fx.b.cell(1);
    let (x, y) = (m.fx.b.place_term(x), m.fx.b.place_term(y));
    let scrutinee = m.fx.var(2);
    let place = m.place_ty();
    let mut matched =
        m.fx.b
            .match_on(scrutinee, boolean, place, &[(yes, x), (no, y)]);
    for (number, ctor) in [yes, no].into_iter().enumerate() {
        let boolean_ty = m.fx.b.type_con(boolean);
        let at_b = m.fx.var(2);
        let taken = m.fx.ctor(ctor);
        let own = m.fx.eq_of(boolean_ty, at_b, taken);
        let own = m.fx.erased("same", own);
        matched = m.fx.b.with_hypotheses(matched, number, &[own]);
    }
    let named = m.fx.b.place(lus_core::term::Place::Term(matched));
    let word = m.word();
    m.fx.b.ref_ty(word, named)
}

/// `g = extern function (b: Bool, x: u64, y: u64) -> Ref(u64, match b { yes
/// => x, no => y })` and `f = function (flag: Bool, a: u64, c: u64) -> u64 {
/// r = g(flag, a, c); <write>; v = read r.deref; v }`: the reader cites each
/// cell the `match` may name.
fn write_under_a_choice(written: Option<&'static str>) -> Case {
    let mut m = Lw::new();
    let boolean = m.fx.b.type_con(m.fx.boolean);
    let b = m.fx.many("b", boolean);
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let y = m.fx.many("y", word);
    let chosen = reader_of_a_choice(&mut m);
    let g = m.extern_fn("g", &[b, x, y], chosen);
    let boolean = m.fx.b.type_con(m.fx.boolean);
    let flag = m.fx.many("flag", boolean);
    let word = m.word();
    let a = m.fx.many("a", word);
    let word = m.word();
    let c = m.fx.many("c", word);
    let mut blk = Blk::new(&["flag", "a", "c"]);
    let ty = reader_of_a_choice(&mut m);
    let args = [
        blk.var(&mut m, "flag"),
        blk.var(&mut m, "a"),
        blk.var(&mut m, "c"),
    ];
    let call = m.fx.call(g, &args);
    blk.bind("r", Written::None, ty, call);
    if let Some(cell) = written {
        let five = m.fx.u64_lit(5);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var(cell), five);
        blk.at_fault(false);
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[flag, a, c], result, body);
    m.case(f)
}

#[test]
fn a_write_to_a_cell_one_branch_of_a_live_reader_names_is_refused() {
    write_under_a_choice(Some("a")).refused(Why::LendWrite);
    write_under_a_choice(Some("c")).refused(Why::LendWrite);
}

#[test]
fn a_reader_of_a_cell_a_match_chooses_passes_when_nothing_writes() {
    write_under_a_choice(None).accepted();
}

// ---- a function applied where it stands -----------------------------------------------------

/// `f = function (x: u64) -> u64 { (function (y: u64) -> u64 { r = ref y;
/// ...; v = read r.deref; ...; v })(x) }`, with the write of `y` before the
/// last mention of `r`, or after it: the body is walked as any function is.
fn applied_in_place(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut inner = Blk::new(&["x", "y"]);
    let held = m.word();
    m.ref_of(&mut inner, "r", held, Cell::Var("y"));
    let word = m.word();
    if !broken {
        m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    }
    let five = m.fx.u64_lit(5);
    inner.at_fault(true);
    m.write_to(&mut inner, Cell::Var("y"), five);
    inner.at_fault(false);
    if broken {
        m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    }
    let tail = inner.var(&mut m, "v");
    let body = inner.finish(&mut m, tail);
    let word = m.word();
    let y = m.fx.many("y", word);
    let function = m.fx.b.lam(&[y], body);
    let given = m.fx.var(0);
    let applied = m.fx.b.app(function, &[given]);
    let result = m.word();
    let f = m.func("f", &[x], result, applied);
    m.case(f)
}

#[test]
fn a_write_under_a_live_reader_in_a_function_applied_where_it_stands_is_refused() {
    applied_in_place(true).refused(Why::LendWrite);
}

#[test]
fn a_function_applied_where_it_stands_that_keeps_the_rule_passes() {
    applied_in_place(false).accepted();
}

// ---- a lend stored where it outlives its cell --------------------------------------------------

/// `f = function (c: 0 Place, q: Ref(u64, c), p: Ptr(Ref(u64, c))) ->
/// Ptr(Ref(u64, c)) { x = 5; write p.deref = ref <x or q.deref>; p }`: what
/// `p` points to outlives the local `x`, and the cell `q` lends outlives the
/// call.
fn lend_stored_behind_a_pointer(local: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let reader = m.fx.b.ref_ty(word, named);
    let q = m.fx.many("q", reader);
    let pointer = |m: &mut Lw, at: u32| {
        let word = m.word();
        let named = m.fx.b.abstract_place(at);
        let reader = m.fx.b.ref_ty(word, named);
        m.fx.ptr_of(reader)
    };
    // `p` stands under [c, q]; the result under [c, q, p].
    let held = pointer(&mut m, 1);
    let p = m.fx.many("p", held);
    let mut blk = Blk::new(&["c", "q", "p"]);
    let five = m.fx.u64_lit(5);
    let word = m.word();
    blk.bind("x", Written::None, word, five);
    let cell = if local {
        Cell::Var("x")
    } else {
        Cell::Deref("q")
    };
    let named = cell.make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, named);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("p"), lent);
    blk.at_fault(false);
    let tail = blk.var(&mut m, "p");
    let body = blk.finish(&mut m, tail);
    let result = pointer(&mut m, 2);
    let f = m.func("f", &[c, q, p], result, body);
    m.case(f)
}

#[test]
fn a_lend_of_a_local_written_behind_a_pointer_is_refused() {
    lend_stored_behind_a_pointer(true).refused(Why::LendScope);
}

#[test]
fn a_lend_of_a_cell_the_caller_keeps_written_behind_a_pointer_passes() {
    lend_stored_behind_a_pointer(false).accepted();
}

// ---- the pointers behind a pointer ---------------------------------------------------

/// `f = function (p: Ptr(Ptr(u64))) -> u64 { r = ref p.deref.deref; ...; v =
/// read r.deref; ...; v }`, with `consume(p)` before the last mention of `r`,
/// or after it: moving a pointer hands over every allocation reachable
/// through it, the one its pointee points to included.
fn pointer_to_pointer_given_away(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let outer = m.fx.ptr_of(inner);
    let arg = m.fx.many("b", outer);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[arg], unit);
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let outer = m.fx.ptr_of(inner);
    let p = m.fx.many("p", outer);
    let mut blk = Blk::new(&["p"]);
    let behind = |m: &mut Lw, blk: &Blk| {
        let base = m.fx.b.cell(blk.ix("p"));
        let at = m.fx.b.val_place(base);
        m.fx.b.val_place(at)
    };
    let word = m.word();
    let named = behind(&mut m, &blk);
    let ty = m.fx.b.ref_ty(word, named);
    let named = behind(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, named);
    blk.bind("r", Written::None, ty, lent);
    if broken {
        consume_of(&mut m, &mut blk, consume, "p");
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    if !broken {
        consume_of(&mut m, &mut blk, consume, "p");
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn giving_away_a_pointer_while_a_reader_behind_its_pointee_lives_is_refused() {
    pointer_to_pointer_given_away(true).refused(Why::LendFree);
}

#[test]
fn giving_away_a_pointer_after_the_last_mention_of_the_reader_behind_it_passes() {
    pointer_to_pointer_given_away(false).accepted();
}

// ---- a reader is not a writer --------------------------------------------------------

/// `f = function (x: u64) -> u64 { w = <ref or mut> x; write w.deref = 1; v =
/// read x; v }`: a writer writes its cell, and a reader cannot.
fn write_through(kind: LendKind) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.lend_of(&mut blk, "w", held, Cell::Var("x"), kind);
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("w"), one);
    blk.at_fault(false);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Var("x"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_through_a_reader_is_refused() {
    write_through(LendKind::Ref).refused(Why::LendReader);
}

#[test]
fn a_write_through_a_writer_passes() {
    write_through(LendKind::Mut).accepted();
}

// ---- a writer is used whole once -----------------------------------------------------

/// `give = extern function (c: 0 Place, w: Mut(u64, c)) -> Unit` and `f =
/// function (x: u64) -> Unit { w = mut x; _ = give(x, w); ...; unit }`, with a
/// second `give(x, w)` or none.
fn writer_passed_on(twice: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let unit = m.unit();
    let give = m.extern_fn("give", &[c, w], unit);
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.mut_of(&mut blk, "w", held, Cell::Var("x"));
    let times = if twice { 2 } else { 1 };
    for time in 0..times {
        let cell = Cell::Var("x").make(&mut m, &blk);
        let named = m.fx.b.place_term(cell);
        let given = blk.var(&mut m, "w");
        // The walk meets the later use first, so the earlier one is the second.
        let given = if time == 0 { m.fx.here(given) } else { given };
        let call = m.fx.call(give, &[named, given]);
        let unit = m.unit();
        blk.bind("_", Written::None, unit, call);
    }
    let tail = m.unit_value();
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

/// The rule of lends alone on the case's global, apart from the count of
/// uses that runs before it.
fn lends_alone(case: &Case) -> Result<(), lus_kernel::Refusal> {
    let mut kernel = lus_kernel::Kernel::new(&case.fx.b.store, &case.fx.b.signature, &case.info);
    lus_kernel::lends::check_lends(&mut kernel, case.global)
}

#[test]
fn a_writer_passed_on_twice_is_refused_by_the_rule_of_lends() {
    let case = writer_passed_on(true);
    let refusal = lends_alone(&case).err();
    assert_eq!(
        refusal.map(|r| (r.why, r.origin)),
        Some((Why::LendUnique, Origin(HERE)))
    );
    assert!(case.fx.run(&case.info).is_err());
}

#[test]
fn a_writer_passed_on_once_passes() {
    let case = writer_passed_on(false);
    assert_eq!(lends_alone(&case), Ok(()));
    case.accepted();
}

// ---- a lend into the same value --------------------------------------------------------

/// `(p: Ptr(u64), r: Ref(u64, p.deref))`, or `(p: u64, r: Ref(u64, p))` when
/// `inline`.
fn self_lending(m: &mut Lw, inline: bool) -> TermId {
    let word = m.word();
    let first_ty = if inline { word } else { m.fx.ptr_of(word) };
    let first = m.fx.many("p", first_ty);
    let word = m.word();
    let base = m.fx.b.cell(0);
    let named = if inline { base } else { m.fx.b.val_place(base) };
    let lent = m.fx.b.ref_ty(word, named);
    let second = m.fx.many("r", lent);
    m.fx.b.tuple_ty(&[first, second])
}

/// `(p: Ptr(u64), q: Ptr(u64), r: Ref(u64, p.deref))`, or with `declared`
/// the type `Held = type { Held(p: Ptr(u64), q: Ptr(u64), r: Ref(u64,
/// p.deref)) }` declared once.
fn two_pointers_one_lent(m: &mut Lw, declared: Option<TypeConId>) -> TermId {
    if let Some(held) = declared {
        return m.fx.b.type_con(held);
    }
    let fields = two_pointers_fields(m);
    m.fx.b.tuple_ty(&fields)
}

/// A type former whose one constructor has the fields of
/// `two_pointers_one_lent`.
fn two_pointers_declared(m: &mut Lw) -> TypeConId {
    let held = m.fx.b.declare_type("Held", &[], &[]);
    let fields = two_pointers_fields(m);
    m.fx.b.declare_ctor(held, "Held", &fields, &[]);
    held
}

fn two_pointers_fields(m: &mut Lw) -> [Binder; 3] {
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let first = m.fx.many("p", ptr);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let second = m.fx.many("q", ptr);
    let word = m.word();
    let base = m.fx.b.cell(1);
    let named = m.fx.b.val_place(base);
    let lent = m.fx.b.ref_ty(word, named);
    let third = m.fx.many("r", lent);
    [first, second, third]
}

/// `keep = extern function (t: ty) -> Unit`.
fn keep_of(m: &mut Lw, ty: TermId) -> GlobalId {
    let t = m.fx.many("t", ty);
    let unit = m.unit();
    m.extern_fn("keep", &[t], unit)
}

/// `f = function (t: (p: Ptr(u64), q: Ptr(u64), r: Ref(u64, p.deref))) -> u64
/// { write t.<p or q>.deref = 1; v = read t.r.deref; _ = keep(t); v }`, `t`
/// a tuple or a `Held`: the field that lends holds the cell an earlier field
/// points to, and no other.
fn write_beside_own_field(field: u32, declared: bool) -> Case {
    let mut m = Lw::new();
    let held = declared.then(|| two_pointers_declared(&mut m));
    let ty = two_pointers_one_lent(&mut m, held);
    let keep = keep_of(&mut m, ty);
    let ty = two_pointers_one_lent(&mut m, held);
    let t = m.fx.many("t", ty);
    let mut blk = Blk::new(&["t"]);
    let base = m.fx.b.cell(blk.ix("t"));
    let at = m.fx.b.proj_place(base, field, "f");
    let cell = m.fx.b.val_place(at);
    let one = m.fx.u64_lit(1);
    let write = m.fx.b.write(cell, one);
    let write = m.fx.here(write);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, write);
    let base = m.fx.b.cell(blk.ix("t"));
    let at = m.fx.b.proj_place(base, 2, "r");
    let cell = m.fx.b.val_place(at);
    let read = m.fx.b.read(cell);
    let word = m.word();
    blk.bind("v", Written::None, word, read);
    let given = blk.var(&mut m, "t");
    let call = m.fx.call(keep, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[t], result, body);
    m.case(f)
}

#[test]
fn a_write_of_the_cell_a_field_of_a_live_tuple_lends_is_refused() {
    write_beside_own_field(0, false).refused(Why::LendWrite);
}

#[test]
fn a_write_of_a_cell_no_field_of_the_tuple_lends_passes() {
    write_beside_own_field(1, false).accepted();
}

#[test]
fn a_write_of_the_cell_a_field_of_a_live_record_lends_is_refused() {
    write_beside_own_field(0, true).refused(Why::LendWrite);
}

#[test]
fn a_write_of_a_cell_no_field_of_the_record_lends_passes() {
    write_beside_own_field(1, true).accepted();
}

/// `f = function (t: (p: u64, r: Ref(u64, p))) -> Unit { unit }`: a field
/// that lends a cell an earlier field holds inline would point at the old
/// place once the tuple moves.
#[test]
fn a_field_that_lends_an_inline_field_of_the_same_value_is_refused() {
    let mut m = Lw::new();
    let ty = self_lending(&mut m, true);
    let t = m.fx.many("t", ty);
    let unit = m.unit_value();
    let body = m.fx.here(unit);
    let result = m.unit();
    let f = m.func("f", &[t], result, body);
    m.case(f).refused(Why::LendScope);
}

/// `f = function (t: (p: Ptr(u64), r: Ref(u64, p.deref))) -> Unit { keep(t)
/// }`: a field may lend what an earlier field points to, and the tuple moves
/// whole with the allocation.
#[test]
fn a_tuple_that_lends_what_its_own_pointer_points_to_moves_whole() {
    let mut m = Lw::new();
    let ty = self_lending(&mut m, false);
    let keep = keep_of(&mut m, ty);
    let ty = self_lending(&mut m, false);
    let t = m.fx.many("t", ty);
    let given = m.fx.var(0);
    let body = m.fx.call(keep, &[given]);
    let result = m.unit();
    let f = m.func("f", &[t], result, body);
    m.case(f).accepted();
}
