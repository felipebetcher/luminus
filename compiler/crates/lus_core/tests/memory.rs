//! A record in memory is its fields in memory (`lang.md` 2.10), on terms made
//! by hand with `lus_core::testing`.
//!
//! The fixture declares what `memory.lus` declares as far as a path needs it:
//! `Ptr`, the state of a cell, a `Fraction` and `CellPerm`, and the records a
//! cell may hold: one whose fields both occupy a cell, one with an erased
//! field, one with a field whose type has no size, and one with a field whose
//! type mentions an earlier field.

use lus_core::check::CheckInfo;
use lus_core::check::memory::{Opened, Whole, whole_of};
use lus_core::check::typing::{Locals, type_of};
use lus_core::check::usage::{UsageError, check_body};
use lus_core::conv::{Conv, ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval, project};
use lus_core::ids::{CtorId, GlobalId, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::print::{PrintOptions, print_open_term};
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::{JoinData, SortClass, Term, Unfold};
use lus_core::testing::Builder;
use lus_core::value::Value;

// ---- the fixture ------------------------------------------------------------

/// What `memory.lus` declares, and the records a cell may hold.
struct Setup {
    b: Builder,
    /// `u64`, an `extern` type, which has a size.
    number: TermId,
    ptr: GlobalId,
    cell_perm: GlobalId,
    uninit: CtorId,
    init: CtorId,
    whole: CtorId,
    half: CtorId,
    /// `Node`: two fields, each one word.
    node: TypeConId,
    node_ctor: CtorId,
    /// `Tagged`: a field with no mark, which is erased.
    tagged: TypeConId,
    tagged_ctor: CtorId,
    /// `Padded`: two fields with a cell and one between them with none.
    padded: TypeConId,
    padded_ctor: CtorId,
    /// `Unit`, the type of that field, which has no size.
    unit: TermId,
    /// `Held`: a field whose type has no size.
    held: TypeConId,
    /// `Sized`: a field whose type mentions the field before it.
    sized: TypeConId,
    /// `Counted`: a field that mentions the field before it and has no size,
    /// as the `ok` of a `Vec` does (`lang.md` 2.10).
    counted: TypeConId,
    counted_ctor: CtorId,
    /// `Proof(n)`, the type of that field.
    proof: TypeConId,
}

impl Setup {
    fn new() -> Setup {
        let mut b = Builder::new();
        let many = b.sort_of(SortClass::Many);
        let number_global =
            b.declare_global("u64", many, None, Unfold::Transparent, GlobalKind::Extern);
        let sort = b.sort();
        let number = b.global(number_global);

        // A type with one constructor and no field, which has no size.
        let unit = b.declare_type("Unit", &[], &[]);
        let _ = b.declare_ctor(unit, "unit", &[], &[]);
        let unit_term = b.type_con(unit);

        // Ptr: function (T: Type) -> Type
        let type_binder = b.erased("T", sort);
        let ptr_ty = b.pi(&[type_binder], sort);
        let ptr = b.declare_global("Ptr", ptr_ty, None, Unfold::Transparent, GlobalKind::Extern);

        // CellState = type (T: Type) { uninit; init(value: T); }
        let state_param = b.erased("T", sort);
        let cell_state = b.declare_type("CellState", &[state_param], &[]);
        let uninit = b.declare_ctor(cell_state, "uninit", &[], &[]);
        let held_value = b.var(0);
        let value_binder = b.binder(Mark::Many, "value", held_value);
        let init = b.declare_ctor(cell_state, "init", &[value_binder], &[]);

        // Fraction = type Fraction { whole; half(of: Fraction); }
        let fraction = b.declare_type("Fraction", &[], &[]);
        let whole = b.declare_ctor(fraction, "whole", &[], &[]);
        let fraction_term = b.type_con(fraction);
        let of_binder = b.binder(Mark::Many, "of", fraction_term);
        let half = b.declare_ctor(fraction, "half", &[of_binder], &[]);

        // CellPerm: function (T, ptr: Ptr(T), state: CellState(T), part: Fraction) -> Type
        let type_binder = b.erased("T", sort);
        let first = b.var(0);
        let ptr_head = b.global(ptr);
        let ptr_of = b.app(ptr_head, &[first]);
        let ptr_binder = b.erased("ptr", ptr_of);
        let second = b.var(1);
        let state_head = b.type_con(cell_state);
        let state_of = b.app(state_head, &[second]);
        let state_binder = b.erased("state", state_of);
        let part_binder = b.erased("part", fraction_term);
        let owned = b.sort_of(SortClass::One);
        let perm_ty = b.pi(&[type_binder, ptr_binder, state_binder, part_binder], owned);
        let cell_perm = b.declare_global(
            "CellPerm",
            perm_ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        // Node = type Node { node(* item: u64, * next: u64); }
        let node = b.declare_type("Node", &[], &[]);
        let item = b.binder(Mark::Many, "item", number);
        let next = b.binder(Mark::Many, "next", number);
        let node_ctor = b.declare_ctor(node, "node", &[item, next], &[]);

        // Tagged = type Tagged { tagged(* value: u64, tag: u64); }
        let tagged = b.declare_type("Tagged", &[], &[]);
        let value = b.binder(Mark::Many, "value", number);
        let tag = b.erased("tag", number);
        let tagged_ctor = b.declare_ctor(tagged, "tagged", &[value, tag], &[]);

        // Padded = type Padded { padded(* first: u64, * gap: Unit, * second: u64); }
        let padded = b.declare_type("Padded", &[], &[]);
        let first_field = b.binder(Mark::Many, "first", number);
        let gap = b.binder(Mark::Many, "gap", unit_term);
        let second_field = b.binder(Mark::Many, "second", number);
        let padded_ctor = b.declare_ctor(padded, "padded", &[first_field, gap, second_field], &[]);

        // Held = type Held { held(* value: u64, * nothing: Unit); }
        let held = b.declare_type("Held", &[], &[]);
        let value = b.binder(Mark::Many, "value", number);
        let nothing = b.binder(Mark::Many, "nothing", unit_term);
        let _ = b.declare_ctor(held, "held", &[value, nothing], &[]);

        // Boxed(n: u64) = type { boxed(* value: u64); }, which has a size.
        let boxed_param = b.erased("n", number);
        let boxed = b.declare_type("Boxed", &[boxed_param], &[]);
        let value = b.binder(Mark::Many, "value", number);
        let _ = b.declare_ctor(boxed, "boxed", &[value], &[]);

        // Sized = type Sized { sized(* len: u64, * rest: Boxed(len)); }
        let sized = b.declare_type("Sized", &[], &[]);
        let len = b.binder(Mark::Many, "len", number);
        let earlier = b.var(0);
        let boxed_head = b.type_con(boxed);
        let boxed_of = b.app(boxed_head, &[earlier]);
        let rest = b.binder(Mark::Many, "rest", boxed_of);
        let _ = b.declare_ctor(sized, "sized", &[len, rest], &[]);

        // Proof(n: u64) = type { done; }, which has no size whatever `n` is.
        let proof_param = b.erased("n", number);
        let proof = b.declare_type("Proof", &[proof_param], &[]);
        let _ = b.declare_ctor(proof, "done", &[], &[]);

        // Counted = type Counted { counted(* len: u64, * ok: Proof(len)); }
        let counted = b.declare_type("Counted", &[], &[]);
        let len = b.binder(Mark::Many, "len", number);
        let earlier = b.var(0);
        let proof_head = b.type_con(proof);
        let proof_of = b.app(proof_head, &[earlier]);
        let ok = b.binder(Mark::Many, "ok", proof_of);
        let counted_ctor = b.declare_ctor(counted, "counted", &[len, ok], &[]);

        // The checker knows a record in memory by these names (`lang.md`
        // 2.10), and the state of a cell by the two constructors of
        // `CellState`.
        let builtins = b.signature.builtins_mut();
        builtins.ptr = Some(ptr);
        // `u64` has a size because the backend lays it out (`lang.md` 3.3).
        builtins.u64_type = Some(number_global);
        builtins.cell_perm = Some(cell_perm);
        builtins.cell_state = Some(cell_state);
        builtins.uninit = Some(uninit);
        builtins.init = Some(init);

        Setup {
            b,
            number,
            ptr,
            cell_perm,
            uninit,
            init,
            whole,
            half,
            node,
            node_ctor,
            tagged,
            tagged_ctor,
            padded,
            padded_ctor,
            unit: unit_term,
            held,
            sized,
            counted,
            counted_ctor,
            proof,
        }
    }

    /// `Proof(n)`, a type with no size.
    fn proof_of(&mut self, n: TermId) -> TermId {
        let head = self.b.type_con(self.proof);
        self.b.app(head, &[n])
    }

    /// `counted(len, ok)`.
    fn counted_value(&mut self, len: TermId, ok: TermId) -> TermId {
        let head = self.b.ctor(self.counted_ctor);
        self.b.app(head, &[len, ok])
    }

    /// `Ptr(T)`.
    fn address(&mut self, ty: TermId) -> TermId {
        let head = self.b.global(self.ptr);
        self.b.app(head, &[ty])
    }

    /// `CellPerm(T, ptr, state, part)`.
    fn permission(&mut self, ty: TermId, ptr: TermId, state: TermId, part: TermId) -> TermId {
        let head = self.b.global(self.cell_perm);
        self.b.app(head, &[ty, ptr, state, part])
    }

    /// `init(value)` at a type.
    fn init_of(&mut self, ty: TermId, value: TermId) -> TermId {
        let head = self.b.ctor(self.init);
        self.b.app(head, &[ty, value])
    }

    /// `uninit` at a type.
    fn uninit_of(&mut self, ty: TermId) -> TermId {
        let head = self.b.ctor(self.uninit);
        self.b.app(head, &[ty])
    }

    /// `whole`, which takes no argument at all.
    fn whole(&mut self) -> TermId {
        self.b.ctor(self.whole)
    }

    /// `half(whole)`.
    fn half(&mut self) -> TermId {
        let head = self.b.ctor(self.half);
        let whole = self.whole();
        self.b.app(head, &[whole])
    }

    /// `node(item, next)`.
    fn node_value(&mut self, item: TermId, next: TermId) -> TermId {
        let head = self.b.ctor(self.node_ctor);
        self.b.app(head, &[item, next])
    }

    /// `tagged(value, tag)`.
    fn tagged_value(&mut self, value: TermId, tag: TermId) -> TermId {
        let head = self.b.ctor(self.tagged_ctor);
        self.b.app(head, &[value, tag])
    }

    /// `padded(first, gap, second)`.
    fn padded_value(&mut self, first: TermId, gap: TermId, second: TermId) -> TermId {
        let head = self.b.ctor(self.padded_ctor);
        self.b.app(head, &[first, gap, second])
    }

    /// The type former applied to nothing, which is the record a cell holds.
    fn record(&mut self, type_con: TypeConId) -> TermId {
        self.b.type_con(type_con)
    }
}

/// One binder of the scope a test types its term in.
struct Local {
    name: &'static str,
    ty: TermId,
    mark: Mark,
}

fn bound(name: &'static str, ty: TermId, mark: Mark) -> Local {
    Local { name, ty, mark }
}

/// The fixture settled: a context, the level graph, and a scope of binders.
struct Run {
    b: Builder,
    cx: Cx,
    levels: LevelGraph,
    locals: Locals,
    scope: Vec<Name>,
}

impl Run {
    /// The fixture with those binders in scope, each type read under the ones
    /// before it.
    fn of(mut setup: Setup, locals: &[Local]) -> Run {
        let names: Vec<Name> = locals
            .iter()
            .map(|local| setup.b.name(local.name))
            .collect();
        let levels = setup.b.level_graph();
        let mut b = setup.b;
        let cx = b.take_cx();
        let mut scope = Locals::new();
        for local in locals {
            let env = scope.env().clone();
            let ty = ok(eval(&cx, &env, local.ty));
            scope.push_bound(ty);
        }
        Run {
            b,
            cx,
            levels,
            locals: scope,
            scope: names,
        }
    }

    /// The type of a term, as the surface would write it.
    fn type_of(&mut self, term: TermId) -> Result<String, CoreError> {
        let value = type_of(&mut self.cx, &mut self.levels, &mut self.locals, term)?;
        Ok(self.show(&value))
    }

    /// A value, as the surface would write it, with the parameters of a
    /// constructor shown so that the state of a cell reads in full.
    fn show(&mut self, value: &Value) -> String {
        let depth = self.locals.depth();
        let term = ok(quote(&mut self.cx, depth, value, QuoteMode::Folded));
        self.print(term)
    }

    /// A term, as the surface would write it.
    fn print(&self, term: TermId) -> String {
        print_open_term(
            self.cx.store(),
            self.cx.signature(),
            &|name| self.b.text(name),
            &self.scope,
            term,
            PrintOptions::default(),
        )
    }

    /// The value of a term in the scope of the run.
    fn eval(&self, term: TermId) -> Value {
        let env = self.locals.env().clone();
        ok(eval(&self.cx, &env, term))
    }

    /// Whether two values are the same.
    fn same(&mut self, left: &Value, right: &Value) -> bool {
        let at = ConvAt {
            depth: self.locals.depth(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let answer = ok(convert(
            &mut self.cx,
            &mut self.levels,
            at,
            left,
            right,
            &mut NoSolving,
        ));
        matches!(answer, Conv::Equal)
    }
}

/// The answer, or a test that fails saying what the core said.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A `Join` over the permissions of the fields with those numbers.
fn join(
    b: &mut Builder,
    record: TermId,
    ptr: TermId,
    state: TermId,
    perms: &[(u32, TermId)],
) -> TermId {
    let terms: Vec<TermId> = perms.iter().map(|(_, term)| *term).collect();
    let numbers: Vec<u32> = perms.iter().map(|(number, _)| *number).collect();
    let perms = b.store.add_terms(&terms);
    let cells = b.store.add_numbers(&numbers);
    let id = b.store.add_join(JoinData {
        record,
        ptr,
        state,
        perms,
        cells,
    });
    b.add(Term::Join(id))
}

// ---- a path on an address ---------------------------------------------------

#[test]
fn a_field_of_an_address_is_the_address_of_that_field() {
    let mut s = Setup::new();
    let node = s.record(s.node);
    let address = s.address(node);
    let base = s.b.var(0);
    let field = s.b.proj(base, 0, "item");
    let mut run = Run::of(s, &[bound("p", address, Mark::Many)]);
    assert_eq!(ok(run.type_of(field)), "Ptr(u64)");
}

#[test]
fn an_erased_field_of_an_address_has_no_path() {
    let mut s = Setup::new();
    let tagged = s.record(s.tagged);
    let address = s.address(tagged);
    let base = s.b.var(0);
    let field = s.b.proj(base, 1, "tag");
    let mut run = Run::of(s, &[bound("p", address, Mark::Many)]);
    assert_eq!(run.type_of(field), Err(CoreError::Malformed));
}

#[test]
fn a_field_with_no_size_has_no_path() {
    let mut s = Setup::new();
    let held = s.record(s.held);
    let address = s.address(held);
    let base = s.b.var(0);
    let field = s.b.proj(base, 1, "nothing");
    let first = s.b.proj(base, 0, "value");
    let mut run = Run::of(s, &[bound("p", address, Mark::Many)]);
    assert_eq!(run.type_of(field), Err(CoreError::Malformed));
    // The field before it occupies a cell and is reached.
    assert_eq!(ok(run.type_of(first)), "Ptr(u64)");
}

#[test]
fn a_field_whose_type_mentions_an_earlier_field_has_no_path() {
    let mut s = Setup::new();
    let sized = s.record(s.sized);
    let address = s.address(sized);
    let base = s.b.var(0);
    let field = s.b.proj(base, 1, "rest");
    let mut run = Run::of(s, &[bound("p", address, Mark::Many)]);
    assert_eq!(run.type_of(field), Err(CoreError::Malformed));
}

// ---- a path on a permission -------------------------------------------------

/// A scope of an address, two numbers and a permission over the cell at that
/// address, in the state the caller gives. The type of the permission stands
/// under the three binders before it.
fn over_a_cell(s: &mut Setup, state: State) -> (TermId, Vec<Local>) {
    let node = s.record(s.node);
    let address = s.address(node);
    let pointer = s.b.var(2);
    let first = s.b.var(1);
    let second = s.b.var(0);
    let stored = s.node_value(first, second);
    let state = match state {
        State::Init => s.init_of(node, stored),
        State::Empty => s.uninit_of(node),
    };
    let whole = s.whole();
    let perm = s.permission(node, pointer, state, whole);
    let number = s.number;
    (
        perm,
        vec![
            bound("p", address, Mark::Many),
            bound("a", number, Mark::Many),
            bound("b", number, Mark::Many),
        ],
    )
}

/// What the cell of a test holds.
enum State {
    Init,
    Empty,
}

#[test]
fn a_field_of_a_permission_over_a_written_cell_holds_that_field() {
    let mut s = Setup::new();
    let (perm, mut locals) = over_a_cell(&mut s, State::Init);
    locals.push(bound("perm", perm, Mark::One));
    let base = s.b.var(0);
    let field = s.b.proj(base, 0, "item");
    let mut run = Run::of(s, &locals);
    assert_eq!(
        ok(run.type_of(field)),
        "CellPerm(u64, p.item, init(a), whole)"
    );
}

#[test]
fn a_field_of_a_permission_over_an_empty_cell_is_empty_too() {
    let mut s = Setup::new();
    let (perm, mut locals) = over_a_cell(&mut s, State::Empty);
    locals.push(bound("perm", perm, Mark::One));
    let base = s.b.var(0);
    let field = s.b.proj(base, 1, "next");
    let mut run = Run::of(s, &locals);
    assert_eq!(
        ok(run.type_of(field)),
        "CellPerm(u64, p.next, uninit, whole)"
    );
}

// ---- the permissions joined again -------------------------------------------

/// The scope every `Join` test stands in: an address, two numbers, and one
/// permission over each field, in the states the caller gives.
struct Cell {
    /// The type of the record in the cell.
    record: TermId,
    /// The address of the cell.
    ptr: TermId,
    /// The state the cell was in when the fields were taken apart.
    state: TermId,
    locals: Vec<Local>,
}

/// The state and the part of one field's permission.
struct Field {
    empty: bool,
    /// The value the field holds, when it holds one.
    value: u32,
    /// The address the permission is over, by the number of the field.
    over: u32,
    half: bool,
    /// True when the cell the permission speaks of holds another type than
    /// the field of the record does.
    wrong: bool,
}

fn field(value: u32) -> Field {
    Field {
        empty: false,
        value,
        over: value,
        half: false,
        wrong: false,
    }
}

fn empty(over: u32) -> Field {
    Field {
        empty: true,
        value: over,
        over,
        half: false,
        wrong: false,
    }
}

/// An empty permission over a cell of the record type, where the field it
/// stands for holds a number.
fn empty_of_another_type(over: u32) -> Field {
    Field {
        wrong: true,
        ..empty(over)
    }
}

/// A cell of a `Node` with one permission for each field.
///
/// The scope is `p`, `a`, `b` and one permission for each field, so a term of
/// the whole scope counts back from the last of them, and the type of each
/// permission counts back from the binders before it.
fn opened(s: &mut Setup, fields: &[Field]) -> Cell {
    let node = s.record(s.node);
    let address = s.address(node);
    let number = s.number;
    // The address is only read in types here, so it is written `0`: a `Ptr`
    // is of class `1` (`lang.md` 2.10).
    let mut locals = vec![
        bound("p", address, Mark::Erased),
        bound("a", number, Mark::Many),
        bound("b", number, Mark::Many),
    ];
    let names = ["perm_item", "perm_next"];
    for (at, held) in fields.iter().enumerate() {
        // The type of this permission stands under the three binders and the
        // permissions before it.
        let under = 3 + at;
        let pointer = s.b.var(back(under, 0));
        let over = s.b.proj(pointer, held.over, field_name(held.over));
        let value = s.b.var(back(under, 1 + held.value as usize));
        let cell_holds = match held.wrong {
            true => node,
            false => number,
        };
        let state = match held.empty {
            true => s.uninit_of(cell_holds),
            false => s.init_of(cell_holds, value),
        };
        let part = match held.half {
            true => s.half(),
            false => s.whole(),
        };
        let perm = s.permission(cell_holds, over, state, part);
        locals.push(bound(names[at.min(1)], perm, Mark::One));
    }
    // The `Join` itself stands under every binder of the scope.
    let under = 3 + fields.len();
    let pointer = s.b.var(back(under, 0));
    let first = s.b.var(back(under, 1));
    let second = s.b.var(back(under, 2));
    let stored = s.node_value(first, second);
    let state = s.init_of(node, stored);
    Cell {
        record: node,
        ptr: pointer,
        state,
        locals,
    }
}

/// The index of the binder at a level, in a scope of that many binders.
fn back(under: usize, level: usize) -> u32 {
    u32::try_from(under.saturating_sub(1).saturating_sub(level)).unwrap_or(0)
}

/// The name of a field of `Node` by its number.
fn field_name(number: u32) -> &'static str {
    match number {
        0 => "item",
        _ => "next",
    }
}

/// The type of the `Join` of the permissions in scope, or what the core said.
fn joined(mut s: Setup, cell: Cell, perms: &[(u32, u32)]) -> Result<String, CoreError> {
    let terms: Vec<(u32, TermId)> = perms
        .iter()
        .map(|(number, back)| (*number, s.b.var(*back)))
        .collect();
    let record = cell.record;
    let ptr = cell.ptr;
    let state = cell.state;
    let term = join(&mut s.b, record, ptr, state, &terms);
    let mut run = Run::of(s, &cell.locals);
    run.type_of(term)
}

#[test]
fn two_fields_that_hold_a_value_make_the_cell_hold_the_record_again() {
    let mut s = Setup::new();
    let cell = opened(&mut s, &[field(0), field(1)]);
    assert_eq!(
        ok(joined(s, cell, &[(0, 1), (1, 0)])),
        "CellPerm(Node, p, init(node(a, b)), whole)"
    );
}

#[test]
fn two_fields_that_were_emptied_make_the_cell_empty() {
    let mut s = Setup::new();
    let cell = opened(&mut s, &[empty(0), empty(1)]);
    assert_eq!(
        ok(joined(s, cell, &[(0, 1), (1, 0)])),
        "CellPerm(Node, p, uninit, whole)"
    );
}

#[test]
fn one_field_emptied_and_one_left_is_no_permission_at_all() {
    let mut s = Setup::new();
    let cell = opened(&mut s, &[empty(0), field(1)]);
    assert_eq!(
        joined(s, cell, &[(0, 1), (1, 0)]),
        Err(CoreError::Malformed)
    );
}

#[test]
fn two_fields_at_two_parts_are_no_permission_at_all() {
    let mut s = Setup::new();
    let mut half = field(1);
    half.half = true;
    let cell = opened(&mut s, &[field(0), half]);
    assert_eq!(
        joined(s, cell, &[(0, 1), (1, 0)]),
        Err(CoreError::Malformed)
    );
}

#[test]
fn two_empty_fields_over_cells_of_the_wrong_type_are_no_permission_at_all() {
    // `perm.field` is a permission over a cell of that field's declared type
    // (`lang.md` 2.10). These two stand over cells of the whole record, which
    // is no field of it, and an empty cell says no more about what it holds
    // than a written one does.
    let mut s = Setup::new();
    let cell = opened(
        &mut s,
        &[empty_of_another_type(0), empty_of_another_type(1)],
    );
    assert_eq!(
        joined(s, cell, &[(0, 1), (1, 0)]),
        Err(CoreError::Malformed)
    );
}

#[test]
fn a_permission_over_another_field_is_no_permission_over_this_one() {
    let mut s = Setup::new();
    // The second permission is over the first field of the record, so it is
    // not the permission over the field it stands for.
    let mut wrong = field(1);
    wrong.over = 0;
    let cell = opened(&mut s, &[field(0), wrong]);
    assert_eq!(
        joined(s, cell, &[(0, 1), (1, 0)]),
        Err(CoreError::Malformed)
    );
}

#[test]
fn a_field_of_a_joined_permission_is_the_permission_it_was_made_from() {
    let mut s = Setup::new();
    let cell = opened(&mut s, &[field(0), field(1)]);
    let first = s.b.var(1);
    let second = s.b.var(0);
    let term = join(
        &mut s.b,
        cell.record,
        cell.ptr,
        cell.state,
        &[(0, first), (1, second)],
    );
    let base = s.b.var(0);
    let _ = base;
    let mut run = Run::of(s, &cell.locals);
    let value = run.eval(term);
    let held = ok(project(&run.cx, value.clone(), 1, Name(0)));
    let wanted = Value::var(Lvl(4));
    assert!(run.same(&held, &wanted), "{}", run.show(&held));
    // A field that occupies no cell of its own is no field of the whole.
    assert_eq!(
        project(&run.cx, value, 7, Name(0)).err(),
        Some(CoreError::Malformed)
    );
}

#[test]
fn a_joined_permission_is_written_back_as_it_stands() {
    let mut s = Setup::new();
    let cell = opened(&mut s, &[field(0), field(1)]);
    let first = s.b.var(1);
    let second = s.b.var(0);
    let term = join(
        &mut s.b,
        cell.record,
        cell.ptr,
        cell.state,
        &[(0, first), (1, second)],
    );
    let mut run = Run::of(s, &cell.locals);
    let value = run.eval(term);
    let depth = run.locals.depth();
    let written = ok(quote(&mut run.cx, depth, &value, QuoteMode::Folded));
    assert_eq!(run.print(written), "join(perm_item, perm_next)");
}

// ---- when two joined permissions are the same one ---------------------------

#[test]
fn two_permissions_that_differ_in_a_field_with_no_cell_are_not_the_same() {
    // `tag` is erased, so no permission stands over it and the state the cell
    // was opened in is what says what it holds (`lang.md` 2.10). Two joins
    // that hold another `tag` are permissions over another record, which is
    // where a proof about the stored value lives.
    let mut s = Setup::new();
    let record = s.record(s.tagged);
    let address = s.address(record);
    let number = s.number;
    // The permission over `value`, the one field with a cell, stands under
    // the three binders before it.
    let pointer = s.b.var(back(3, 0));
    let over = s.b.proj(pointer, 0, "value");
    let held = s.b.var(back(3, 1));
    let state = s.init_of(number, held);
    let whole = s.whole();
    let perm = s.permission(number, over, state, whole);
    let locals = vec![
        bound("p", address, Mark::Many),
        bound("a", number, Mark::Many),
        bound("b", number, Mark::Many),
        bound("perm_value", perm, Mark::One),
    ];
    // The `Join` stands under every binder of the scope.
    let pointer = s.b.var(back(4, 0));
    let held = s.b.var(back(4, 1));
    let other_tag = s.b.var(back(4, 2));
    let one = s.tagged_value(held, held);
    let other = s.tagged_value(held, other_tag);
    let one_state = s.init_of(record, one);
    let other_state = s.init_of(record, other);
    let over_value = s.b.var(back(4, 3));
    let left = join(&mut s.b, record, pointer, one_state, &[(0, over_value)]);
    let again = join(&mut s.b, record, pointer, one_state, &[(0, over_value)]);
    let right = join(&mut s.b, record, pointer, other_state, &[(0, over_value)]);
    let mut run = Run::of(s, &locals);
    let left = run.eval(left);
    let again = run.eval(again);
    let right = run.eval(right);
    assert!(run.same(&left, &again), "{}", run.show(&left));
    assert!(!run.same(&left, &right), "{}", run.show(&right));
}

// ---- what the usage pass counts ---------------------------------------------

/// The body of one definition: a function of the scope of the cell whose body
/// is the term, with the marks the locals carry.
fn errors_of(mut s: Setup, cell: Cell, body: TermId) -> Vec<UsageError> {
    let binders: Vec<lus_core::term::Binder> = cell
        .locals
        .iter()
        .map(|local| {
            let ty = local.ty;
            s.b.binder(local.mark, local.name, ty)
        })
        .collect();
    let body = s.b.lam(&binders, body);
    let levels = s.b.level_graph();
    let mut b = s.b;
    let mut cx = b.take_cx();
    let mut levels = levels;
    let mut info = CheckInfo::default();
    match check_body(&mut cx, &mut levels, &mut info, body) {
        Ok(errors) => errors,
        Err(error) => panic!("the core said: {error}"),
    }
}

#[test]
fn a_join_uses_the_permission_over_each_field_once() {
    let mut s = Setup::new();
    let cell = opened(&mut s, &[field(0), field(1)]);
    let first = s.b.var(1);
    let second = s.b.var(0);
    let term = join(
        &mut s.b,
        cell.record,
        cell.ptr,
        cell.state,
        &[(0, first), (1, second)],
    );
    assert!(errors_of(s, cell, term).is_empty());
}

#[test]
fn a_join_that_names_one_permission_twice_uses_it_twice() {
    let mut s = Setup::new();
    let cell = opened(&mut s, &[field(0), field(1)]);
    let first = s.b.var(1);
    let again = s.b.var(1);
    let term = join(
        &mut s.b,
        cell.record,
        cell.ptr,
        cell.state,
        &[(0, first), (1, again)],
    );
    // Two errors: the permission the `Join` names twice is used twice, and
    // the one it names not at all is used no times.
    let found = errors_of(s, cell, term);
    assert_eq!(found.len(), 2, "{found:#?}");
}

/// The scope of a whole `Padded` in a cell: the address, the two numbers the
/// cell holds, the `gap` between them and the permission over the record.
///
/// `gap` occupies no cell, so the permission is its two fields `first` and
/// `second` and nothing else (`lang.md` 2.10).
fn over_a_padded(s: &mut Setup) -> Cell {
    let record = s.record(s.padded);
    let address = s.address(record);
    let number = s.number;
    let unit = s.unit;
    // The type of the permission stands under the four binders before it.
    let pointer = s.b.var(back(4, 0));
    let first = s.b.var(back(4, 1));
    let gap = s.b.var(back(4, 2));
    let second = s.b.var(back(4, 3));
    let stored = s.padded_value(first, gap, second);
    let state = s.init_of(record, stored);
    let whole = s.whole();
    let perm = s.permission(record, pointer, state, whole);
    // The `Join` stands under every binder of the scope.
    let pointer = s.b.var(back(5, 0));
    let first = s.b.var(back(5, 1));
    let gap = s.b.var(back(5, 2));
    let second = s.b.var(back(5, 3));
    let stored = s.padded_value(first, gap, second);
    let state = s.init_of(record, stored);
    // The address is only read in types here, so it is written `0`.
    let locals = vec![
        bound("p", address, Mark::Erased),
        bound("a", number, Mark::Many),
        bound("gap", unit, Mark::Many),
        bound("b", number, Mark::Many),
        bound("perm", perm, Mark::One),
    ];
    Cell {
        record,
        ptr: pointer,
        state,
        locals,
    }
}

/// `perm.field`, where `perm` is the last binder of [`over_a_padded`].
fn padded_field(s: &mut Setup, number: u32, name: &'static str) -> TermId {
    let base = s.b.var(back(5, 4));
    s.b.proj(base, number, name)
}

#[test]
fn a_field_with_no_cell_is_asked_for_no_use_of_a_permission() {
    // `gap` occupies no cell: it is part of the stored value and has no path
    // in memory (`lang.md` 2.10), so nothing of it is there to be used and
    // the two fields that do have a cell are the whole of the permission.
    let mut s = Setup::new();
    let cell = over_a_padded(&mut s);
    let first = padded_field(&mut s, 0, "first");
    let second = padded_field(&mut s, 2, "second");
    let term = join(
        &mut s.b,
        cell.record,
        cell.ptr,
        cell.state,
        &[(0, first), (2, second)],
    );
    let found = errors_of(s, cell, term);
    assert!(found.is_empty(), "{found:#?}");
}

#[test]
fn a_field_with_a_cell_beside_one_with_none_is_still_counted() {
    // The same permission with `first` named twice and `second` not at all:
    // two errors, and neither of them is about `gap`.
    let mut s = Setup::new();
    let cell = over_a_padded(&mut s);
    let first = padded_field(&mut s, 0, "first");
    let again = padded_field(&mut s, 0, "first");
    let term = join(
        &mut s.b,
        cell.record,
        cell.ptr,
        cell.state,
        &[(0, first), (2, again)],
    );
    let found = errors_of(s, cell, term);
    assert_eq!(found.len(), 2, "{found:#?}");
}

// ---- the rule the elaborator asks for ---------------------------------------

#[test]
fn the_permissions_of_a_record_with_no_cell_make_no_permission() {
    let mut s = Setup::new();
    let node = s.record(s.node);
    let pointer = s.b.var(0);
    let stored = {
        let first = s.b.var(1);
        let second = s.b.var(0);
        s.node_value(first, second)
    };
    let state = s.init_of(node, stored);
    let address = s.address(node);
    let number = s.number;
    let locals = vec![
        bound("p", address, Mark::Many),
        bound("a", number, Mark::Many),
        bound("b", number, Mark::Many),
    ];
    let mut run = Run::of(s, &locals);
    let record = run.eval(node);
    let ptr = run.eval(pointer);
    let state = run.eval(state);
    let opened = Opened { record, ptr, state };
    let depth = run.locals.depth();
    let made = whole_of(&mut run.cx, &mut run.levels, depth, &opened, &[], 0);
    assert_eq!(made.err(), Some(CoreError::Malformed));
}

#[test]
fn a_join_of_a_record_that_is_no_record_is_no_permission() {
    let mut s = Setup::new();
    let number = s.number;
    let pointer = s.b.var(0);
    let address = s.address(number);
    let state = s.uninit_of(number);
    let locals = vec![bound("p", address, Mark::Many)];
    let mut run = Run::of(s, &locals);
    let record = run.eval(number);
    let ptr = run.eval(pointer);
    let state = run.eval(state);
    let opened = Opened { record, ptr, state };
    let depth = run.locals.depth();
    let perm = Value::var(Lvl(0));
    let made = whole_of(
        &mut run.cx,
        &mut run.levels,
        depth,
        &opened,
        &[(0, perm)],
        0,
    );
    assert_eq!(made.err(), Some(CoreError::Malformed));
}

#[test]
fn what_a_mixture_of_states_is_read_as() {
    let mut s = Setup::new();
    let cell = opened(&mut s, &[empty(0), field(1)]);
    let record = cell.record;
    let ptr = cell.ptr;
    let state = cell.state;
    let mut run = Run::of(s, &cell.locals);
    let record = run.eval(record);
    let ptr = run.eval(ptr);
    let state = run.eval(state);
    let opened = Opened { record, ptr, state };
    // The type of each permission, as the scope holds it.
    let perms: Vec<(u32, Value)> = (0..2)
        .filter_map(|at| {
            let ty = run.locals.ty(Lvl(3 + at))?.clone();
            Some((at, ty))
        })
        .collect();
    let depth = run.locals.depth();
    let made = ok(whole_of(
        &mut run.cx,
        &mut run.levels,
        depth,
        &opened,
        &perms,
        0,
    ));
    let Whole::Mixed(states) = made else {
        panic!("the fields disagree, so the permission is no whole");
    };
    let shown: Vec<String> = states.iter().map(|(_, state)| run.show(state)).collect();
    assert_eq!(shown, vec!["uninit".to_string(), "init(b)".to_string()]);
}

// ---- a record whose fields do not all occupy a cell --------------------------

/// The scope of a `Counted` in a cell: the address, two numbers, the proof
/// the record holds and one permission over `len`.
///
/// The permission holds the number the caller names, so that a test can put
/// back what was there or put back something else.
fn over_a_counted(s: &mut Setup, held: u32) -> Cell {
    let record = s.record(s.counted);
    let address = s.address(record);
    let number = s.number;
    // `ok` stands at `Proof(a)`, under the address and the two numbers.
    let first = s.b.var(back(3, 1));
    let proof = s.proof_of(first);
    // The permission over `len` stands under the four binders before it.
    let pointer = s.b.var(back(4, 0));
    let over = s.b.proj(pointer, 0, "len");
    let value = s.b.var(back(4, 1 + held as usize));
    let state = s.init_of(number, value);
    let whole = s.whole();
    let perm = s.permission(number, over, state, whole);
    // The `Join` stands under every binder of the scope.
    let pointer = s.b.var(back(5, 0));
    let first = s.b.var(back(5, 1));
    let ok = s.b.var(back(5, 3));
    let stored = s.counted_value(first, ok);
    let state = s.init_of(record, stored);
    let locals = vec![
        bound("p", address, Mark::Many),
        bound("a", number, Mark::Many),
        bound("b", number, Mark::Many),
        bound("ok", proof, Mark::Many),
        bound("perm_len", perm, Mark::One),
    ];
    Cell {
        record,
        ptr: pointer,
        state,
        locals,
    }
}

#[test]
fn a_field_with_no_size_is_no_part_of_the_whole_permission() {
    // `ok` has no size and its type mentions `len`, so it occupies no cell:
    // the permission over the record is the permission over `len` alone, and
    // the value the cell holds keeps the `ok` it held (`lang.md` 2.10).
    let mut s = Setup::new();
    let cell = over_a_counted(&mut s, 0);
    assert_eq!(
        ok(joined(s, cell, &[(0, 0)])),
        "CellPerm(Counted, p, init(counted(a, ok)), whole)"
    );
}

#[test]
fn a_field_that_another_one_depends_on_puts_the_record_back_wrong() {
    // The permission over `len` holds another number now, and the `ok` the
    // cell held no longer fits it (`lang.md` 2.10).
    let mut s = Setup::new();
    let cell = over_a_counted(&mut s, 1);
    assert_eq!(joined(s, cell, &[(0, 0)]), Err(CoreError::Malformed));
}

#[test]
fn a_field_with_no_cell_is_reached_by_no_path() {
    let mut s = Setup::new();
    let record = s.record(s.counted);
    let address = s.address(record);
    let base = s.b.var(0);
    let len = s.b.proj(base, 0, "len");
    let proof = s.b.proj(base, 1, "ok");
    let mut run = Run::of(s, &[bound("p", address, Mark::Many)]);
    assert_eq!(ok(run.type_of(len)), "Ptr(u64)");
    assert_eq!(run.type_of(proof), Err(CoreError::Malformed));
}
