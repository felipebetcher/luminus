//! Cells, places and the twin map: what the memory terms evaluate and convert
//! to, how a twin is found, when two layouts are one, and what has a size
//! (`lang.md` 2.10, 3.3, 4.6).

#[allow(dead_code)]
#[path = "refuse/fixture.rs"]
mod fixture;

use std::rc::Rc;

use fixture::Fx;
use lus_core::ids::{Class, CtorId, GlobalId, Lvl, Mark, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{LendKind, SortClass};
use lus_kernel::cells::same_layout;
use lus_kernel::conv::conv;
use lus_kernel::eval::eval;
use lus_kernel::size::no_size;
use lus_kernel::typing::{Context, Local};
use lus_kernel::value::{Env, MemoryHead, PlaceValue, Value, ValueKind};
use lus_kernel::{Kernel, Refusal};

/// The fixture and the declarations of `memory.lus` and the prelude that the
/// memory terms are read against.
struct World {
    fx: Fx,
    nil: CtorId,
    cons: CtorId,
    init: CtorId,
    uninit: CtorId,
    replicate: GlobalId,
    str_ty: GlobalId,
}

impl World {
    fn new() -> World {
        let mut fx = Fx::new();
        // Place, Str and Not are declared formers the kernel knows by name.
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
        let head = fx.b.binder(Mark::Many, "head", head_ty);
        let list_head = fx.b.type_con(list);
        let elem = fx.var(1);
        let tail_ty = fx.b.app(list_head, &[elem]);
        let tail = fx.b.binder(Mark::Many, "tail", tail_ty);
        let cons = fx.b.declare_ctor(list, "Cons", &[head, tail], &[]);

        // replicate: function (T: Type, count: Nat, item: T) -> List(T)
        let sort = fx.sort();
        let t = fx.b.implicit(Mark::Erased, "T", sort);
        let nat = fx.nat_ty();
        let count = fx.b.binder(Mark::Many, "count", nat);
        let item_ty = fx.var(1);
        let item = fx.b.binder(Mark::Many, "item", item_ty);
        let list_head = fx.b.type_con(list);
        let elem = fx.var(2);
        let result = fx.b.app(list_head, &[elem]);
        let replicate_ty = fx.b.pi(&[t, count, item], result);
        let replicate = fx.declare("replicate", replicate_ty, None, GlobalKind::Extern, false);

        let builtins = fx.b.signature.builtins_mut();
        builtins.place = Some(place);
        builtins.str_type = Some(str_ty);
        builtins.not = Some(not);
        builtins.list = Some(list);
        builtins.nil = Some(nil);
        builtins.cons = Some(cons);
        builtins.replicate = Some(replicate);
        let (Some(init), Some(uninit)) = (builtins.init, builtins.uninit) else {
            panic!("the fixture has Content");
        };
        let content = match fx.b.signature.ctor(init) {
            Some(decl) => decl.type_con,
            None => panic!("the fixture has .Init"),
        };
        fx.b.signature.builtins_mut().content = Some(content);
        World {
            fx,
            nil,
            cons,
            init,
            uninit,
            replicate,
            str_ty,
        }
    }

    /// `.Init(value)` at `Content(elem)`.
    fn init_of(&mut self, elem: TermId, value: TermId) -> TermId {
        self.fx.ctor_app(self.init, &[elem, value])
    }

    /// `.Uninit` at `Content(elem)`.
    fn uninit_of(&mut self, elem: TermId) -> TermId {
        self.fx.ctor_app(self.uninit, &[elem])
    }

    /// `Array(elem, len)`.
    fn array_of(&mut self, elem: TermId, len: TermId) -> TermId {
        self.fx.b.array(elem, len)
    }

    /// `Nat` and `u64` for terms that are types.
    fn word(&mut self) -> TermId {
        self.fx.u64_ty()
    }
}

/// Runs `body` with a kernel over the world.
fn with_kernel<T>(world: &World, body: impl FnOnce(&mut Kernel) -> Result<T, Refusal>) -> T {
    let info = world.fx.info();
    let mut kernel = Kernel::new(&world.fx.b.store, &world.fx.b.signature, &info);
    match body(&mut kernel) {
        Ok(done) => done,
        Err(refusal) => panic!("the kernel refused with {refusal:?}"),
    }
}

/// The value of a closed term.
fn value(world: &World, env: &Env, term: TermId) -> Value {
    with_kernel(world, |kernel| eval(kernel, env, term))
}

/// True when two closed terms are convertible under `env`.
fn same(world: &World, env: &Env, one: TermId, other: TermId) -> bool {
    with_kernel(world, |kernel| {
        let one = eval(kernel, env, one)?;
        let other = eval(kernel, env, other)?;
        conv(kernel, Lvl(env.len()), &one, &other)
    })
}

/// The place of the variable at level `lvl`, for a twin.
fn cell(lvl: u32) -> PlaceValue {
    PlaceValue::Cell(Lvl(lvl))
}

/// The cell a pointer in `place` points to.
fn deref(place: PlaceValue) -> PlaceValue {
    PlaceValue::Val(Rc::new(place))
}

fn index(place: PlaceValue, at: Value) -> PlaceValue {
    PlaceValue::Index(Rc::new(place), at)
}

fn number(n: u32) -> Value {
    Value::new(ValueKind::Nat(n.into()))
}

// ---- evaluation ------------------------------------------------------------------------

#[test]
fn a_list_is_its_constructors() {
    let mut w = World::new();
    let word = w.word();
    let (a, b) = (w.fx.u64_lit(1), w.fx.u64_lit(2));
    let items = w.fx.b.list(word, &[a, b]);
    let (a, b) = (w.fx.u64_lit(1), w.fx.u64_lit(2));
    let nil = w.fx.ctor_app(w.nil, &[word]);
    let tail = w.fx.ctor_app(w.cons, &[word, b, nil]);
    let by_hand = w.fx.ctor_app(w.cons, &[word, a, tail]);
    assert!(same(&w, &Env::new(), items, by_hand));
    let (a, other) = (w.fx.u64_lit(1), w.fx.u64_lit(3));
    let tail = w.fx.ctor_app(w.cons, &[word, other, nil]);
    let wrong = w.fx.ctor_app(w.cons, &[word, a, tail]);
    assert!(!same(&w, &Env::new(), items, wrong));
}

#[test]
fn a_repeat_is_replicate() {
    let mut w = World::new();
    let word = w.word();
    let (item, count) = (w.fx.u64_lit(7), w.fx.lit(3));
    let repeated = w.fx.b.repeat(word, item, count);
    let (item, count) = (w.fx.u64_lit(7), w.fx.lit(3));
    let called = w.fx.call(w.replicate, &[word, count, item]);
    assert!(same(&w, &Env::new(), repeated, called));
    let (item, count) = (w.fx.u64_lit(7), w.fx.lit(4));
    let other = w.fx.b.repeat(word, item, count);
    assert!(!same(&w, &Env::new(), repeated, other));
}

#[test]
fn a_place_is_compared_by_its_cell_and_never_by_what_it_holds() {
    let mut w = World::new();
    // Two variables that hold the same number are two cells.
    let env = Env::new().push(number(5)).push(number(5));
    let (first, second) = (w.fx.b.cell(1), w.fx.b.cell(0));
    let one = w.fx.b.lend(LendKind::Ref, first);
    let again = w.fx.b.lend(LendKind::Ref, first);
    let other = w.fx.b.lend(LendKind::Ref, second);
    assert!(same(&w, &env, one, again));
    assert!(!same(&w, &env, one, other));
    // The kind of the lend is part of it.
    let writer = w.fx.b.lend(LendKind::Mut, first);
    assert!(!same(&w, &env, one, writer));
}

#[test]
fn a_lend_type_names_its_cell_and_its_content() {
    let mut w = World::new();
    let env = Env::new().push(number(5)).push(number(5));
    let (word, first, second) = (w.word(), w.fx.b.cell(1), w.fx.b.cell(0));
    let reader = w.fx.b.ref_ty(word, first);
    let same_reader = w.fx.b.ref_ty(word, first);
    let elsewhere = w.fx.b.ref_ty(word, second);
    let writer = w.fx.b.mut_ty(word, first);
    let nat = w.fx.nat_ty();
    let of_nat = w.fx.b.ref_ty(nat, first);
    assert!(same(&w, &env, reader, same_reader));
    assert!(!same(&w, &env, reader, elsewhere));
    assert!(!same(&w, &env, reader, writer));
    assert!(!same(&w, &env, reader, of_nat));
}

#[test]
fn an_array_type_is_compared_by_its_element_and_its_length() {
    let mut w = World::new();
    let (word, three) = (w.word(), w.fx.lit(3));
    let array = w.array_of(word, three);
    let (word, three) = (w.word(), w.fx.lit(3));
    let same_array = w.array_of(word, three);
    let (word, four) = (w.word(), w.fx.lit(4));
    let longer = w.array_of(word, four);
    let (nat, three) = (w.fx.nat_ty(), w.fx.lit(3));
    let of_nat = w.array_of(nat, three);
    assert!(same(&w, &Env::new(), array, same_array));
    assert!(!same(&w, &Env::new(), array, longer));
    assert!(!same(&w, &Env::new(), array, of_nat));
}

// ---- the twin map -----------------------------------------------------------------------

#[test]
fn the_content_of_a_pointee_is_its_twin() {
    let mut w = World::new();
    // Under [p, twin]: `p.deref` is the twin.
    let env = Env::new()
        .push(number(0))
        .push_twin(number(9), deref(cell(0)));
    let pointer = w.fx.b.cell(1);
    let content = w.fx.b.val(pointer);
    let twin = w.fx.var(0);
    assert!(same(&w, &env, content, twin));
}

#[test]
fn the_content_of_a_pointee_with_no_twin_is_stuck() {
    let mut w = World::new();
    let env = Env::new().push(number(0));
    let pointer = w.fx.b.cell(0);
    let content = w.fx.b.val(pointer);
    let found = value(&w, &env, content);
    let ValueKind::Memory(MemoryHead::Val(_), spine) = found.kind() else {
        panic!("the content waits: {found:?}");
    };
    assert!(spine.is_empty());
    // Stuck on the same cell it is the same content; on another it is not.
    let same_cell = w.fx.b.val(pointer);
    assert!(same(&w, &env, content, same_cell));
    let env = Env::new().push(number(0)).push(number(0));
    let (first, second) = (w.fx.b.cell(1), w.fx.b.cell(0));
    let (one, other) = (w.fx.b.val(first), w.fx.b.val(second));
    assert!(!same(&w, &env, one, other));
}

#[test]
fn the_innermost_twin_is_the_content_now() {
    let mut w = World::new();
    let env = Env::new()
        .push(number(0))
        .push_twin(number(1), deref(cell(0)))
        .push_twin(number(2), deref(cell(0)));
    let pointer = w.fx.b.cell(2);
    let content = w.fx.b.val(pointer);
    let newest = w.fx.var(0);
    let older = w.fx.var(1);
    assert!(same(&w, &env, content, newest));
    assert!(!same(&w, &env, content, older));
}

#[test]
fn a_newer_twin_of_a_prefix_hides_an_older_twin_of_a_cell_under_it() {
    // The twin of `buf[1]` was made before the twin of the whole array: the
    // write to the whole array changed what the cell holds.
    let array = deref(cell(0));
    let cell_one = index(array.clone(), number(1));
    let env = Env::new()
        .push(number(0))
        .push_twin(number(11), cell_one.clone());
    assert!(env.twin(&cell_one).is_some());
    let env = env.push_twin(number(22), array.clone());
    assert!(env.twin(&cell_one).is_none());
    // The whole array's own twin is found.
    assert!(env.twin(&array).is_some());
}

#[test]
fn a_newer_twin_of_a_cell_under_a_place_hides_the_older_twin_of_the_place() {
    // The twin of the whole array is stale for cell 1 once cell 1 has a
    // newer twin of its own, so a lookup of the whole finds nothing.
    let array = deref(cell(0));
    let cell_one = index(array.clone(), number(1));
    let env = Env::new()
        .push(number(0))
        .push_twin(number(22), array.clone())
        .push_twin(number(11), cell_one.clone());
    assert!(env.twin(&array).is_none());
    assert!(env.twin(&cell_one).is_some());
    // A cell of the array that no newer twin covers is still under the
    // whole's twin, which ends its search: it has no twin of its own.
    assert!(env.twin(&index(array, number(2))).is_none());
}

#[test]
fn a_newer_twin_keyed_at_a_stuck_place_hides_every_older_twin() {
    // A place that a stuck `match` computes may be any cell in scope, so
    // the older twin of `p.deref` may be stale after it.
    let pointee = deref(cell(0));
    let computed = PlaceValue::Term(Value::var(Lvl(1)));
    let env = Env::new()
        .push(number(0))
        .push(number(1))
        .push_twin(number(11), pointee.clone());
    assert!(env.twin(&pointee).is_some());
    let env = env.push_twin(number(22), computed.clone());
    assert!(env.twin(&pointee).is_none());
    assert!(env.twin(&computed).is_some());
}

#[test]
fn static_data_is_never_the_same_cell() {
    assert!(!PlaceValue::Static.same_cell(&PlaceValue::Static));
    let env = Env::new().push_twin(number(1), PlaceValue::Static);
    assert!(env.twin(&PlaceValue::Static).is_none());
}

#[test]
fn an_index_step_anywhere_in_a_key_is_counted_with_its_array() {
    // `buf.deref[i].deref` has an index step on `buf.deref`, deep in the key.
    let array = deref(cell(0));
    let at_i = Value::var(Lvl(1));
    let under = deref(index(array.clone(), at_i));
    let env = Env::new()
        .push(number(0))
        .push(number(1))
        .push_twin(number(11), under);
    assert_eq!(env.index_twins(&array).len(), 1);
}

#[test]
fn the_index_twins_stop_at_a_newer_twin_of_the_array_or_of_a_prefix() {
    let array = deref(cell(0));
    let env = Env::new()
        .push(number(0))
        .push_twin(number(11), index(array.clone(), number(1)));
    assert_eq!(env.index_twins(&array).len(), 1);
    let whole = env.push_twin(number(22), array.clone());
    assert!(whole.index_twins(&array).is_empty());
    let prefix = env.push_twin(number(33), cell(0));
    assert!(prefix.index_twins(&array).is_empty());
}

#[test]
fn a_lend_in_a_field_of_a_tuple_names_its_cell() {
    // `s = (ref x)`: `s.0.deref` is `x`.
    let lend = Value::new(ValueKind::Lent(LendKind::Ref, cell(0)));
    let env = Env::new()
        .push(number(0))
        .push(Value::new(ValueKind::Tuple(vec![lend])));
    let through = deref(PlaceValue::Proj(Rc::new(cell(1)), 0));
    assert!(env.resolve(&through).same_cell(&cell(0)));
}

#[test]
fn twins_of_two_cells_of_one_array_sit_side_by_side() {
    let array = deref(cell(0));
    let (zero, one) = (index(array.clone(), number(0)), index(array, number(1)));
    let env = Env::new()
        .push(number(0))
        .push_twin(number(10), zero.clone())
        .push_twin(number(20), one.clone());
    let read = |place: &PlaceValue| match env.twin(place) {
        Some(found) => match found.kind() {
            ValueKind::Nat(n) => Some(n.clone()),
            _ => None,
        },
        None => None,
    };
    assert_eq!(read(&zero), Some(10u32.into()));
    assert_eq!(read(&one), Some(20u32.into()));
    // A cell the twins do not name has none.
    let two = index(deref(cell(0)), number(2));
    assert_eq!(read(&two), None);
}

#[test]
fn an_index_that_is_not_the_same_for_sure_finds_no_twin() {
    // `buf[i]` and `buf[j]` are one cell unless a proof says otherwise, and
    // the twin map does not guess: it finds no twin for a cell it cannot
    // name, and the content stays stuck.
    let array = deref(cell(0));
    let env = Env::new().push(number(0)).push(number(0)).push(number(0));
    let (i, j) = (Value::var(Lvl(1)), Value::var(Lvl(2)));
    let env = env.push_twin(number(5), index(array.clone(), i.clone()));
    assert!(env.twin(&index(array.clone(), i)).is_some());
    assert!(env.twin(&index(array, j)).is_none());
}

#[test]
fn a_lend_variable_names_the_cell_its_type_says() {
    // `r: Ref(u64, c)`: `r.deref` is the cell `c` names, so a twin of it is
    // keyed there and found from any path that reaches it (`lang.md` 4.6).
    let named = Rc::new(PlaceValue::Abstract(Value::var(Lvl(0))));
    let env = Env::new().push(Value::var(Lvl(0))).push_noted(
        Value::var(Lvl(1)),
        None,
        Some(named.clone()),
    );
    let through_the_lend = deref(cell(1));
    let resolved = env.resolve(&through_the_lend);
    assert!(resolved.same_cell(&named));
    let env = env.push_twin(number(3), through_the_lend.clone());
    assert!(env.twin(&through_the_lend).is_some());
    assert!(env.twin(&named).is_some());
}

#[test]
fn a_lend_variable_names_the_cell_its_value_says() {
    // At a call the parameter is bound to `ref x`: `r.deref` is `x`.
    let env = Env::new()
        .push(number(1))
        .push(Value::new(ValueKind::Lent(LendKind::Ref, cell(0))));
    assert!(env.resolve(&deref(cell(1))).same_cell(&cell(0)));
    // A cell that holds something else is its own cell.
    let env = Env::new().push(number(1)).push(number(2));
    assert!(env.resolve(&deref(cell(1))).same_cell(&deref(cell(1))));
}

#[test]
fn a_read_of_a_full_twin_is_the_value_and_otherwise_it_waits() {
    let mut w = World::new();
    let word = w.word();
    let five = w.fx.u64_lit(5);
    let full = w.init_of(word, five);
    let value_of_full = value(&w, &Env::new(), full);
    let empty = w.uninit_of(word);
    let value_of_empty = value(&w, &Env::new(), empty);
    let pointer = w.fx.b.cell(1);
    let target = w.fx.b.val_place(pointer);
    let read = w.fx.b.read(target);
    let held = w.fx.u64_lit(5);
    // Under [p, twin]: a full twin gives the value in it.
    let env = Env::new()
        .push(number(0))
        .push_twin(value_of_full, deref(cell(0)));
    assert!(same(&w, &env, read, held));
    // An empty twin, and no twin, leave the read stuck: at the empty twin,
    // which the read waits on, and under none.
    let env = Env::new()
        .push(number(0))
        .push_twin(value_of_empty, deref(cell(0)));
    let found = value(&w, &env, read);
    assert!(matches!(
        found.kind(),
        ValueKind::Memory(MemoryHead::ReadAt(_, twin), _)
            if matches!(twin.kind(), ValueKind::Var(Lvl(1), spine) if spine.is_empty())
    ));
    let env = Env::new().push(number(0)).push(number(0));
    let found = value(&w, &env, read);
    assert!(matches!(
        found.kind(),
        ValueKind::Memory(MemoryHead::Read(_), _)
    ));
}

#[test]
fn a_write_and_a_lend_wait_in_erased_evaluation() {
    let mut w = World::new();
    let env = Env::new().push(number(0));
    let target = w.fx.b.cell(0);
    let written = w.fx.u64_lit(1);
    let write = w.fx.b.write(target, written);
    let found = value(&w, &env, write);
    assert!(matches!(
        found.kind(),
        ValueKind::Memory(MemoryHead::Write(..), _)
    ));
    // A write of another value is another write.
    let other = w.fx.u64_lit(2);
    let other = w.fx.b.write(target, other);
    assert!(!same(&w, &env, write, other));
    let lend = w.fx.b.lend(LendKind::Mut, target);
    let found = value(&w, &env, lend);
    assert!(matches!(found.kind(), ValueKind::Lent(LendKind::Mut, _)));
}

// ---- layout ----------------------------------------------------------------------------

/// True when a cell that holds a `left` may come to hold a `right`, in a
/// context with the locals `locals`, each a type.
fn layout(world: &World, locals: &[TermId], left: TermId, right: TermId) -> bool {
    with_kernel(world, |kernel| {
        let mut cx = Context::new();
        for &ty in locals {
            let ty = eval(kernel, cx.env(), ty)?;
            cx = cx.push(Local {
                ty,
                definition: None,
            });
        }
        let left = eval(kernel, cx.env(), left)?;
        let right = eval(kernel, cx.env(), right)?;
        same_layout(kernel, &cx, &left, &right)
    })
}

/// `Sized = type Sized(T: Type, n: Nat) { sized(* item: T); }`: a type whose
/// second parameter is an erased value.
fn sized(w: &mut World) -> TypeConId {
    let sort = w.fx.sort();
    let t = w.fx.erased("T", sort);
    let nat = w.fx.nat_ty();
    let n = w.fx.erased("n", nat);
    let sized = w.fx.b.declare_type("Sized", &[t, n], &[]);
    let item_ty = w.fx.var(1);
    let item = w.fx.many("item", item_ty);
    let _ = w.fx.b.declare_ctor(sized, "sized", &[item], &[]);
    sized
}

/// `Boxed = type (F: function (Nat) -> Type) { boxed(item: F(0)); }`, or
/// `boxed;` with no field when `used` is false: a type whose parameter is a
/// family of types.
fn boxed(w: &mut World, used: bool) -> TypeConId {
    let nat = w.fx.nat_ty();
    let n = w.fx.many("n", nat);
    let sort = w.fx.sort();
    let family = w.fx.b.pi(&[n], sort);
    let f = w.fx.erased("F", family);
    let boxed = w.fx.b.declare_type("Boxed", &[f], &[]);
    let mut fields = Vec::new();
    if used {
        let head = w.fx.var(0);
        let zero = w.fx.lit(0);
        let item_ty = w.fx.b.app(head, &[zero]);
        fields.push(w.fx.many("item", item_ty));
    }
    let _ = w.fx.b.declare_ctor(boxed, "boxed", &fields, &[]);
    boxed
}

/// `function (n: Nat) -> <body>`, a family of types.
fn family(w: &mut World, word: bool) -> TermId {
    let nat = w.fx.nat_ty();
    let n = w.fx.many("n", nat);
    let body = if word { w.word() } else { w.fx.nat_ty() };
    w.fx.b.lam(&[n], body)
}

#[test]
fn a_family_of_types_as_a_parameter_decides_the_layout() {
    let mut w = World::new();
    let boxed = boxed(&mut w, true);
    let words = family(&mut w, true);
    let left = w.fx.type_app(boxed, &[words]);
    let words = family(&mut w, true);
    let same = w.fx.type_app(boxed, &[words]);
    assert!(layout(&w, &[], left, same));
    let numbers = family(&mut w, false);
    let other = w.fx.type_app(boxed, &[numbers]);
    assert!(!layout(&w, &[], left, other));
}

#[test]
fn a_parameter_no_runtime_field_names_does_not_decide_the_layout() {
    let mut w = World::new();
    let boxed = boxed(&mut w, false);
    let words = family(&mut w, true);
    let left = w.fx.type_app(boxed, &[words]);
    let numbers = family(&mut w, false);
    let other = w.fx.type_app(boxed, &[numbers]);
    assert!(layout(&w, &[], left, other));
}

#[test]
fn erased_fields_are_removed_before_the_fields_are_compared() {
    let mut w = World::new();
    // (a: 0 u64, b: u64) against (a: u64, b: u64): one word against two.
    let word = w.word();
    let a = w.fx.erased("a", word);
    let word = w.word();
    let b = w.fx.many("b", word);
    let small = w.fx.b.tuple_ty(&[a, b]);
    let word = w.word();
    let a = w.fx.many("a", word);
    let word = w.word();
    let b = w.fx.many("b", word);
    let big = w.fx.b.tuple_ty(&[a, b]);
    assert!(!layout(&w, &[], small, big));
    // (a: 0 u64, b: u64) against (b: u64): one word each.
    let word = w.word();
    let b = w.fx.many("b", word);
    let one = w.fx.b.tuple_ty(&[b]);
    assert!(layout(&w, &[], small, one));
}

#[test]
fn a_type_with_another_erased_index_has_the_same_layout() {
    let mut w = World::new();
    let sized = sized(&mut w);
    let (word, one) = (w.word(), w.fx.lit(1));
    let left = w.fx.type_app(sized, &[word, one]);
    let (word, two) = (w.word(), w.fx.lit(2));
    let right = w.fx.type_app(sized, &[word, two]);
    assert!(layout(&w, &[], left, right));
    // Another type argument is another layout.
    let (nat, two) = (w.fx.nat_ty(), w.fx.lit(2));
    let ptr = w.fx.ptr_of(nat);
    let other = w.fx.type_app(sized, &[ptr, two]);
    assert!(!layout(&w, &[], left, other));
}

#[test]
fn types_of_another_shape_have_another_layout() {
    let mut w = World::new();
    let (word, text) = (w.word(), w.fx.b.global(w.str_ty));
    assert!(layout(&w, &[], word, word));
    assert!(!layout(&w, &[], word, text));
    let pointer = w.fx.ptr_of(word);
    assert!(!layout(&w, &[], pointer, word));
}

#[test]
fn an_array_keeps_its_layout_only_where_the_lengths_are_decided_equal() {
    let mut w = World::new();
    let (word, four) = (w.word(), w.fx.lit(4));
    let array = w.array_of(word, four);
    let (word, four) = (w.word(), w.fx.lit(4));
    let again = w.array_of(word, four);
    let (word, five) = (w.word(), w.fx.lit(5));
    let longer = w.array_of(word, five);
    assert!(layout(&w, &[], array, again));
    assert!(!layout(&w, &[], array, longer));
    // Two lengths that are variables are decided equal by a proof of it in
    // scope, and by nothing else. The locals are `n`, `m`, and the proof.
    let nat = w.fx.nat_ty();
    let (n_ty, m_ty) = (nat, nat);
    let (word, n) = (w.word(), w.fx.var(1));
    let of_n = w.array_of(word, n);
    let (word, m) = (w.word(), w.fx.var(0));
    let of_m = w.array_of(word, m);
    assert!(!layout(&w, &[n_ty, m_ty], of_n, of_m));
    let (nat, n, m) = (w.fx.nat_ty(), w.fx.var(1), w.fx.var(0));
    let proof = w.fx.eq_of(nat, n, m);
    let (word, n) = (w.word(), w.fx.var(2));
    let of_n = w.array_of(word, n);
    let (word, m) = (w.word(), w.fx.var(1));
    let of_m = w.array_of(word, m);
    assert!(layout(&w, &[n_ty, m_ty, proof], of_n, of_m));
    // The array is the same whichever way the proof reads.
    let (nat, m, n) = (w.fx.nat_ty(), w.fx.var(0), w.fx.var(1));
    let backwards = w.fx.eq_of(nat, m, n);
    let (word, n) = (w.word(), w.fx.var(2));
    let of_n = w.array_of(word, n);
    let (word, m) = (w.word(), w.fx.var(1));
    let of_m = w.array_of(word, m);
    assert!(layout(&w, &[n_ty, m_ty, backwards], of_n, of_m));
}

#[test]
fn the_length_of_an_array_behind_a_pointer_is_no_layout() {
    let mut w = World::new();
    let (word, four) = (w.word(), w.fx.lit(4));
    let array = w.array_of(word, four);
    let (word, five) = (w.word(), w.fx.lit(5));
    let longer = w.array_of(word, five);
    let (left, right) = (w.fx.ptr_of(array), w.fx.ptr_of(longer));
    assert!(layout(&w, &[], left, right));
    // What it points to is still a type: `Ptr(T)` is not `Ptr(Array(T, n))`.
    let word = w.word();
    let of_word = w.fx.ptr_of(word);
    let (word, four) = (w.word(), w.fx.lit(4));
    let array = w.array_of(word, four);
    let of_array = w.fx.ptr_of(array);
    assert!(!layout(&w, &[], of_word, of_array));
    // A pointer is not what it points to.
    let word = w.word();
    let (pointer, bare) = (w.fx.ptr_of(word), word);
    assert!(!layout(&w, &[], pointer, bare));
}

// ---- size ---------------------------------------------------------------------------------

/// True when the closed type `ty` has no size.
fn flat(world: &World, ty: TermId) -> bool {
    with_kernel(world, |kernel| {
        let ty = eval(kernel, &Env::new(), ty)?;
        no_size(kernel, &Context::new(), &ty, &[])
    })
}

#[test]
fn an_array_has_no_size_when_its_element_has_none() {
    let mut w = World::new();
    let (token, three) = (w.fx.b.global(w.fx.token), w.fx.lit(3));
    let of_tokens = w.array_of(token, three);
    assert!(flat(&w, of_tokens));
    let (word, three) = (w.word(), w.fx.lit(3));
    let of_words = w.array_of(word, three);
    assert!(!flat(&w, of_words));
}

#[test]
fn a_lend_is_a_word_and_a_lend_of_a_token_is_nothing() {
    let mut w = World::new();
    let env_cell = w.fx.b.place(lus_core::term::Place::Static);
    let (token, word) = (w.fx.b.global(w.fx.token), w.word());
    let reader_of_token = w.fx.b.ref_ty(token, env_cell);
    let reader_of_word = w.fx.b.ref_ty(word, env_cell);
    let (token, word) = (w.fx.b.global(w.fx.token), w.word());
    let writer_of_token = w.fx.b.mut_ty(token, env_cell);
    let writer_of_word = w.fx.b.mut_ty(word, env_cell);
    assert!(flat(&w, reader_of_token));
    assert!(!flat(&w, reader_of_word));
    assert!(flat(&w, writer_of_token));
    assert!(!flat(&w, writer_of_word));
}

#[test]
fn a_pointer_is_a_word_whatever_it_points_to() {
    let mut w = World::new();
    let token = w.fx.b.global(w.fx.token);
    let pointer = w.fx.ptr_of(token);
    assert!(!flat(&w, pointer));
}

#[test]
fn a_string_has_no_size_bare_and_a_word_behind_a_lend() {
    let mut w = World::new();
    let text = w.fx.b.global(w.str_ty);
    assert!(flat(&w, text));
    let cell = w.fx.b.place(lus_core::term::Place::Static);
    let reader = w.fx.b.ref_ty(text, cell);
    assert!(!flat(&w, reader));
    let text = w.fx.b.global(w.str_ty);
    let writer = w.fx.b.mut_ty(text, cell);
    assert!(!flat(&w, writer));
}
