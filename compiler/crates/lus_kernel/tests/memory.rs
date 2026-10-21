//! The built-in forms of memory on programs that keep the rules (`lang.md`
//! 0, 2.10, 2.11, 3.7): the kernel accepts each. The programs are built by
//! hand, and the same ones with one rule broken are refused beside the
//! other refusals. The last ones run in the checker's memory (`lang.md`
//! 2.15): reads and writes through the address of a field or an element.

#[allow(dead_code)]
#[path = "refuse/forms.rs"]
mod forms;

use forms::{
    E, Fm, Local, Point, Proof, Resource, TwoCells, block, call, cell, field, ghost, half, lit, of,
    plain, tuple, v, whole,
};
use lus_core::ids::{CtorId, GlobalId, TermId};
use lus_core::integer::IntegerType;
use lus_core::store::Evidence;
use lus_core::term::{PiClass, SortClass, Written};
use lus_core::testing::Scope;
use lus_kernel::Kernel;
use lus_kernel::eval::{eval, whnf};
use lus_kernel::strict::{self, Outcome, Stuck};
use lus_kernel::typing::Context;
use lus_kernel::value::{Elim, Env, Value, ValueKind};

#[test]
fn the_fixture_alone_passes() {
    Fm::new().accepted();
}

#[test]
fn a_local_with_an_address_is_written_read_and_ended() {
    forms::local(Local::Kept).0.accepted();
}

#[test]
fn a_resource_moved_out_of_its_cell_lets_the_cell_end() {
    forms::resource(Resource::MovedOut).0.accepted();
}

#[test]
fn two_cells_each_end_with_their_own_mark_and_access() {
    forms::two_cells(TwoCells::Kept).0.accepted();
}

#[test]
fn a_record_is_cut_one_field_written_and_mended_at_part_1() {
    forms::point(whole(), Point::Written).0.accepted();
}

#[test]
fn a_record_cut_and_mended_with_nothing_written_keeps_its_content_at_part_1() {
    forms::point(whole(), Point::Same).0.accepted();
}

#[test]
fn a_record_cut_and_mended_with_nothing_written_keeps_its_content_at_a_half() {
    forms::point(half(), Point::Same).0.accepted();
}

#[test]
fn a_record_cut_and_mended_at_a_part_that_is_a_variable_keeps_its_content() {
    forms::point(v("q"), Point::Same).0.accepted();
}

#[test]
fn a_field_that_mentions_another_is_written_with_it_and_mended() {
    forms::grow(true).0.accepted();
}

#[test]
fn an_empty_record_is_filled_field_by_field() {
    forms::fill(true).0.accepted();
}

#[test]
fn an_empty_record_is_cut_into_empty_fields_and_mended_from_them() {
    forms::fill(false).0.accepted();
}

#[test]
fn a_tracked_field_comes_out_at_the_cut_as_itself_at_part_1() {
    forms::open(whole(), whole()).0.accepted();
}

#[test]
fn a_tracked_field_with_a_part_comes_out_scaled_below_part_1() {
    // `part_of(part, 1)`, as the fixture writes it: its `part_of` has no
    // body.
    let part_of = Fm::new().c.part_of;
    let product = |outer: E, inner: E| call(E::Global(part_of), &[outer, inner]);
    forms::open(half(), product(half(), whole())).0.accepted();
    forms::open(E::Part(1, 4), product(E::Part(2, 8), whole()))
        .0
        .accepted();
}

#[test]
fn a_token_with_no_part_comes_out_of_a_whole_access() {
    forms::keeper(whole()).0.accepted();
}

#[test]
fn a_cell_of_a_some_type_is_cut_to_the_fields_of_its_value() {
    forms::through().0.accepted();
}

#[test]
fn an_access_cast_along_an_equation_of_parts_proved_by_a_certificate_is_cut_as_a_whole() {
    forms::whole_by_proof(Proof::Right).0.accepted();
}

#[test]
fn a_mend_at_part_1_takes_a_content_whose_erased_field_is_well_typed() {
    forms::tagged(5).0.accepted();
}

#[test]
fn a_tracked_function_cuts_and_mends() {
    forms::point_as(whole(), Point::Same, true).0.accepted();
    forms::point_as(half(), Point::Same, true).0.accepted();
}

#[test]
fn the_address_of_a_field_in_the_program_is_the_address_of_its_cell() {
    // x = function (p: Ref(Point)) -> Ref(u64) { p.y.ref };
    let mut fm = Fm::new();
    let u = fm.u64();
    let params = [plain("p", fm.ref_of(E::Con(fm.point)))];
    fm.function("y", &params, fm.ref_of(u), field(v("p"), 1));
    fm.accepted();
}

#[test]
fn the_cell_of_a_field_that_mentions_another_has_the_type_with_it_left_out() {
    // data = function (p: Ref(Buf)) -> Ref((cap: 0 u64, self: Rows(cap))) {
    //     at = p.data.ref; at
    // };
    let mut fm = Fm::new();
    let u = fm.u64();
    let cell_ty = E::TupleTy(vec![
        ("#cap".to_string(), Written::Ghost, u),
        (
            "self".to_string(),
            Written::None,
            call(E::Global(fm.rows), &[v("#cap")]),
        ),
    ]);
    let params = [plain("p", fm.ref_of(E::Con(fm.buf)))];
    let result = fm.ref_of(cell_ty);
    let bindings = [("at", result.clone(), field(v("p"), 1))];
    fm.function("data", &params, result, block(&bindings, v("at")));
    fm.accepted();
}

#[test]
fn a_string_literal_is_an_address_its_bytes_and_a_fact() {
    let mut fm = Fm::new();
    let text = E::Closed(fm.c.str_ty);
    let hello = || "hello".to_string();
    fm.function("address", &[], fm.ref_of(text.clone()), E::Str(hello()));
    // The bytes are a `Str`, which stands in an erased position.
    let same = fm.eq(text.clone(), E::Bytes(hello()), E::Bytes(hello()));
    fm.fact("bytes", same, fm.refl(text.clone(), E::Bytes(hello())));
    let content = fm.init(text.clone(), E::Bytes(hello()));
    let frozen = call(E::Global(fm.c.frozen), &[text, E::Str(hello()), content]);
    fm.fact("frozen", frozen, E::Frozen(hello()));
    fm.accepted();
}

#[test]
fn the_address_of_a_constant_is_a_value_form_and_comes_with_its_fact() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let limit = fm.value("limit", u.clone(), lit(20));
    let address = || E::ConstantRef(limit);
    fm.function("address", &[], fm.ref_of(u.clone()), address());
    // Two mentions are one address.
    let place = fm.ref_of(u.clone());
    let same = fm.eq(place.clone(), address(), address());
    fm.fact("same", same, fm.refl(place, address()));
    // The cell holds the value of the constant, by its name or written out.
    for (name, value) in [("named", E::Global(limit)), ("written", lit(20))] {
        let content = fm.init(u.clone(), value);
        let frozen = call(E::Global(fm.c.frozen), &[u.clone(), address(), content]);
        fm.fact(name, frozen, E::ConstantFrozen(limit));
    }
    fm.accepted();
}

/// `.ref` of a key or of a local constant: the address of a value form in
/// static data, with its `Frozen` (`lang.md` 2.15). Two of one value are one
/// address.
#[test]
fn the_address_of_a_closed_value_is_a_value_form_and_comes_with_its_fact() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let address = || E::ValueRef(Box::new(u.clone()), Box::new(lit(20)));
    fm.function("address", &[], fm.ref_of(u.clone()), address());
    let place = fm.ref_of(u.clone());
    let same = fm.eq(place.clone(), address(), address());
    fm.fact("same", same, fm.refl(place, address()));
    let content = fm.init(u.clone(), lit(20));
    let frozen = call(E::Global(fm.c.frozen), &[u.clone(), address(), content]);
    fm.fact(
        "frozen",
        frozen,
        E::ValueFrozen(Box::new(u), Box::new(lit(20))),
    );
    fm.accepted();
}

#[test]
fn splits_holds_of_a_type_whose_tokens_all_have_a_part() {
    let mut fm = Fm::new();
    // claim = function (at: Ref(u64)) -> Splits(Held(at)) { _ };
    let u = fm.u64();
    let held = call(E::Con(fm.held), &[v("at")]);
    let goal = call(E::Global(fm.c.splits), &[held]);
    let locals = [plain("at", fm.ref_of(u))];
    let hole = fm.decided(&locals, goal.clone(), Evidence::Splits, None);
    fm.lemma("claim", &locals, goal, call(hole, &[v("at")]));
    fm.accepted();
}

#[test]
fn splits_of_a_type_variable_holds_by_a_fact_in_scope() {
    // generic = function (T: Type, known: Splits(T)) -> Splits(T) { _ };
    let mut fm = Fm::new();
    let sort = E::Closed(fm.c.b.sort_of(SortClass::Any));
    let goal = call(E::Global(fm.c.splits), &[v("T")]);
    let locals = [plain("T", sort), plain("known", goal.clone())];
    let hole = fm.decided(&locals, goal.clone(), Evidence::Splits, None);
    fm.lemma("generic", &locals, goal, call(hole, &[v("T"), v("known")]));
    fm.accepted();
}

// ---- the checker's memory: reads and writes inside a cell ------------------------

/// The fixture, with what an address inside an array needs (`lang.md`
/// 2.10): `List` of the prelude, which an array that runs is, `Array`,
/// `at_cell` and `index`.
struct Arrays {
    fm: Fm,
    nil: CtorId,
    cons: CtorId,
    array: GlobalId,
    index: GlobalId,
}

impl Arrays {
    fn new() -> Arrays {
        let mut fm = Fm::new();
        let b = &mut fm.c.b;
        // List = 0 type (T: Type) { Nil, Cons(head: T, tail: List(T)) };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let list = b.declare_type("List", &[t], &[]);
        let nil = b.declare_ctor(list, "Nil", &[], &[]);
        let head_ty = b.var(0);
        let head = b.written(Written::None, "head", head_ty);
        let list_head = b.type_con(list);
        let elem = b.var(1);
        let tail_ty = b.app(list_head, &[elem]);
        let tail = b.written(Written::None, "tail", tail_ty);
        let cons = b.declare_ctor(list, "Cons", &[head, tail], &[]);
        let Some(nat) = b.signature.builtins().nat else {
            panic!("the fixture has no `Nat`");
        };
        let nat = E::Con(nat);
        let sort = E::Closed(fm.c.b.sort());
        // extern Array: function (T: Type, n: Nat) -> Type;
        let array = fm.declare(
            "Array",
            &[plain("T", sort.clone()), plain("n", nat.clone())],
            sort.clone(),
            PiClass::Computed,
        );
        let array_of = |elem: E, len: E| call(E::Global(array), &[elem, len]);
        let at_array = fm.ref_of(array_of(v("T"), v("n")));
        // extern at_cell: 0 function (T: Type, n: Nat, at: Ref(Array(T, n)), i: Nat) -> Ref(T);
        let at_cell = fm.declare(
            "at_cell",
            &[
                plain("T", sort.clone()),
                plain("n", nat.clone()),
                plain("at", at_array.clone()),
                plain("i", nat.clone()),
            ],
            fm.ref_of(v("T")),
            PiClass::Computed,
        );
        // extern index: function (T: Type, n: Nat, at: Ref(Array(T, n)), i: u64,
        //     inside: 0 Unit) -> (cell: Ref(T), same: 0 Unit);
        let given = E::TupleTy(vec![
            ("#cell".to_string(), Written::None, fm.ref_of(v("T"))),
            ("#same".to_string(), Written::Ghost, fm.unit()),
        ]);
        let index = fm.declare(
            "index",
            &[
                plain("T", sort.clone()),
                plain("n", nat),
                plain("at", at_array),
                plain("i", fm.u64()),
                ghost("inside", fm.unit()),
            ],
            given,
            PiClass::Computed,
        );
        let builtins = fm.c.b.signature.builtins_mut();
        builtins.list = Some(list);
        builtins.nil = Some(nil);
        builtins.cons = Some(cons);
        builtins.array = Some(array);
        builtins.at_cell = Some(at_cell);
        builtins.index = Some(index);
        Arrays {
            fm,
            nil,
            cons,
            array,
            index,
        }
    }

    /// `Array(u64, n)`.
    fn words(&mut self, n: u64) -> E {
        let len = E::Closed(self.fm.c.b.nat_lit(n));
        call(E::Global(self.array), &[self.fm.u64(), len])
    }

    /// `[items]` of `u64`.
    fn literal(&mut self, items: &[u64]) -> E {
        let u = self.fm.c.u64_ty;
        let items: Vec<TermId> = items
            .iter()
            .map(|item| self.fm.c.b.u64_lit(*item))
            .collect();
        E::Closed(self.fm.c.b.list(u, &items))
    }

    /// `index(u64, n, at, i, _)`, and what it gives.
    fn index(&mut self, n: u64, at: E, i: u64) -> (E, E) {
        let len = E::Closed(self.fm.c.b.nat_lit(n));
        let unit = call(E::Ctor(self.fm.c.unit_of), &[]);
        let call = call(
            E::Global(self.index),
            &[self.fm.u64(), len, at, lit(i), unit],
        );
        let given = E::TupleTy(vec![
            (
                "#cell".to_string(),
                Written::None,
                self.fm.ref_of(self.fm.u64()),
            ),
            ("#same".to_string(), Written::Ghost, self.fm.unit()),
        ]);
        (given, call)
    }

    /// The numbers a list of `u64` holds, when it is one.
    fn numbers(&self, value: &Value) -> Option<Vec<u64>> {
        let mut out = Vec::new();
        let mut at = value.clone();
        loop {
            let next = match at.kind() {
                ValueKind::Ctor(ctor, args) if *ctor == self.cons => match args.as_slice() {
                    [_, head, tail] => {
                        out.push(word_of(head)?);
                        tail.clone()
                    }
                    _ => return None,
                },
                ValueKind::Ctor(ctor, _) if *ctor == self.nil => return Some(out),
                _ => return None,
            };
            at = next;
        }
    }
}

/// The number a value of `u64` is, when it is a literal.
fn word_of(value: &Value) -> Option<u64> {
    match value.kind() {
        ValueKind::Integer(IntegerType::U64, n) => Some(*n),
        _ => None,
    }
}

/// What the strict evaluator gives of `body`, a closed term of type `ty`,
/// in the checker's memory (`lang.md` 2.15).
fn run(fm: &mut Fm, body: &E, ty: &E) -> Outcome {
    let term = fm.term(&mut Scope::new(), body);
    let ty = fm.term(&mut Scope::new(), ty);
    let fm = &*fm;
    let info = fm.info();
    let mut kernel = Kernel::new(&fm.c.b.store, &fm.c.b.signature, &info);
    // `self` is the name of the value of a some-type (`lang.md` 2.3).
    let some_value = |name| fm.c.b.text(name) == "self";
    kernel.some_value = &some_value;
    let ty = eval(&mut kernel, &Env::new(), ty).unwrap_or_else(|refusal| panic!("{refusal:?}"));
    strict::normalize(&mut kernel, &Context::new(), term, &ty)
        .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

/// ```text
/// x = cell(Array(u64, 4));
/// w = write(x.at, x.access, [1, 2, 3, 4]);
/// e = index(at = x.at, i);
/// ...
/// ```
/// with the bindings `more` after them, and then `result`.
fn in_an_array(arrays: &mut Arrays, i: u64, more: &[(&str, E, E)], result: E) -> E {
    let ty = arrays.words(4);
    let items = arrays.literal(&[1, 2, 3, 4]);
    let fm = &arrays.fm;
    let at = of("x", 0);
    let written = fm.written(ty.clone(), at.clone(), items.clone());
    let write = fm.write(ty.clone(), at.clone(), of("x", 1), items);
    let mut bindings = vec![
        ("x", fm.cell_ty(ty.clone()), cell(ty)),
        ("w", written, write),
    ];
    let (given, index) = arrays.index(4, at, i);
    bindings.push(("e", given, index));
    bindings.extend(more.iter().cloned());
    block(&bindings, result)
}

/// `table: Array(u64, 2) = [1, 2];` with `contents` and `replicate` declared,
/// which name a literal where a type names it (`lang.md` 2.10).
fn a_constant_table(arrays: &mut Arrays) -> GlobalId {
    let sort = E::Closed(arrays.fm.c.b.sort());
    let list = E::Con(
        arrays
            .fm
            .c
            .b
            .signature
            .builtins()
            .list
            .unwrap_or_else(|| panic!("the fixture has no `List`")),
    );
    let content = E::Con(arrays.fm.c.content);
    let nat = E::Con(
        arrays
            .fm
            .c
            .b
            .signature
            .builtins()
            .nat
            .unwrap_or_else(|| panic!("the fixture has no `Nat`")),
    );
    let list_of = |elem: E| call(list.clone(), &[elem]);
    let content_of = |elem: E| call(content.clone(), &[elem]);
    // extern contents: function (T: Type, items: List(T)) -> List(Content(T));
    let contents = arrays.fm.declare(
        "contents",
        &[plain("T", sort.clone()), plain("items", list_of(v("T")))],
        list_of(content_of(v("T"))),
        PiClass::Computed,
    );
    // extern replicate: function (T: Type, n: Nat, item: T) -> List(T);
    let replicate = arrays.fm.declare(
        "replicate",
        &[plain("T", sort), plain("n", nat), plain("item", v("T"))],
        list_of(v("T")),
        PiClass::Computed,
    );
    let builtins = arrays.fm.c.b.signature.builtins_mut();
    builtins.contents = Some(contents);
    builtins.replicate = Some(replicate);
    let ty = arrays.words(2);
    let items = arrays.literal(&[1, 2]);
    arrays.fm.value("table", ty, items)
}

#[test]
fn the_fact_of_the_address_of_a_constant_array_holds_its_name() {
    // The content is `.Init` of the name, as a type names the constant
    // (`lang.md` 2.10, 2.15, 4.6).
    let mut arrays = Arrays::new();
    let table = a_constant_table(&mut arrays);
    let ty = arrays.words(2);
    let fm = &mut arrays.fm;
    let content = fm.init(ty.clone(), E::Global(table));
    let frozen = call(
        E::Global(fm.c.frozen),
        &[ty, E::ConstantRef(table), content],
    );
    fm.fact("named", frozen, E::ConstantFrozen(table));
    fm.accepted();
}

#[test]
fn the_name_of_a_constant_array_unfolds_to_its_cells_and_not_to_its_values() {
    // Where a step needs what the constant holds, its name is its value
    // form named at its type: `contents([1, 2])`, the full cells, and not
    // the list of its values (`lang.md` 2.10).
    let mut arrays = Arrays::new();
    let table = a_constant_table(&mut arrays);
    let fm = &arrays.fm;
    let Some(contents) = fm.c.b.signature.builtins().contents else {
        panic!("the fixture has no `contents`");
    };
    let info = fm.info();
    let mut kernel = Kernel::new(&fm.c.b.store, &fm.c.b.signature, &info);
    let name = Value::new(ValueKind::Global(table, Vec::new().into()));
    let unfolded = whnf(&mut kernel, &name).unwrap_or_else(|refusal| panic!("{refusal:?}"));
    let items = match unfolded.kind() {
        ValueKind::Global(id, spine) if *id == contents => match spine.as_slice() {
            [Elim::App(args)] => args.get(1).cloned(),
            _ => None,
        },
        _ => None,
    };
    let numbers = items.and_then(|items| arrays.numbers(&items));
    assert_eq!(numbers, Some(vec![1, 2]), "{unfolded:?}");
}

#[test]
fn a_read_through_the_address_of_an_element_reads_that_element() {
    // `index` gives `at_cell(at, nat(i))`, the cell at `i` inside the cell
    // of the array, and a read through it reads that cell (`lang.md` 2.10).
    let mut arrays = Arrays::new();
    let u = arrays.fm.u64();
    let read = arrays
        .fm
        .read(u.clone(), of("e", 0), lit(3), whole(), of("w", 0));
    let gives = arrays.fm.read_gives(u.clone(), of("e", 0), lit(3), whole());
    let body = in_an_array(&mut arrays, 2, &[("r", gives, read)], of("r", 0));
    let outcome = run(&mut arrays.fm, &body, &u);
    assert!(
        matches!(&outcome, Outcome::Value(value) if word_of(value) == Some(3)),
        "{outcome:?}"
    );
}

#[test]
fn a_write_through_the_address_of_an_element_changes_that_element_only() {
    let mut arrays = Arrays::new();
    let u = arrays.fm.u64();
    let ty = arrays.words(4);
    let after = arrays.literal(&[1, 2, 9, 4]);
    let fm = &arrays.fm;
    let set = fm.set(
        u.clone(),
        of("e", 0),
        fm.init(u.clone(), lit(3)),
        of("w", 0),
        lit(9),
    );
    let written = fm.written(u.clone(), of("e", 0), lit(9));
    let read = fm.read(ty.clone(), of("x", 0), after.clone(), whole(), of("s", 0));
    let gives = fm.read_gives(ty.clone(), of("x", 0), after, whole());
    let more = [("s", written, set), ("r", gives, read)];
    let body = in_an_array(&mut arrays, 2, &more, of("r", 0));
    let outcome = run(&mut arrays.fm, &body, &ty);
    let Outcome::Value(value) = &outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(arrays.numbers(value), Some(vec![1, 2, 9, 4]));
}

#[test]
fn an_index_that_is_not_below_the_length_stops_the_run_at_index() {
    // `index` owes `Lt(nat(i), n)`: given 4 of an array of 4 the run stops
    // there, and no address past the end is made (`lang.md` 2.10, 2.15).
    let mut arrays = Arrays::new();
    let u = arrays.fm.u64();
    let body = in_an_array(&mut arrays, 4, &[], lit(0));
    let outcome = run(&mut arrays.fm, &body, &u);
    assert!(
        matches!(outcome, Outcome::Stuck(Stuck::Extern(id)) if id == arrays.index),
        "{outcome:?}"
    );
}

#[test]
fn a_read_of_an_element_of_an_array_not_written_stops_the_run() {
    // The cell at 2 holds nothing: a read of it owes a full content, and
    // the run stops rather than give a value (`lang.md` 2.10, 2.15).
    let mut arrays = Arrays::new();
    let u = arrays.fm.u64();
    let ty = arrays.words(4);
    let fm = &arrays.fm;
    let read = fm.read(u.clone(), of("e", 0), lit(3), whole(), of("x", 1));
    let gives = fm.read_gives(u.clone(), of("e", 0), lit(3), whole());
    let (given, index) = arrays.index(4, of("x", 0), 2);
    let fm = &arrays.fm;
    let bindings = [
        ("x", fm.cell_ty(ty.clone()), cell(ty)),
        ("e", given, index),
        ("r", gives, read),
    ];
    let body = block(&bindings, of("r", 0));
    let outcome = run(&mut arrays.fm, &body, &u);
    assert!(
        matches!(outcome, Outcome::Stuck(Stuck::Other)),
        "{outcome:?}"
    );
}

/// ```text
/// x = cell(Point);
/// w = write(x.at, x.access, .Point(x = 1, y = 2));
/// ...
/// ```
/// with the bindings `more` after them, and then `result`.
fn in_a_point(fm: &Fm, more: &[(&str, E, E)], result: E) -> E {
    let point = E::Con(fm.point);
    let value = call(E::Ctor(fm.point_of), &[lit(1), lit(2)]);
    let at = of("x", 0);
    let mut bindings = vec![
        ("x", fm.cell_ty(point.clone()), cell(point.clone())),
        (
            "w",
            fm.written(point.clone(), at.clone(), value.clone()),
            fm.write(point, at, of("x", 1), value),
        ),
    ];
    bindings.extend(more.iter().cloned());
    block(&bindings, result)
}

#[test]
fn a_read_through_the_address_of_a_field_reads_that_field() {
    // `x.y.ref` is the cell of `y` inside the cell of the point (`lang.md`
    // 2.10).
    let mut fm = Fm::new();
    let u = fm.u64();
    let y = field(of("x", 0), 1);
    let read = fm.read(u.clone(), y.clone(), lit(2), whole(), of("w", 0));
    let gives = fm.read_gives(u.clone(), y, lit(2), whole());
    let body = in_a_point(&fm, &[("r", gives, read)], of("r", 0));
    let outcome = run(&mut fm, &body, &u);
    assert!(
        matches!(&outcome, Outcome::Value(value) if word_of(value) == Some(2)),
        "{outcome:?}"
    );
}

#[test]
fn a_write_through_the_address_of_a_field_leaves_the_other_field() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let point = E::Con(fm.point);
    let x = field(of("x", 0), 0);
    let set = fm.set(
        u.clone(),
        x.clone(),
        fm.init(u.clone(), lit(1)),
        of("w", 0),
        lit(5),
    );
    let written = fm.written(u.clone(), x, lit(5));
    let after = call(E::Ctor(fm.point_of), &[lit(5), lit(2)]);
    let read = fm.read(
        point.clone(),
        of("x", 0),
        after.clone(),
        whole(),
        of("s", 0),
    );
    let gives = fm.read_gives(point.clone(), of("x", 0), after, whole());
    let more = [("s", written, set), ("r", gives, read)];
    let body = in_a_point(&fm, &more, of("r", 0));
    let outcome = run(&mut fm, &body, &point);
    let Outcome::Value(value) = &outcome else {
        panic!("{outcome:?}");
    };
    let ValueKind::Ctor(ctor, fields) = value.kind() else {
        panic!("{value:?}");
    };
    assert_eq!(*ctor, fm.point_of);
    let fields: Vec<Option<u64>> = fields.iter().map(word_of).collect();
    assert_eq!(fields, vec![Some(5), Some(2)]);
}

#[test]
fn a_read_of_a_record_whose_field_moved_out_stops_the_run() {
    // The cell of `x` holds nothing once its value moved out, so the point
    // is not full: a read of the whole stops the run (`lang.md` 2.10).
    let mut fm = Fm::new();
    let u = fm.u64();
    let point = E::Con(fm.point);
    let x = field(of("x", 0), 0);
    let moved = fm.move_out(u.clone(), x.clone(), lit(1), of("w", 0));
    let gives = fm.move_out_gives(u.clone(), x, lit(1));
    let value = call(E::Ctor(fm.point_of), &[lit(1), lit(2)]);
    let read = fm.read(
        point.clone(),
        of("x", 0),
        value.clone(),
        whole(),
        of("m", 2),
    );
    let read_gives = fm.read_gives(point.clone(), of("x", 0), value, whole());
    let more = [("m", gives, moved), ("r", read_gives, read)];
    let body = in_a_point(&fm, &more, of("r", 0));
    let outcome = run(&mut fm, &body, &point);
    assert!(
        matches!(outcome, Outcome::Stuck(Stuck::Other)),
        "{outcome:?}"
    );
    // A read of the field of a point never written stops it too.
    let y = field(of("x", 0), 1);
    let read = fm.read(u.clone(), y.clone(), lit(2), whole(), of("x", 1));
    let gives = fm.read_gives(u.clone(), y, lit(2), whole());
    let bindings = [
        ("x", fm.cell_ty(point.clone()), cell(point)),
        ("r", gives, read),
    ];
    let body = block(&bindings, of("r", 0));
    let outcome = run(&mut fm, &body, &u);
    assert!(
        matches!(outcome, Outcome::Stuck(Stuck::Other)),
        "{outcome:?}"
    );
}

/// The constructor of `Rows`, which the fixture declares with its family.
fn rows_of(fm: &Fm) -> CtorId {
    let signature = &fm.c.b.signature;
    let found = (0..signature.type_con_count())
        .map(lus_core::ids::TypeConId::new)
        .filter_map(|id| signature.type_con(id))
        .find(|decl| fm.c.b.text(decl.name) == "Rows");
    match found.map(|decl| decl.ctors.as_slice()) {
        Some(&[only]) => only,
        _ => panic!("the fixture has no `Rows`"),
    }
}

// ---- what `const` computes of memory ----------------------------------------------

/// What the strict evaluator of `const` gives for a call of the function
/// `id` of no binder, which gives a `u64` (`lang.md` 2.15).
fn computed(fm: &mut Fm, id: lus_core::ids::GlobalId) -> Result<Option<u64>, lus_kernel::Why> {
    use lus_kernel::strict::{self, Outcome};
    use lus_kernel::value::{Env, ValueKind};
    let mut scope = lus_core::testing::Scope::new();
    let term = fm.term(&mut scope, &call(E::Global(id), &[]));
    let ty = fm.term(&mut scope, &fm.u64());
    let info = fm.info();
    let mut kernel = lus_kernel::Kernel::new(&fm.c.b.store, &fm.c.b.signature, &info);
    let ty = lus_kernel::eval::eval(&mut kernel, &Env::new(), ty).map_err(|refusal| refusal.why)?;
    let context = lus_kernel::typing::Context::new();
    match strict::normalize(&mut kernel, &context, term, &ty).map_err(|refusal| refusal.why)? {
        Outcome::Value(value) => match value.kind() {
            ValueKind::Integer(_, number) => Ok(Some(*number)),
            other => panic!("no number: {other:?}"),
        },
        Outcome::Stuck(_) => Ok(None),
    }
}

#[test]
fn the_cell_of_a_field_that_mentions_another_is_read_and_written_at_its_some_type() {
    // `data: Rows(cap)` mentions `cap`, so its cell is of `(cap: 0 u64,
    // self: Rows(cap))`: a read gives the field as its `self`, with `cap`
    // left out erased and no cell (`lang.md` 2.3, 2.10), and a write puts
    // the field alone in the cell.
    let mut fm = Fm::new();
    let u = fm.u64();
    let buf = E::Con(fm.buf);
    let rows = rows_of(&fm);
    let rows_at = |n: u64| call(E::Ctor(rows), &[lit(n)]);
    let some = E::TupleTy(vec![
        ("#cap".to_string(), Written::Ghost, u.clone()),
        (
            "self".to_string(),
            Written::None,
            call(E::Global(fm.rows), &[v("#cap")]),
        ),
    ]);
    let value = call(E::Ctor(fm.buf_of), &[lit(3), rows_at(3)]);
    let at = of("x", 0);
    let data = field(at.clone(), 1);
    let start = [
        ("x", fm.cell_ty(buf.clone()), cell(buf.clone())),
        (
            "w",
            fm.written(buf.clone(), at.clone(), value.clone()),
            fm.write(buf.clone(), at.clone(), of("x", 1), value.clone()),
        ),
    ];
    let read = fm.read(some.clone(), data.clone(), lit(0), whole(), of("w", 0));
    let gives = fm.read_gives(some.clone(), data.clone(), lit(0), whole());
    let mut bindings = start.to_vec();
    bindings.push(("r", gives, read));
    let body = block(&bindings, of("r", 0));
    let outcome = run(&mut fm, &body, &some);
    let Outcome::Value(got) = &outcome else {
        panic!("{outcome:?}");
    };
    let ValueKind::Tuple(parts) = got.kind() else {
        panic!("{got:?}");
    };
    assert!(
        matches!(parts.as_slice(), [_, rows_value]
            if matches!(rows_value.kind(), ValueKind::Ctor(ctor, args)
                if *ctor == rows && args.first().and_then(word_of) == Some(3))),
        "{got:?}"
    );
    // A write of `(cap = 5, self = .Rows(5))` changes `data` and leaves
    // `cap`: the mend checks the two against each other, not the write.
    let written = tuple(some.clone(), &[lit(5), rows_at(5)]);
    let set = fm.set(some.clone(), data.clone(), lit(0), of("w", 0), written);
    let set_gives = fm.written(some.clone(), data, lit(0));
    let read = fm.read(buf.clone(), at.clone(), value.clone(), whole(), of("s", 0));
    let gives = fm.read_gives(buf.clone(), at, value, whole());
    let mut bindings = start.to_vec();
    bindings.push(("s", set_gives, set));
    bindings.push(("r", gives, read));
    let body = block(&bindings, of("r", 0));
    let outcome = run(&mut fm, &body, &buf);
    let Outcome::Value(got) = &outcome else {
        panic!("{outcome:?}");
    };
    let ValueKind::Ctor(ctor, fields) = got.kind() else {
        panic!("{got:?}");
    };
    assert_eq!(*ctor, fm.buf_of);
    assert!(
        matches!(fields.as_slice(), [cap, rows_value]
            if word_of(cap) == Some(3)
                && matches!(rows_value.kind(), ValueKind::Ctor(ctor, args)
                    if *ctor == rows && args.first().and_then(word_of) == Some(5))),
        "{got:?}"
    );
}

#[test]
fn a_local_cell_written_and_read_is_computed_by_const() {
    // `lang.md` 2.15: the checker runs code as the program would, with
    // memory of its own: the cell of a local among it.
    let (mut fm, id) = forms::local(Local::Kept);
    assert_eq!(computed(&mut fm, id), Ok(Some(7)));
}

/// ```text
/// fielded = function () -> u64 {
///     x = cell(Point);
///     w = write(x.at, x.access, .Point(1, 2));
///     c = cut(w.access);
///     s = set(x.at.x, .Init(1), c.x, 9);
///     m = mend(.Init(.Point(9, 2)), c.shell, s.access, c.y);
///     r = read(x.at, m);
///     done = end(x.frame, r.access);
///     r.got.x
/// };
/// ```
fn fielded() -> (Fm, lus_core::ids::GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.point);
    let point = |fm: &Fm, x: u64, y: u64| call(E::Ctor(fm.point_of), &[lit(x), lit(y)]);
    let first = point(&fm, 1, 2);
    let then = point(&fm, 9, 2);
    let at = forms::of("x", 0);
    let x_at = field(at.clone(), 0);
    let y_at = field(at.clone(), 1);
    let old = fm.init(ty.clone(), first.clone());
    let pieces = forms::tuple_ty(&[
        (
            "#shell",
            fm.shell(ty.clone(), at.clone(), old.clone(), whole()),
        ),
        (
            "#x",
            fm.access(u.clone(), x_at.clone(), fm.init(u.clone(), lit(1)), whole()),
        ),
        (
            "#y",
            fm.access(u.clone(), y_at, fm.init(u.clone(), lit(2)), whole()),
        ),
    ]);
    let new = fm.init(ty.clone(), then.clone());
    let bindings = [
        ("x", fm.cell_ty(ty.clone()), forms::cell(ty.clone())),
        (
            "w",
            fm.written(ty.clone(), at.clone(), first.clone()),
            fm.write(ty.clone(), at.clone(), forms::of("x", 1), first),
        ),
        ("c", pieces, forms::cut(forms::of("w", 0))),
        (
            "s",
            fm.written(u.clone(), x_at.clone(), lit(9)),
            fm.set(
                u.clone(),
                x_at,
                fm.init(u.clone(), lit(1)),
                forms::of("c", 1),
                lit(9),
            ),
        ),
        (
            "m",
            fm.access(ty.clone(), at.clone(), new.clone(), whole()),
            forms::mend(
                new,
                forms::of("c", 0),
                &[forms::of("s", 0), forms::of("c", 2)],
            ),
        ),
        (
            "r",
            fm.read_gives(ty.clone(), at.clone(), then.clone(), whole()),
            fm.read(ty.clone(), at, then, whole(), v("m")),
        ),
        (
            "done",
            fm.unit(),
            forms::end(forms::of("x", 2), forms::of("r", 2)),
        ),
    ];
    let body = block(&bindings, forms::proj(forms::of("r", 0), 0));
    let id = fm.acting("fielded", &[], u, body);
    (fm, id)
}

#[test]
fn a_field_of_a_local_record_written_through_a_cut_is_computed_by_const() {
    // `lang.md` 2.10, 2.15: the address of a field is a place inside the
    // cell of the record, the cut gives its pieces, and a write through the
    // place reaches that field, which the mend leaves in place.
    let (fm, _) = fielded();
    fm.accepted();
    let (mut fm, id) = fielded();
    assert_eq!(computed(&mut fm, id), Ok(Some(9)));
}

#[test]
fn a_view_of_a_cell_as_another_type_is_stuck_in_const() {
    // `lang.md` 2.15: a cell of the checker's memory holds a value and not
    // bytes, so `retype` has no equation there, and a `const` that reaches
    // it is stuck at it.
    // viewed = function () -> u64 {
    //     x = cell(u64); p = retype(x.at); done = end(x.frame, x.access); 7
    // };
    let mut fm = Fm::new();
    let u = fm.u64();
    let retype = fm.declare(
        "retype",
        &[plain("at", fm.ref_of(u.clone()))],
        fm.ref_of(u.clone()),
        lus_core::term::PiClass::Computed,
    );
    let bindings = [
        ("x", fm.cell_ty(u.clone()), forms::cell(u.clone())),
        (
            "p",
            fm.ref_of(u.clone()),
            call(E::Global(retype), &[forms::of("x", 0)]),
        ),
        (
            "done",
            fm.unit(),
            forms::end(forms::of("x", 2), forms::of("x", 1)),
        ),
    ];
    let body = block(&bindings, lit(7));
    let id = fm.acting("viewed", &[], u, body);
    assert_eq!(computed(&mut fm, id), Ok(None));
}
