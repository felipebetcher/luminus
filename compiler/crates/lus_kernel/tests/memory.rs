//! The built-in forms of memory on programs that keep the rules (`lang.md`
//! 0, 2.10, 2.11, 3.7): the kernel accepts each. The programs are built by
//! hand, and the same ones with one rule broken are refused beside the
//! other refusals.

#[allow(dead_code)]
#[path = "refuse/forms.rs"]
mod forms;

use forms::{
    E, Fm, Local, Point, Proof, Resource, TwoCells, block, call, field, half, lit, plain, v, whole,
};
use lus_core::store::Evidence;
use lus_core::term::{SortClass, Written};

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
    let address = || E::ValueRef(Box::new(lit(20)));
    fm.function("address", &[], fm.ref_of(u.clone()), address());
    let place = fm.ref_of(u.clone());
    let same = fm.eq(place.clone(), address(), address());
    fm.fact("same", same, fm.refl(place, address()));
    let content = fm.init(u.clone(), lit(20));
    let frozen = call(E::Global(fm.c.frozen), &[u, address(), content]);
    fm.fact("frozen", frozen, E::ValueFrozen(Box::new(lit(20))));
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
fn a_local_cell_written_and_read_is_computed_by_const() {
    // `lang.md` 2.15: the checker runs code as the program would, with
    // memory of its own: the cell of a local among it.
    let (mut fm, id) = forms::local(Local::Kept);
    assert_eq!(computed(&mut fm, id), Ok(Some(7)));
}
