//! The built-in forms of memory (`lang.md` 0, 2.10, 2.11, 3.7): each rule
//! of a form, broken once. The program with the rule kept is accepted beside
//! the other programs that keep them.

use lus_core::ids::GlobalId;
use lus_core::library::{Found, Known};
use lus_core::store::Evidence;
use lus_core::term::{InPlace, MatchData, PiClass, Term, Written};
use lus_core::testing::{Arm, Scope};
use lus_kernel::Why;

use crate::forms::{
    self, E, Fm, Given, Local, Point, Proof, Resource, Tracked, TwoCells, block, call, cell, cut,
    end, field, fields, frame, ghost, half, here, lit, mend, of, plain, tuple, tuple_ty, v, whole,
};

// ---- the cell of a local ------------------------------------------------------

#[test]
fn a_read_with_an_access_already_used_is_refused() {
    let (fm, id) = forms::local(Local::AccessUsedAgain);
    fm.refused(id, Why::Marks);
}

#[test]
fn a_read_of_a_cell_that_is_empty_is_refused() {
    // `Full(content)` is proved by `.Full(value)`, which is a proof only of
    // a content that is `.Initialized(value)`.
    let (fm, id) = forms::local(Local::ReadEmpty);
    fm.refused(id, Why::Mismatch);
}

#[test]
fn the_end_of_a_cell_at_a_part_below_1_is_refused() {
    let (fm, id) = forms::local(Local::EndedBelowWhole);
    fm.refused(id, Why::Whole);
}

#[test]
fn the_end_of_a_cell_that_holds_a_resource_is_refused() {
    let (fm, id) = forms::resource(Resource::Left);
    fm.refused(id, Why::Dies);
}

#[test]
fn a_frame_mark_used_outside_an_end_is_refused() {
    let (fm, id) = forms::local(Local::MarkOutsideAnEnd);
    fm.refused(id, Why::FrameMark);
}

#[test]
fn a_frame_mark_used_twice_is_refused() {
    let (fm, id) = forms::local(Local::MarkUsedTwice);
    fm.refused(id, Why::Marks);
}

#[test]
fn a_frame_mark_dropped_is_refused() {
    let (fm, id) = forms::local(Local::MarkDropped);
    fm.refused_for(id, Why::Marks);
}

#[test]
fn an_end_with_the_access_of_another_cell_is_refused() {
    let (fm, id) = forms::two_cells(TwoCells::AccessOfTheOther);
    fm.refused(id, Why::Mismatch);
}

#[test]
fn an_end_with_a_frame_mark_that_no_cell_gave_is_refused() {
    // end = function (at: Pointer(u64), mark: Frame(at), access: Access(at, .Uninitialized)) -> Unit {
    //     end(mark, access)
    // };
    let mut fm = Fm::new();
    let u = fm.u64();
    let params = [
        plain("at", fm.ref_of(u.clone())),
        plain("mark", frame(v("at"))),
        plain(
            "access",
            fm.access(u.clone(), v("at"), fm.uninit(u), whole()),
        ),
    ];
    let body = end(here(v("mark")), v("access"));
    let id = fm.acting("end", &params, fm.unit(), body);
    fm.refused(id, Why::FrameMark);
}

#[test]
fn the_binder_of_a_cell_used_whole_is_refused() {
    // The frame mark would leave with the tuple.
    let mut fm = Fm::new();
    let u = fm.u64();
    let cell_ty = fm.cell_ty(u.clone());
    let bindings = [
        ("x", cell_ty.clone(), cell(u)),
        ("y", cell_ty, here(v("x"))),
    ];
    let body = block(&bindings, end(of("y", 2), of("y", 1)));
    let id = fm.acting("whole", &[], fm.unit(), body);
    fm.refused(id, Why::FrameMark);
}

#[test]
fn a_cell_that_no_binding_binds_is_refused() {
    // The cell is given to a function, with its frame mark, which only the
    // end of that cell takes, in the body of its binding (`lang.md` 2.10).
    let mut fm = Fm::new();
    let u = fm.u64();
    let cell_ty = fm.cell_ty(u.clone());
    let take = fm.declare(
        "take",
        &[plain("made", cell_ty)],
        fm.unit(),
        PiClass::Computed,
    );
    // It takes a value used once, so it is an action.
    fm.action(take);
    let body = call(E::Global(take), &[here(cell(u))]);
    let id = fm.acting("give", &[], fm.unit(), body);
    fm.refused(id, Why::FrameMark);
}

#[test]
fn a_cell_of_a_type_that_is_not_in_the_program_is_refused() {
    let mut fm = Fm::new();
    let part = E::Closed(fm.c.part_ty);
    let bindings = [("x", fm.cell_ty(part.clone()), here(cell(part)))];
    let body = block(&bindings, end(of("x", 2), of("x", 1)));
    let id = fm.acting("erased", &[], fm.unit(), body);
    fm.refused(id, Why::Cell);
}

#[test]
fn a_cell_bound_in_an_erased_function_is_refused() {
    // same = function (n: u64) -> Eq(n, n) { x = cell(u64); .Reflexivity };
    let mut fm = Fm::new();
    let u = fm.u64();
    let bindings = [("x", fm.cell_ty(u.clone()), here(cell(u.clone())))];
    let body = block(&bindings, fm.refl(u.clone(), v("n")));
    let result = fm.eq(u.clone(), v("n"), v("n"));
    let id = fm.lemma("same", &[plain("n", u)], result, body);
    fm.action(id);
    fm.refused(id, Why::Action);
}

#[test]
fn a_function_that_binds_a_cell_and_is_said_to_be_no_action_is_refused() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let bindings = [("x", fm.cell_ty(u.clone()), cell(u))];
    let body = block(&bindings, end(of("x", 2), of("x", 1)));
    let id = fm.function("quiet", &[], fm.unit(), body);
    fm.refused_for(id, Why::Actions(id));
}

// ---- a part that is whole by a proof --------------------------------------------

#[test]
fn a_cast_along_an_equation_of_parts_with_a_wrong_certificate_is_refused() {
    let (fm, id) = forms::whole_by_proof(Proof::Wrong);
    fm.refused(id, Why::Evidence);
}

#[test]
fn a_cast_along_an_equation_of_parts_that_no_hypothesis_gives_is_refused() {
    let (fm, id) = forms::whole_by_proof(Proof::NoHypothesis);
    fm.refused(id, Why::Evidence);
}

#[test]
fn a_cast_whose_family_mentions_a_value_that_holds_a_token_is_accepted() {
    // `lang.md` 2.5, 3.8: the family `function (x) { Access(p, old, x) }`
    // captures `old`, held at `ghost`. The token of a `Keeper` is not objective,
    // but held at `ghost` it is no resource and gives no fact.
    let (mut fm, _) = forms::whole_by_proof(Proof::Right);
    fm.c.b.signature.set_objective(fm.heap_token, false);
    fm.accepted();
}

// ---- the address of a field ---------------------------------------------------

/// `address = function (at: Pointer(u64), p: Pointer(Held(at))) -> Pointer(u64) { p.<field>.pointer };`
fn address(number: u32) -> (Fm, lus_core::ids::GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let held = call(E::Con(fm.held), &[v("at")]);
    let params = [
        plain("at", fm.ref_of(u.clone())),
        plain("p", fm.ref_of(held)),
    ];
    let body = here(field(v("p"), number));
    let id = fm.function("address", &params, fm.ref_of(u), body);
    (fm, id)
}

#[test]
fn the_address_of_an_erased_field_is_refused() {
    address(0).0.accepted();
    let (fm, id) = address(1);
    fm.refused(id, Why::Cell);
}

#[test]
fn the_address_of_a_tracked_field_is_refused() {
    let (fm, id) = address(2);
    fm.refused(id, Why::Cell);
}

#[test]
fn the_address_of_a_field_that_the_record_has_not_is_refused() {
    let (fm, id) = address(3);
    fm.refused(id, Why::Cell);
}

#[test]
fn the_address_of_a_field_of_what_is_no_record_is_refused() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let params = [plain("p", fm.ref_of(u.clone()))];
    let id = fm.function("inside", &params, fm.ref_of(u), here(field(v("p"), 0)));
    fm.refused(id, Why::Cell);
}

#[test]
fn the_cell_of_a_field_that_mentions_another_is_not_a_cell_of_the_field_alone() {
    // data = function (p: Pointer(Buf), cap: u64) -> Pointer(Rows(cap)) { p.data.ref };
    let mut fm = Fm::new();
    let u = fm.u64();
    let params = [plain("p", fm.ref_of(E::Con(fm.buf))), plain("capacity", u)];
    let result = fm.ref_of(call(E::Global(fm.rows), &[v("capacity")]));
    let bindings = [("at", result.clone(), here(field(v("p"), 1)))];
    let id = fm.function("data", &params, result, block(&bindings, v("at")));
    fm.refused(id, Why::Mismatch);
}

// ---- the cut and the mend -----------------------------------------------------

#[test]
fn a_mend_with_its_pieces_in_another_order_is_refused() {
    let (fm, id) = forms::point(whole(), Point::PiecesSwapped);
    fm.refused(id, Why::Mend);
}

#[test]
fn a_mend_with_the_access_of_one_field_for_another_is_refused() {
    let (fm, id) = forms::point(whole(), Point::OneFieldTwice);
    fm.refused(id, Why::Mend);
}

#[test]
fn a_mend_with_a_field_at_another_part_than_the_shell_is_refused() {
    let (fm, id) = forms::point(half(), Point::AnotherPart);
    fm.refused(id, Why::Mend);
    let (fm, id) = forms::point(whole(), Point::AnotherPart);
    fm.refused(id, Why::Mend);
}

#[test]
fn a_mend_below_part_1_with_a_field_that_holds_another_content_is_refused() {
    // The content named is the one of the shell, and a field holds another.
    let (fm, id) = forms::point(half(), Point::AnotherContent);
    fm.refused(id, Why::Mend);
    // The content named is the one the fields hold, and the shell has
    // another: only the whole access changes what a record holds.
    let (fm, id) = forms::point(half(), Point::AnotherWhole);
    fm.refused(id, Why::Whole);
    let (fm, id) = forms::point(v("q"), Point::AnotherWhole);
    fm.refused(id, Why::Whole);
}

#[test]
fn a_mend_takes_back_the_token_its_shell_names() {
    forms::given_back(Tracked::Answer, Given::Its).0.accepted();
    forms::given_back(Tracked::Gate, Given::Its).0.accepted();
    forms::given_back(Tracked::Access, Given::Its).0.accepted();
}

#[test]
fn a_mend_that_gives_another_token_of_the_type_for_the_shells_is_refused() {
    // A `.Pending` given back where the cut gave out a `.Read` holds
    // `.Pending`, so the content of the shell is not what the record holds
    // (`lang.md` 2.10).
    let (fm, id) = forms::given_back(Tracked::Answer, Given::Another);
    fm.refused(id, Why::Mend);
}

#[test]
fn a_mend_whose_content_holds_the_token_it_is_given_passes() {
    forms::given_back(Tracked::Answer, Given::AnotherNamed)
        .0
        .accepted();
    forms::given_back(Tracked::Gate, Given::AnotherNamed)
        .0
        .accepted();
}

#[test]
fn a_mend_that_gives_the_token_of_an_earlier_cut_is_refused() {
    // Each cut gives a new token, and its shell names that one only.
    let (fm, id) = forms::given_back(Tracked::Answer, Given::Stale);
    fm.refused(id, Why::Mend);
    forms::given_back(Tracked::Answer, Given::Fresh)
        .0
        .accepted();
}

#[test]
fn a_token_of_a_type_a_parameter_fills_in_is_not_fixed_by_its_type() {
    // `K.Gate(0)` names no `external` former: two tokens of it may differ,
    // as two `A.Owned` of an allocator may (`lang.md` 2.10).
    let (fm, id) = forms::given_back(Tracked::Gate, Given::Another);
    fm.refused(id, Why::Mend);
}

#[test]
fn an_access_given_back_for_the_one_the_cut_gave_out_passes() {
    // An `Access` is all its type says: any access of that type is the one
    // the shell names.
    forms::given_back(Tracked::Access, Given::Another)
        .0
        .accepted();
}

#[test]
fn a_tuple_of_tokens_each_fixed_by_its_type_is_fixed_by_its_type() {
    forms::given_back(Tracked::Tuple, Given::Its).0.accepted();
    forms::given_back(Tracked::Tuple, Given::Another)
        .0
        .accepted();
}

#[test]
fn a_mend_whose_dependent_fields_do_not_agree_is_refused() {
    let (fm, id) = forms::grow(false);
    fm.refused(id, Why::Mend);
}

#[test]
fn a_mend_whose_content_is_ill_typed_in_an_erased_field_is_refused() {
    let (fm, id) = forms::tagged(6);
    fm.refused(id, Why::Mismatch);
}

/// ```text
/// stuck = function (p: Pointer(Point), held: ghost Content(Point), access: Access(p, held))
///     -> Access(p, held) {
///     c = cut(access);
///     mend(held, c.shell)
/// };
/// ```
#[test]
fn a_cut_of_a_content_that_is_neither_empty_nor_full_is_refused() {
    let mut fm = Fm::new();
    let ty = E::Con(fm.point);
    let whole_access = fm.access(ty.clone(), v("p"), v("held"), whole());
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ghost("held", fm.content(ty.clone())),
        plain("access", whole_access.clone()),
    ];
    let pieces = tuple_ty(&[("#shell", fm.shell(ty, v("p"), v("held"), whole(), &[]))]);
    let bindings = [("c", pieces, here(cut(v("access"))))];
    let body = block(&bindings, mend(v("held"), of("c", 0), &[]));
    let id = fm.acting("stuck", &params, whole_access, body);
    fm.refused(id, Why::Cut);
}

#[test]
fn a_cut_of_an_access_to_what_is_no_record_is_refused() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let whole_access = fm.access(u.clone(), v("p"), fm.uninit(u.clone()), whole());
    let params = [
        plain("p", fm.ref_of(u.clone())),
        plain("access", whole_access.clone()),
    ];
    let shell = fm.shell(u.clone(), v("p"), fm.uninit(u.clone()), whole(), &[]);
    let bindings = [("c", tuple_ty(&[("#shell", shell)]), here(cut(v("access"))))];
    let body = block(&bindings, mend(fm.uninit(u), of("c", 0), &[]));
    let id = fm.acting("word", &params, whole_access, body);
    fm.refused(id, Why::Cut);
}

#[test]
fn a_cut_below_part_1_of_a_content_that_holds_a_token_with_no_part_is_refused() {
    let (fm, id) = forms::keeper(half());
    fm.refused(id, Why::NoPart);
    let (fm, id) = forms::keeper(v("q"));
    fm.refused(id, Why::NoPart);
}

#[test]
fn a_stake_comes_out_of_a_cut_below_part_1_scaled_by_the_part_of_the_cell() {
    // A `Stake` has a part (`lang.md` 2.10, 3.7), as an `Access` has. Below
    // part 1 it is `part_product(part, 1)`, as the fixture writes it: its
    // `part_product` has no body.
    let part_of = Fm::new().c.part_of;
    let product = |outer: E, inner: E| call(E::Global(part_of), &[outer, inner]);
    let (fm, _) = forms::staked(whole(), whole());
    fm.accepted();
    let (fm, _) = forms::staked(half(), product(half(), whole()));
    fm.accepted();
    let (fm, _) = forms::staked(E::Part(1, 4), product(E::Part(2, 8), whole()));
    fm.accepted();
    let (fm, id) = forms::staked(half(), whole());
    fm.refused(id, Why::Mismatch);
}

#[test]
fn a_tracked_field_that_comes_out_below_part_1_at_its_own_part_is_refused() {
    let (fm, id) = forms::open(half(), whole());
    fm.refused(id, Why::Mismatch);
}

#[test]
fn a_cut_bound_in_an_erased_binding_is_refused() {
    // same = function (p: Pointer(Point), old: ghost Point, access: ghost Access(p, old)) -> Eq(p, p) {
    //     c = cut(access); .Reflexivity
    // };
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.point);
    let old = fm.init(ty.clone(), v("old"));
    let piece = |fm: &Fm, number| {
        fm.access(
            u.clone(),
            field(v("p"), number),
            fm.init(u.clone(), of("old", number)),
            whole(),
        )
    };
    let pieces = tuple_ty(&[
        ("#x", piece(&fm, 0)),
        ("#y", piece(&fm, 1)),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), whole(), &[]),
        ),
    ]);
    let address = fm.ref_of(ty.clone());
    let params = [
        plain("p", address.clone()),
        ghost("old", ty.clone()),
        ghost("access", fm.access(ty, v("p"), old, whole())),
    ];
    let bindings = [("c", pieces, here(cut(v("access"))))];
    let body = block(&bindings, fm.refl(address.clone(), v("p")));
    let result = fm.eq(address, v("p"), v("p"));
    let id = fm.lemma("same", &params, result, body);
    fm.refused(id, Why::Action);
}

// ---- parts ---------------------------------------------------------------------

/// `id = function (p: Pointer(u64), held: ghost Content(u64), access: Access(p, held, <taken>))
///     -> Access(p, held, <given>) { access };`
fn parts(taken: E, given: E) -> (Fm, lus_core::ids::GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let params = [
        plain("p", fm.ref_of(u.clone())),
        ghost("held", fm.content(u.clone())),
        plain("access", fm.access(u.clone(), v("p"), v("held"), taken)),
    ];
    let result = fm.access(u, v("p"), v("held"), given);
    let id = fm.acting("id", &params, result, here(v("access")));
    (fm, id)
}

#[test]
fn two_part_literals_are_one_part_only_when_their_fractions_are_equal() {
    parts(E::Part(2, 4), half()).0.accepted();
    parts(E::Part(3, 3), whole()).0.accepted();
    let (fm, id) = parts(E::Part(2, 3), half());
    fm.refused_for(id, Why::Mismatch);
}

// ---- `Splits` ------------------------------------------------------------------

/// `claim: Splits(ty) = _;`, decided by looking at `ty`.
fn claim(ty: impl Fn(&Fm) -> E) -> (Fm, lus_core::ids::GlobalId) {
    let mut fm = Fm::new();
    let ty = ty(&fm);
    let hole = fm.splits(ty.clone(), Some(forms::HERE));
    let goal = call(E::Global(fm.c.splits), &[ty]);
    let id = fm.fact("claim", goal, hole);
    (fm, id)
}

#[test]
fn splits_claimed_of_a_type_that_holds_a_token_with_no_part_is_refused() {
    claim(|fm| E::Con(fm.point)).0.accepted();
    claim(|fm| E::Con(fm.buf)).0.accepted();
    let (fm, id) = claim(|fm| E::Con(fm.keeper));
    fm.refused(id, Why::Evidence);
    let (fm, id) = claim(|fm| E::Global(fm.heap_token));
    fm.refused(id, Why::Evidence);
}

#[test]
fn splits_of_an_access_is_splits_of_what_its_cell_holds() {
    // An access to a cell of `Keeper`, whose content holds a `Heap`.
    let (fm, id) = claim(|fm| {
        tuple_ty(&[
            ("#at", fm.ref_of(E::Con(fm.keeper))),
            ("#held", fm.content(E::Con(fm.keeper))),
            (
                "#access",
                fm.access(E::Con(fm.keeper), v("#at"), v("#held"), whole()),
            ),
        ])
    });
    fm.refused(id, Why::Evidence);
    claim(|fm| {
        tuple_ty(&[
            ("#at", fm.ref_of(E::Con(fm.point))),
            ("#held", fm.content(E::Con(fm.point))),
            (
                "#access",
                fm.access(E::Con(fm.point), v("#at"), v("#held"), whole()),
            ),
        ])
    })
    .0
    .accepted();
}

#[test]
fn splits_of_a_type_variable_is_decided_only_by_its_sort_or_a_fact_in_scope() {
    // generic = function (T: <sort>) -> Splits(T) { _ };
    let generic = |sort: lus_core::term::SortClass| {
        let mut fm = Fm::new();
        let sort = E::Closed(fm.c.b.sort_of(sort));
        let goal = call(E::Global(fm.c.splits), &[v("T")]);
        let locals = [plain("T", sort)];
        let hole = fm.decided(&locals, goal.clone(), Evidence::Splits, Some(forms::HERE));
        let body = call(hole, &[v("T")]);
        let id = fm.lemma("generic", &locals, goal, body);
        (fm, id)
    };
    generic(lus_core::term::SortClass::Many).0.accepted();
    generic(lus_core::term::SortClass::Zero).0.accepted();
    let (fm, id) = generic(lus_core::term::SortClass::Any);
    fm.refused_for(id, Why::Evidence);
    let (fm, id) = generic(lus_core::term::SortClass::Tracked);
    fm.refused_for(id, Why::Evidence);
}

// ---- a string literal ----------------------------------------------------------

#[test]
fn the_fact_of_one_string_literal_is_no_fact_of_another() {
    let mut fm = Fm::new();
    let text = E::Closed(fm.c.str_ty);
    let frozen = |fm: &Fm, literal: &str, bytes: &str| {
        let content = fm.init(text.clone(), E::Bytes(bytes.to_string()));
        call(
            E::Global(fm.c.frozen),
            &[text.clone(), E::Str(literal.to_string()), content],
        )
    };
    let goal = frozen(&fm, "hello", "hello");
    fm.fact("kept", goal, E::Frozen("hello".to_string()));
    fm.accepted();
    let goal = frozen(&fm, "hello", "world");
    let id = fm.fact("bytes", goal, here(E::Frozen("hello".to_string())));
    fm.refused(id, Why::Mismatch);
}

// ---- the address of a constant -------------------------------------------------

/// `Frozen(T, c.pointer, .Initialized(value))` with `c: u64` a constant.
fn frozen_constant(fm: &Fm, constant: GlobalId, value: E) -> E {
    let content = fm.init(fm.u64(), value);
    call(
        E::Global(fm.c.frozen),
        &[fm.u64(), E::ConstantRef(constant), content],
    )
}

#[test]
fn the_fact_of_one_constant_is_no_fact_of_another() {
    let mut fm = Fm::new();
    let limit = fm.value("limit", fm.u64(), lit(20));
    let other = fm.value("other", fm.u64(), lit(21));
    let goal = frozen_constant(&fm, limit, E::Global(limit));
    fm.fact("kept", goal, E::ConstantFrozen(limit));
    fm.accepted();
    // The address of `other` is not the address of `limit`.
    let goal = frozen_constant(&fm, other, E::Global(limit));
    let id = fm.fact("address", goal, here(E::ConstantFrozen(limit)));
    fm.refused(id, Why::Mismatch);
}

#[test]
fn the_fact_of_a_constant_says_what_the_constant_holds() {
    let mut fm = Fm::new();
    let limit = fm.value("limit", fm.u64(), lit(20));
    let goal = frozen_constant(&fm, limit, lit(21));
    let id = fm.fact("content", goal, here(E::ConstantFrozen(limit)));
    fm.refused(id, Why::Mismatch);
}

#[test]
fn a_function_is_no_constant_with_an_address() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let twenty = fm.function("twenty", &[], u.clone(), lit(20));
    let result = fm.ref_of(E::Pi(Vec::new(), Box::new(u)));
    let id = fm.function("at", &[], result, here(E::ConstantRef(twenty)));
    fm.refused(id, Why::Mismatch);
}

#[test]
fn an_erased_definition_is_no_constant_with_an_address() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let same = fm.eq(u.clone(), lit(1), lit(1));
    let proof = fm.fact("proof", same.clone(), fm.refl(u, lit(1)));
    let id = fm.function("at", &[], fm.ref_of(same), here(E::ConstantRef(proof)));
    fm.refused(id, Why::Class);
}

/// A value that runs has no place in static data: only a value form in each
/// copy of the body does (`lang.md` 2.15).
#[test]
fn the_address_of_a_runtime_value_is_no_closed_value() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let id = fm.function(
        "address",
        &[plain("x", u.clone())],
        fm.ref_of(u.clone()),
        here(E::ValueRef(Box::new(u), Box::new(v("x")))),
    );
    fm.refused(id, Why::Const);
}

/// The fact of the address of a closed value says what that value is.
#[test]
fn the_fact_of_a_closed_value_says_what_it_holds() {
    let mut fm = Fm::new();
    let u = fm.u64();
    let content = fm.init(u.clone(), lit(21));
    let address = E::ValueRef(Box::new(u.clone()), Box::new(lit(20)));
    let goal = call(E::Global(fm.c.frozen), &[u.clone(), address, content]);
    let frozen = E::ValueFrozen(Box::new(u), Box::new(lit(20)));
    let id = fm.fact("content", goal, here(frozen));
    fm.refused(id, Why::Mismatch);
}

#[test]
fn the_bytes_of_a_string_literal_are_no_address() {
    let mut fm = Fm::new();
    let text = E::Closed(fm.c.str_ty);
    let id = fm.fact(
        "bytes",
        fm.ref_of(text),
        here(E::Bytes("hello".to_string())),
    );
    fm.refused(id, Why::Mismatch);
}

#[test]
fn a_literal_that_is_no_part_stands_for_no_part() {
    let (fm, id) = parts(here(lit(1)), whole());
    fm.refused(id, Why::Mismatch);
}

// ---- a tracked function --------------------------------------------------------

#[test]
fn a_cell_bound_in_a_tracked_function_is_refused() {
    // A tracked function emits no code, and has no frame.
    let mut fm = Fm::new();
    let u = fm.u64();
    let bindings = [("x", fm.cell_ty(u.clone()), here(cell(u)))];
    let body = block(&bindings, end(of("x", 2), of("x", 1)));
    let id = fm.tracked("framed", &[], fm.unit(), body);
    fm.refused(id, Why::Action);
}

// ---- value parameters, bytes in code -------------------------------------------

#[test]
fn splits_reads_a_type_again_where_a_value_parameter_differs() {
    // Foo = type (p: (T: Type)) { Foo(x: p.T, next: Foo((Heap))) };
    // claim: Splits(Foo((u64))) = _;
    let mut fm = Fm::new();
    let sort = E::Closed(fm.c.b.sort());
    let pack = tuple_ty(&[("#T", sort)]);
    let own = lus_core::ids::TypeConId::new(fm.c.b.signature.type_con_count());
    let of_type = |ty: E| call(E::Con(own), &[forms::tuple(pack.clone(), &[ty])]);
    let (foo, _) = fm.record(
        "Foo",
        &[ghost("p", pack.clone())],
        &[
            plain("x", of("p", 0)),
            plain("next", of_type(E::Global(fm.heap_token))),
        ],
    );
    assert_eq!(foo, own);
    let goal = call(E::Global(fm.c.splits), &[of_type(fm.u64())]);
    let hole = fm.splits(of_type(fm.u64()), Some(forms::HERE));
    let id = fm.fact("claim", goal, hole);
    fm.refused(id, Why::Evidence);
}

#[test]
fn the_bytes_of_a_string_literal_in_code_are_refused() {
    let mut fm = Fm::new();
    let text = E::Closed(fm.c.str_ty);
    let id = fm.function("bytes", &[], text, here(E::Bytes("hello".to_string())));
    fm.refused(id, Why::ErasedUse);
}

// ---- a form whose place states no type ----------------------------------------------

/// The pieces the cut of an access to a `Buf` at `p` that holds `old` gives
/// (`lang.md` 2.10): the access to the cell of `capacity`, the access to the
/// cell of `data`, whose type mentions `capacity` and so is a some-type, and the
/// shell. With `swapped` the two accesses stand in the other order.
fn pieces_of_a_buf(fm: &Fm, swapped: bool) -> E {
    let u = fm.u64();
    let ty = E::Con(fm.buf);
    let cell_ty = E::TupleTy(vec![
        ("#capacity".to_string(), Written::Ghost, u.clone()),
        (
            "self".to_string(),
            Written::None,
            call(E::Global(fm.rows), &[v("#capacity")]),
        ),
    ]);
    let old = fm.init(ty.clone(), v("old"));
    let held = tuple(cell_ty.clone(), &[of("old", 0), of("old", 1)]);
    let held = fm.init(cell_ty.clone(), held);
    let cap = fm.access(
        u.clone(),
        field(v("p"), 0),
        fm.init(u, of("old", 0)),
        whole(),
    );
    let data = fm.access(cell_ty, field(v("p"), 1), held, whole());
    let shell = fm.shell(ty, v("p"), old, whole(), &[]);
    if swapped {
        tuple_ty(&[("#data", data), ("#capacity", cap), ("#shell", shell)])
    } else {
        tuple_ty(&[("#capacity", cap), ("#data", data), ("#shell", shell)])
    }
}

/// `split = function (p: Pointer(Buf), old: ghost Buf, access: Access(p, old)) ->
/// <pieces> { <body> }`.
fn over_a_buf(result: fn(&Fm) -> E, body: E) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let ty = E::Con(fm.buf);
    let old = fm.init(ty.clone(), v("old"));
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty.clone()),
        plain("access", fm.access(ty, v("p"), old, whole())),
    ];
    let result = result(&fm);
    let id = fm.acting("split", &params, result, body);
    (fm, id)
}

#[test]
fn a_cut_that_is_the_body_of_a_function_gives_the_pieces_of_its_record() {
    // No binding states the type of the cut: what a cut gives is read off
    // the access it takes (`lang.md` 2.10).
    let (fm, _) = over_a_buf(|fm| pieces_of_a_buf(fm, false), cut(v("access")));
    fm.accepted();
}

#[test]
fn a_cut_that_is_the_body_of_a_function_gives_its_pieces_in_the_order_of_the_fields() {
    let (fm, id) = over_a_buf(|fm| pieces_of_a_buf(fm, true), cut(v("access")));
    fm.refused_for(id, Why::Mismatch);
}

#[test]
fn a_cut_is_no_function_to_call() {
    let (fm, id) = over_a_buf(
        |fm| pieces_of_a_buf(fm, false),
        here(call(cut(v("access")), &[])),
    );
    fm.refused(id, Why::Arity);
}

/// `data_at = function (p: Pointer(Buf)) -> Pointer(<cell>) { p.data.pointer }`: the
/// cell of `data` holds a `Rows(c)` at any `c`, the type of the field with
/// `capacity` left out (`lang.md` 2.3, 2.10): the tuple type of `capacity`, erased,
/// and of the value, whose name `value` is. With no name the result says
/// that the cell holds a `Rows(0)`.
fn address_of_a_dependent_field(value: Option<&str>) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let rows = |of: E| call(E::Global(fm.rows), &[of]);
    let cell_ty = match value {
        Some(value) => E::TupleTy(vec![
            ("#capacity".to_string(), Written::Ghost, u),
            (value.to_string(), Written::None, rows(v("#capacity"))),
        ]),
        None => rows(lit(0)),
    };
    let params = [plain("p", fm.ref_of(E::Con(fm.buf)))];
    let result = fm.ref_of(cell_ty);
    let id = fm.function("data_at", &params, result, field(v("p"), 1));
    (fm, id)
}

#[test]
fn the_address_of_a_dependent_field_that_is_the_body_of_a_function_passes() {
    address_of_a_dependent_field(Some("self")).0.accepted();
}

#[test]
fn the_address_of_a_dependent_field_is_no_address_of_the_field_at_one_value() {
    let (fm, id) = address_of_a_dependent_field(None);
    fm.refused_for(id, Why::Mismatch);
}

#[test]
fn a_tuple_type_whose_value_is_not_named_self_is_a_record_and_no_some_type() {
    // A some-type is told by the name of its value, `self`, which no source
    // writes (`lang.md` 2.3). `(capacity: ghost u64, data: Rows(capacity))` is a record
    // of two fields, whose cell is cut field by field, and the cell of
    // `data` is a cell of the some-type.
    let (fm, id) = address_of_a_dependent_field(Some("data"));
    fm.refused_for(id, Why::Mismatch);
}

/// `again = function (p: Pointer(Point), old: ghost Point, access: Access(p, old))
/// -> Access(p, old) { match cut(access) { (x, y, shell) { mend(old, shell,
/// x, y) } } }`. A branch has a hypothesis between its scrutinee and what it
/// matched (`lang.md` 2.6), and a cut stands in code only, so no type states
/// it: a cut that is taken apart is bound in front of its statement (2.7),
/// as `point` binds it, and the branch then speaks of the name.
#[test]
fn a_cut_taken_apart_where_it_stands_has_no_hypothesis_to_state() {
    let mut fm = Fm::new();
    let ty = E::Con(fm.point);
    let old = fm.init(ty.clone(), v("old"));
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty.clone()),
        plain(
            "access",
            fm.access(ty.clone(), v("p"), old.clone(), whole()),
        ),
    ];
    let result = fm.access(ty, v("p"), old.clone(), whole());
    let body = fields(
        cut(v("access")),
        result.clone(),
        &["x", "y", "shell"],
        mend(old, v("shell"), &[v("x"), v("y")]),
    );
    let id = fm.acting("again", &params, result, here(body));
    fm.refused(id, Why::Malformed);
    forms::point(whole(), Point::Same).0.accepted();
}

// ---- the goal of a decided hole ----------------------------------------------------

/// `lemma = function (token: ghost Heap, f: ghost function (x: u64) -> u64, h: 0
/// Eq(u64, <left>, <right>)) -> Splits(u64) { _ }`, where the hole is decided
/// in the scope `[token, f, h]`: its goal is the `Pi` over that scope to
/// `Splits(u64)`. The goal states a fact and nothing of it is in the program,
/// so each binder is only mentioned there, `token`, which is declared used
/// once, as the others (`lang.md` 1.2, 3.1). A call through `f` is a term in
/// it, and a call of an action is not (rule 6 of `lang.md` 1.3).
fn hole_over_a_scope(through_an_action: bool) -> (Fm, lus_core::ids::GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let heap = E::Global(fm.heap_token);
    let fun = E::Pi(
        vec![("x".to_string(), Written::None, u.clone())],
        Box::new(u.clone()),
    );
    // `act: function (heap: Heap) -> u64`, an action.
    let act = fm.declare(
        "act",
        &[plain("heap", heap.clone())],
        u.clone(),
        PiClass::Computed,
    );
    fm.action(act);
    let (left, right) = if through_an_action {
        (
            here(call(E::Global(act), &[v("token")])),
            call(E::Global(act), &[v("token")]),
        )
    } else {
        (call(v("f"), &[lit(1)]), call(v("f"), &[lit(1)]))
    };
    let same = fm.eq(u.clone(), left, right);
    let locals = [
        plain("token", heap.clone()),
        plain("f", fun.clone()),
        plain("h", same.clone()),
    ];
    let goal = call(E::Global(fm.c.splits), &[u]);
    let hole = fm.decided(&locals, goal.clone(), Evidence::Splits, Some(forms::HERE));
    let params = [ghost("token", heap), ghost("f", fun), ghost("h", same)];
    let body = call(hole, &[v("token"), v("f"), v("h")]);
    let id = fm.lemma("lemma", &params, goal, body);
    (fm, id)
}

#[test]
fn a_call_through_a_binder_of_the_scope_of_a_hole_is_a_term_in_its_goal() {
    hole_over_a_scope(false).0.accepted();
}

#[test]
fn a_call_of_an_action_in_the_goal_of_a_hole_is_no_term() {
    let (fm, id) = hole_over_a_scope(true);
    fm.refused_for(id, Why::Action);
}

// ---- the cell of a local while an invariant is open ------------------------------

/// ```text
/// framed = function () -> u64 {
///     key = open(0);          // gives an `Opened` of an `.Atomic` invariant
///     x = cell(u64);
///     done = end(x.frame, x.access);
///     shut = close(key);
///     0
/// };
/// ```
/// With `under`, the cell is made and ended while `key` is held, and the
/// cell is at `HERE`; without, after the close.
fn framed(under: bool) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let kind =
        fm.c.b
            .declare_type_of("Kind", &[], &[], Some(lus_core::ids::Class::Zero));
    let atomic = fm.c.b.declare_ctor(kind, "Atomic", &[], &[]);
    let u = fm.u64();
    let tracked = E::Closed(fm.c.b.sort_of(lus_core::term::SortClass::Tracked));
    let opened = fm.declare(
        "Opened",
        &[ghost("name", u.clone()), ghost("kind", E::Con(kind))],
        tracked,
        PiClass::Computed,
    );
    fm.set_kind(opened, lus_core::check::Kind::Erased);
    let key_ty = call(E::Global(opened), &[lit(0), E::Ctor(atomic)]);
    let open = fm.declare(
        "open",
        &[ghost("n", u.clone())],
        key_ty.clone(),
        PiClass::Tracked,
    );
    let close = fm.declare(
        "close",
        &[plain("key", key_ty.clone())],
        fm.unit(),
        PiClass::Tracked,
    );
    fm.action(open);
    fm.action(close);
    let builtins = fm.c.b.signature.builtins_mut();
    builtins.set(Known::InvariantOpened, Found::Global(opened));
    builtins.set(Known::InvariantKind, Found::Type(kind));
    builtins.set(Known::InvariantKindCtorAtomic, Found::Ctor(atomic));
    let made = if under {
        here(cell(u.clone()))
    } else {
        cell(u.clone())
    };
    let key = ("key", key_ty, call(E::Global(open), &[lit(0)]));
    let local = ("x", fm.cell_ty(u.clone()), made);
    let ended = ("done", fm.unit(), end(of("x", 2), of("x", 1)));
    let shut = ("shut", fm.unit(), call(E::Global(close), &[v("key")]));
    let bindings = if under {
        [key, local, ended, shut]
    } else {
        [key, shut, local, ended]
    };
    let body = block(&bindings, lit(0));
    let id = fm.acting("framed", &[], u, body);
    (fm, id)
}

#[test]
fn the_frame_of_a_local_cell_is_refused_while_an_atomic_invariant_is_open() {
    // `lang.md` 4.8, LUS4024: the cell of a local is made in the frame and
    // ended there, which runs.
    let (fm, id) = framed(true);
    fm.refused(id, Why::Atomic);
    framed(false).0.accepted();
}

// ---- a record whose constructor is not visible -------------------------------------

#[test]
fn a_record_is_cut_and_mended_only_where_its_constructor_is_visible() {
    // `lang.md` 2.9, 2.10, 4.1, LUS4022: `Point` is private to the module
    // that defines it. A function of that module cuts and mends its cell;
    // one of another module does not.
    use lus_core::signature::Visible;
    for (module, visible) in [(1, true), (2, false)] {
        let (mut fm, id) = forms::point(whole(), Point::Written);
        let point_of = fm.point_of;
        let signature = &mut fm.c.b.signature;
        assert!(
            signature
                .set_ctor_visible(point_of, Visible::Module(1))
                .is_ok()
        );
        assert!(signature.set_module(id, module).is_ok());
        if visible {
            fm.accepted();
        } else {
            fm.refused_for(id, Why::Hidden);
        }
    }
}

#[test]
fn the_address_of_a_field_is_taken_only_where_its_constructor_is_visible() {
    use lus_core::signature::Visible;
    for (module, visible) in [(1, true), (2, false)] {
        let (mut fm, id) = address(0);
        let held_of = fm.held_of;
        let signature = &mut fm.c.b.signature;
        assert!(
            signature
                .set_ctor_visible(held_of, Visible::Module(1))
                .is_ok()
        );
        assert!(signature.set_module(id, module).is_ok());
        if visible {
            fm.accepted();
        } else {
            fm.refused_for(id, Why::Hidden);
        }
    }
}

// ---- a `match` on an address -------------------------------------------------------

/// ```text
/// woken = function (p: Pointer(Seat), old: ghost Seat, access: Access(p, .Initialized(old)))
///     -> Access(p, .Initialized(old)) {
///     r = read(p, access);
///     match p {          // the tag read through r.access
///         .Woke(ticks) { r.access }
///         .Free { r.access }
///     }
/// };
/// ```
/// `Seat = type { Woke(ticks: u64), Free }`. The `match` takes apart `old`,
/// the value the access states the cell holds, and reads the tag through the
/// access it names: `access`, which the read took, when `stale` says so.
fn woken(stale: bool) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let word = fm.c.u64_ty;
    let ticks = fm.c.b.written(Written::None, "ticks", word);
    let seat = fm.c.b.declare_type("Seat", &[], &[]);
    let woke = fm.c.b.declare_ctor(seat, "Woke", &[ticks], &[]);
    let free = fm.c.b.declare_ctor(seat, "Free", &[], &[]);
    let ty = E::Con(seat);
    let old = fm.init(ty.clone(), v("old"));
    let result = fm.access(ty.clone(), v("p"), old, whole());
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty.clone()),
        plain("access", result.clone()),
    ];
    let given = of("r", 2);
    let named = match stale {
        true => v("access"),
        false => given.clone(),
    };

    // The `match` stands under the parameters and `r`. Each branch has the
    // hypothesis `Equal(Seat, old, .C(fields))` (`lang.md` 2.6).
    let mut scope = Scope::new();
    scope.push_all(&["p", "old", "access", "r"]);
    let depth = scope.len();
    let scrutinee = fm.term(&mut scope, &v("old"));
    scope.push("#scrutinee");
    let motive = fm.term(&mut scope, &result);
    scope.truncate(depth);
    let ctors: [(_, &[&str]); 2] = [(woke, &["ticks"]), (free, &[])];
    let mut bodies = Vec::with_capacity(ctors.len());
    let mut facts = Vec::with_capacity(ctors.len());
    for (ctor, names) in ctors {
        scope.push_all(names);
        let taken = match names {
            [] => E::Ctor(ctor),
            _ => call(
                E::Ctor(ctor),
                &names.iter().map(|name| v(name)).collect::<Vec<_>>(),
            ),
        };
        let fact = fm.eq(ty.clone(), v("old"), taken);
        facts.push(fm.term(&mut scope, &fact));
        scope.push("#same");
        bodies.push(fm.term(&mut scope, &given));
        scope.truncate(depth);
    }
    let arms: Vec<Arm> = ctors
        .iter()
        .zip(&bodies)
        .map(|(&(ctor, names), &body)| Arm {
            ctor: Some(ctor),
            names,
            body,
        })
        .collect();
    let mut matched =
        fm.c.b
            .match_full(scrutinee, Some(seat), "#scrutinee", motive, &arms, None);
    for (number, fact) in facts.into_iter().enumerate() {
        let same = fm.c.b.erased("#same", fact);
        matched = fm.c.b.with_hypotheses(matched, number, &[same]);
    }
    let at = fm.term(&mut scope, &v("p"));
    let access = fm.term(&mut scope, &here(named));
    let Some(Term::Match(made)) = fm.c.b.store.term(matched) else {
        panic!("match_full makes a match");
    };
    let Some(data) = fm.c.b.store.match_data(made) else {
        panic!("the store does not hold that match");
    };
    let place = Some(InPlace { at, access });
    let made = fm.c.b.store.add_match(MatchData { place, ..data });
    let matched = fm.c.b.add(Term::Match(made));

    let read = fm.read(ty.clone(), v("p"), v("old"), whole(), v("access"));
    let read_gives = fm.read_gives(ty, v("p"), v("old"), whole());
    let body = block(&[("r", read_gives, read)], E::Closed(matched));
    let id = fm.acting("woken", &params, result, body);
    (fm, id)
}

#[test]
fn a_match_on_an_address_through_an_access_a_read_took_is_refused() {
    // `lang.md` 2.6: the read took `access` and gave another token back.
    // What `access` states is what the cell held before the read.
    let (fm, id) = woken(true);
    fm.refused(id, Why::Marks);
}

#[test]
fn a_match_on_an_address_through_the_access_the_read_gave_back_passes() {
    woken(false).0.accepted();
}
