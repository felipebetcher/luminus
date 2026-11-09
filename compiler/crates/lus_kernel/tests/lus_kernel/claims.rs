//! Claims and the observational equality (`lang.md` 1.3 rule 4, 1.5): two
//! values of a claim, or of a type that is all there is of its values, are
//! one; a function whose type ends in a claim never unfolds; `Equal` stands
//! for what the type of its two sides computes; eta for tuples and
//! records. Each rule has a program the kernel accepts by it, and one
//! beside it that the rule does not reach.

use lus_kernel::{Kernel, Why};
use lus_term::ids::{Class, CtorId, GlobalId, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::signature::{GlobalKind, TypeConDecl};
use lus_term::term::{Binder, MatchData, PiClass, SortClass, Term};

use crate::fixture::Fx;

/// A `proposition type` of that name, with no parameter or index: a claim
/// (`lang.md` 1.3, rule 4), declared with the constructors `constructors`, each
/// with its fields.
fn claim(fx: &mut Fx, name: &str, ctors: &[(&str, Vec<Binder>)]) -> (TypeConId, Vec<CtorId>) {
    let name = fx.b.name(name);
    let params = fx.b.telescope(&[]);
    let indices = fx.b.telescope(&[]);
    let level = fx.b.level();
    let id = fx.b.signature.add_type_con(TypeConDecl {
        tags: Vec::new(),
        name,
        own_params: params,
        own_indices: indices,
        own_level: level,
        class: Some(Class::Zero),
        claim: true,
        ctors: Vec::new(),
        tagged: None,
    });
    let made = ctors
        .iter()
        .map(|(ctor, fields)| fx.b.declare_ctor(id, ctor, fields, &[]))
        .collect();
    (id, made)
}

/// `Either = proposition type { Left, Right }`: a claim of two constructors, so
/// two of its proofs are one by the claim alone, not by a single value.
fn either(fx: &mut Fx) -> (TypeConId, Vec<CtorId>) {
    claim(fx, "Either", &[("Left", Vec::new()), ("Right", Vec::new())])
}

/// `matched` with `of` written: the type of its scrutinee, a claim, where a
/// `match` on a proof reads it (`lang.md` 1.5), and the hypothesis each
/// branch owes (2.6).
fn on_a_proof(fx: &mut Fx, matched: TermId, of: TermId) -> TermId {
    let Some(Term::Match(id)) = fx.b.store.term(matched) else {
        panic!("a match");
    };
    let Some(data) = fx.b.store.match_data(id) else {
        panic!("the store holds the match");
    };
    let made = fx.b.store.add_match(MatchData {
        of: Some(of),
        respects: None,
        ..data
    });
    let term = fx.b.add_at(Term::Match(made), Origin::CHECKER);
    crate::fixture::with_eq(&mut fx.b, term, of)
}

/// `refl` of the fixture's `Equal`.
fn refl(fx: &Fx) -> CtorId {
    let eq = fx.b.signature.builtins().type_con(Known::PreludeEqual);
    let decl = eq.and_then(|eq| fx.b.signature.type_con(eq));
    match decl.and_then(|decl| decl.ctors.first().copied()) {
        Some(refl) => refl,
        None => panic!("the fixture has Equal and refl"),
    }
}

/// `Reflexivity(ty, value)`, at `HERE`: a proof of `Equal(ty, value, value)`.
fn refl_of(fx: &mut Fx, ty: TermId, value: TermId) -> TermId {
    let refl = refl(fx);
    let made = fx.ctor_app(refl, &[ty, value]);
    fx.here(made)
}

/// The kernel says yes to the program, or refuses `global` for `why`.
fn says(fx: Fx, global: GlobalId, accepted: bool, why: Why) {
    let info = fx.info();
    let case = fx.case(info, global);
    if accepted {
        case.accepted();
    } else {
        case.refused_for(why);
    }
}

/// `f: function (n: Natural, p: <second>) -> Natural`, declared, and `g = function
/// (n: Natural, p: <second>, q: <second>) -> Eq(Natural, f(n, p), f(n, q)) {
/// Reflexivity(Natural, f(n, p)) }`. The proof checks where `p` and `q` are one by
/// the declared type of the binder of `f` they are given to.
fn argument_of(second: impl Fn(&mut Fx) -> TermId) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let ty = second(&mut fx);
    let p = fx.erased("p", ty);
    let nat = fx.nat_ty();
    let f_ty = fx.b.pi(&[n, p], nat);
    let f = fx.declare("f", f_ty, None, GlobalKind::Extern, true);
    // The binders of `g`: `p` under [n], `q` under [n, p], whose `<second>`
    // names `n` one further out.
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let ty = second(&mut fx);
    let p = fx.erased("p", ty);
    let ty = second(&mut fx);
    let ty = shift_one(&mut fx, ty);
    let q = fx.erased("q", ty);
    // Under [n, p, q].
    let (n_at, p_at, q_at) = (fx.var(2), fx.var(1), fx.var(0));
    let left = fx.call(f, &[n_at, p_at]);
    let n_at = fx.var(2);
    let right = fx.call(f, &[n_at, q_at]);
    let nat = fx.nat_ty();
    let result = fx.eq_of(nat, left, right);
    let (n_at, p_at) = (fx.var(2), fx.var(1));
    let value = fx.call(f, &[n_at, p_at]);
    let nat = fx.nat_ty();
    let body = refl_of(&mut fx, nat, value);
    let g_ty = fx.b.pi(&[n, p, q], result);
    let body = fx.b.lam(&[n, p, q], body);
    let g = fx.define("g", g_ty, body, true);
    (fx, g)
}

/// `ty` with every free variable one further out: what a type written under
/// [n] reads under [n, p].
fn shift_one(fx: &mut Fx, ty: TermId) -> TermId {
    crate::fixture::shift(&mut fx.b, ty, 1)
}

#[test]
fn two_proofs_given_to_a_binder_of_a_claim_are_one() {
    // `Either` is a claim: `p` and `q` are one whichever proved it.
    let either_ty = std::cell::Cell::new(None);
    let (fx, g) = argument_of(|fx| {
        let id = match either_ty.get() {
            Some(id) => id,
            None => {
                let (id, _) = either(fx);
                either_ty.set(Some(id));
                id
            }
        };
        fx.b.type_con(id)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn two_numbers_given_to_a_binder_of_data_are_two() {
    // `Natural` is no claim: `f(n, p)` and `f(n, q)` differ.
    let (fx, g) = argument_of(|fx| fx.nat_ty());
    says(fx, g, false, Why::Mismatch);
}

/// `Box: function (n: Natural) -> <sort>`, declared, a former of `<sort>`, and
/// `use` of a `Box(n)`: `g` proves `Equal(Natural, use(n, a), use(n, b))` by
/// `Reflexivity`.
fn former_of(sort: SortClass) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let level = fx.b.level();
    let sort = fx.b.add(Term::Sort(level, sort));
    let box_ty = fx.b.pi(&[n], sort);
    let boxed = fx.declare("Box", box_ty, None, GlobalKind::Extern, true);
    // `use: function (n: Natural, t: 0 Box(n)) -> Natural`, then `g` over two
    // boxes of one `n`.
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_at = fx.var(0);
    let ty = fx.call(boxed, &[n_at]);
    let t = fx.erased("t", ty);
    let nat = fx.nat_ty();
    let use_ty = fx.b.pi(&[n, t], nat);
    let used = fx.declare("use", use_ty, None, GlobalKind::Extern, true);
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_at = fx.var(0);
    let ty = fx.call(boxed, &[n_at]);
    let a = fx.erased("a", ty);
    let n_at = fx.var(1);
    let ty = fx.call(boxed, &[n_at]);
    let b = fx.erased("b", ty);
    // Under [n, a, b].
    let (n_at, a_at) = (fx.var(2), fx.var(1));
    let left = fx.call(used, &[n_at, a_at]);
    let (n_at, b_at) = (fx.var(2), fx.var(0));
    let right = fx.call(used, &[n_at, b_at]);
    let nat = fx.nat_ty();
    let result = fx.eq_of(nat, left, right);
    let (n_at, a_at) = (fx.var(2), fx.var(1));
    let value = fx.call(used, &[n_at, a_at]);
    let nat = fx.nat_ty();
    let body = refl_of(&mut fx, nat, value);
    let g_ty = fx.b.pi(&[n, a, b], result);
    let body = fx.b.lam(&[n, a, b], body);
    let g = fx.define("g", g_ty, body, true);
    (fx, g)
}

#[test]
fn two_tokens_of_a_former_of_tracked_type_are_one() {
    let (fx, g) = former_of(SortClass::Tracked);
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn two_values_of_a_declared_former_of_data_are_two() {
    // `Name` and `Frozen` are such formers, as `Pointer` and the integers are of
    // `* Type`: two names differ.
    let (fx, g) = former_of(SortClass::Zero);
    says(fx, g, false, Why::Mismatch);
}

#[test]
fn a_function_whose_type_ends_in_a_claim_is_a_lemma() {
    let mut fx = Fx::new();
    // `same = function (n: Natural) -> Either { .Left }`.
    let (either, ctors) = either(&mut fx);
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let result = fx.b.type_con(either);
    let body = fx.ctor(ctors[0]);
    let ty = fx.b.pi(&[n], result);
    let body = fx.b.lam(&[n], body);
    let same = fx.define("same", ty, body, true);
    // `twice = function (n: Natural) -> Natural { successor(n) }`.
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_at = fx.var(0);
    let body = fx.succ_of(n_at);
    let nat = fx.nat_ty();
    let ty = fx.b.pi(&[n], nat);
    let body = fx.b.lam(&[n], body);
    let twice = fx.define("twice", ty, body, true);
    let info = fx.info();
    let kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    assert!(kernel.is_lemma(same));
    assert!(!lus_kernel::eval::unfoldable(&kernel, same));
    assert!(!kernel.is_lemma(twice));
    assert!(lus_kernel::eval::unfoldable(&kernel, twice));
}

/// `g = function (<binders>) -> <result> { <body> }`, with `Empty` known to
/// the checker, as the table of `Equal` reads it.
fn proves(
    build: impl Fn(&mut Fx) -> (Vec<lus_term::term::Binder>, TermId, TermId),
) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let empty = fx.empty;
    fx.b.signature
        .builtins_mut()
        .set(Known::PreludeEmpty, Found::Type(empty));
    let (binders, result, body) = build(&mut fx);
    let ty = fx.b.pi(&binders, result);
    let body = fx.b.lam(&binders, body);
    let g = fx.define("g", ty, body, true);
    (fx, g)
}

#[test]
fn two_constructors_that_differ_are_not_equal() {
    // `function (e: Equal(Natural, 0, 1)) -> Empty { e }`.
    let (fx, g) = proves(|fx| {
        let nat = fx.nat_ty();
        let zero = fx.ctor(fx.zero);
        let zero_again = fx.ctor(fx.zero);
        let one = fx.succ_of(zero_again);
        let ty = fx.eq_of(nat, zero, one);
        let e = fx.erased("e", ty);
        let empty = fx.empty;
        let result = fx.b.type_con(empty);
        let at = fx.var(0);
        let body = fx.here(at);
        (vec![e], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn an_equality_of_one_constructor_is_the_tuple_of_its_fields() {
    // `function (m: Natural, n: Natural, e: Equal(Natural, successor(m), successor(n))) -> Equal(Natural, m,
    // n) { e.0 }`.
    let (fx, g) = proves(|fx| {
        let nat = fx.nat_ty();
        let m = fx.erased("m", nat);
        let nat = fx.nat_ty();
        let n = fx.erased("n", nat);
        let (m_at, n_at) = (fx.var(1), fx.var(0));
        let left = fx.succ_of(m_at);
        let right = fx.succ_of(n_at);
        let nat = fx.nat_ty();
        let ty = fx.eq_of(nat, left, right);
        let e = fx.erased("e", ty);
        let (m_at, n_at) = (fx.var(2), fx.var(1));
        let nat = fx.nat_ty();
        let result = fx.eq_of(nat, m_at, n_at);
        let e_at = fx.var(0);
        let name = fx.b.name("predecessor");
        let projected = fx.b.add(Term::Proj(e_at, 0, name));
        let body = fx.here(projected);
        (vec![m, n, e], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn an_equality_of_two_functions_is_their_equality_at_every_point() {
    // `function (f: function (x: Natural) -> Natural, h: function (x: Natural) -> Natural,
    // all: function (x: Natural) -> Eq(Natural, f(x), h(x))) -> Eq(<function>, f,
    // h) { all }`, and the proof called back at a point.
    let (fx, g) = proves(|fx| {
        let function = |fx: &mut Fx| {
            let nat = fx.nat_ty();
            let x = fx.erased("x", nat);
            let nat = fx.nat_ty();
            fx.b.pi(&[x], nat)
        };
        let ty = function(fx);
        let f = fx.erased("f", ty);
        let ty = function(fx);
        let h = fx.erased("h", ty);
        // Under [f, h, x].
        let nat = fx.nat_ty();
        let x = fx.erased("x", nat);
        let (f_at, h_at) = (fx.var(2), fx.var(1));
        let (x_at, x_again) = (fx.var(0), fx.var(0));
        let left = fx.b.app(f_at, &[x_at]);
        let right = fx.b.app(h_at, &[x_again]);
        let nat = fx.nat_ty();
        let point = fx.eq_of(nat, left, right);
        let all_ty = fx.b.pi(&[x], point);
        let all = fx.erased("all", all_ty);
        // Under [f, h, all].
        let ty = function(fx);
        let (f_at, h_at) = (fx.var(2), fx.var(1));
        let result = fx.eq_of(ty, f_at, h_at);
        let all_at = fx.var(0);
        let body = fx.here(all_at);
        (vec![f, h, all], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn an_equality_of_two_numbers_written_out_is_no_function() {
    // `function (e: Equal(Natural, 0, 0)) -> Empty { e }`: two equal constructors
    // with no field give the empty tuple, which is no `Empty`.
    let (fx, g) = proves(|fx| {
        let nat = fx.nat_ty();
        let zero = fx.ctor(fx.zero);
        let zero_again = fx.ctor(fx.zero);
        let ty = fx.eq_of(nat, zero, zero_again);
        let e = fx.erased("e", ty);
        let empty = fx.empty;
        let result = fx.b.type_con(empty);
        let at = fx.var(0);
        let body = fx.here(at);
        (vec![e], result, body)
    });
    says(fx, g, false, Why::Mismatch);
}

#[test]
fn two_values_of_a_type_of_one_constructor_with_no_field_are_one() {
    // `function (a: Unit, b: Unit) -> Equal(Unit, a, b) { Reflexivity(Unit, a) }`.
    let (fx, g) = proves(|fx| {
        let unit = fx.b.signature.builtins().type_con(Known::PreludeUnit);
        let Some(unit) = unit else {
            panic!("the fixture has Unit");
        };
        let ty = fx.b.type_con(unit);
        let a = fx.erased("a", ty);
        let ty = fx.b.type_con(unit);
        let b = fx.erased("b", ty);
        let ty = fx.b.type_con(unit);
        let (a_at, b_at) = (fx.var(1), fx.var(0));
        let result = fx.eq_of(ty, a_at, b_at);
        let ty = fx.b.type_con(unit);
        let a_at = fx.var(1);
        let body = refl_of(fx, ty, a_at);
        (vec![a, b], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

/// `f = function (h: <claim>) -> <field type> { h.0 }`, with `<claim>` a
/// `proposition type` of one constructor whose one field is `<field>`.
fn projected(field: impl Fn(&mut Fx) -> TermId) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let ty = field(&mut fx);
    let only = fx.erased("only", ty);
    let (has, _) = claim(&mut fx, "Has", &[("Mk", vec![only])]);
    let has_ty = fx.b.type_con(has);
    let h = fx.erased("h", has_ty);
    let at = fx.var(0);
    let name = fx.b.name("only");
    let read = fx.b.add(Term::Proj(at, 0, name));
    let body = fx.here(read);
    let ty = fx.b.pi(&[h], ty);
    let body = fx.b.lam(&[h], body);
    let f = fx.define("f", ty, body, true);
    (fx, f)
}

#[test]
fn a_field_of_data_read_off_a_proof_is_refused() {
    // Two proofs of `Has` are one, so `h.only` would be every number.
    let (fx, f) = projected(|fx| fx.nat_ty());
    says(fx, f, false, Why::Claim);
}

#[test]
fn a_field_that_is_a_proof_is_read_off_a_proof() {
    let (fx, f) = projected(|fx| {
        let (either, _) = either(fx);
        fx.b.type_con(either)
    });
    says(fx, f, true, Why::Claim);
}

/// `f = function (t: Either) -> <motive> { match t { .Left { <left> }
/// .Right { <right> } } }`.
fn matched_on_either(
    build: impl Fn(&mut Fx, TypeConId) -> (TermId, TermId, TermId),
) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let (either, ctors) = either(&mut fx);
    let either_ty = fx.b.type_con(either);
    let t = fx.erased("t", either_ty);
    let (motive, left, right) = build(&mut fx, either);
    // The motive stands under the scrutinee, and each branch under its
    // hypothesis after `with_eq`.
    let scrutinee = fx.var(0);
    let matched = fx.b.match_on(
        scrutinee,
        either,
        motive,
        &[(ctors[0], left), (ctors[1], right)],
    );
    let of = fx.b.type_con(either);
    let body = on_a_proof(&mut fx, matched, of);
    let body = fx.here(body);
    let ty = fx.b.pi(&[t], motive);
    let body = fx.b.lam(&[t], body);
    let f = fx.define("f", ty, body, true);
    (fx, f)
}

#[test]
fn which_constructor_proved_a_claim_is_no_data() {
    // `match t { .Left { 0 } .Right { 1 } }` would tell two proofs apart.
    let (fx, f) = matched_on_either(|fx, _| {
        let nat = fx.nat_ty();
        let (zero, one) = (fx.lit(0), fx.lit(1));
        (nat, zero, one)
    });
    says(fx, f, false, Why::Claim);
}

#[test]
fn a_match_on_a_proof_gives_a_claim() {
    let (fx, f) = matched_on_either(|fx, either| {
        let ty = fx.b.type_con(either);
        let (Some(left), Some(right)) = (
            fx.b.signature
                .type_con(either)
                .and_then(|decl| decl.ctors.first().copied()),
            fx.b.signature
                .type_con(either)
                .and_then(|decl| decl.ctors.get(1).copied()),
        ) else {
            panic!("Either has two constructors");
        };
        let (left, right) = (fx.ctor(right), fx.ctor(left));
        (ty, left, right)
    });
    says(fx, f, true, Why::Claim);
}

/// `Fake: proposition Type = <ty>`: a definition whose type is the sort of
/// claims holds a claim (`lang.md` 1.4).
fn of_the_sort_of_claims(ty: impl Fn(&mut Fx) -> TermId) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let level = fx.b.level();
    let sort = fx.b.add(Term::Sort(level, SortClass::Prop));
    let value = ty(&mut fx);
    let value = fx.here(value);
    let fake = fx.define("Fake", sort, value, true);
    (fx, fake)
}

#[test]
fn a_type_of_data_is_no_member_of_the_sort_of_claims() {
    let (fx, fake) = of_the_sort_of_claims(|fx| fx.nat_ty());
    says(fx, fake, false, Why::Class);
}

#[test]
fn a_claim_is_a_member_of_the_sort_of_claims() {
    let (fx, fake) = of_the_sort_of_claims(|fx| {
        let (either, _) = either(fx);
        fx.b.type_con(either)
    });
    says(fx, fake, true, Why::Class);
}

/// `Same = proposition type (n: Natural) [m: Natural] { Mk: Self(n, n) }`, then `f =
/// function (n: Natural, k: Natural, p: Same(n, <k or n>)) -> Eq(Natural, match p {
/// .Mk { 5 } }, 5) { Reflexivity(Natural, 5) }`. A `match` on a proof takes the branch
/// of its one constructor where the indices of its type convert with the
/// ones the constructor fixes, whatever the proof is (`lang.md` 1.5): the
/// variable `p` computes so at `Same(n, n)`, and waits at `Same(n, k)`.
fn on_a_proof_variable(same_index: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let nat = fx.nat_ty();
    let m = fx.erased("m", nat);
    let name = fx.b.name("Same");
    let params = fx.b.telescope(&[n]);
    let indices = fx.b.telescope(&[m]);
    let level = fx.b.level();
    let same = fx.b.signature.add_type_con(TypeConDecl {
        tags: Vec::new(),
        name,
        own_params: params,
        own_indices: indices,
        own_level: level,
        class: Some(Class::Zero),
        claim: true,
        ctors: Vec::new(),
        tagged: None,
    });
    // The result index stands under [n].
    let n_at = fx.var(0);
    let mk = fx.b.declare_ctor(same, "Mk", &[], &[n_at]);
    // The binders of `f`: `k` under [n], `p` under [n, k].
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let nat = fx.nat_ty();
    let k = fx.erased("k", nat);
    let (n_at, index) = match same_index {
        true => (fx.var(1), fx.var(1)),
        false => (fx.var(1), fx.var(0)),
    };
    let p_ty = fx.type_app(same, &[n_at, index]);
    let p = fx.erased("p", p_ty);
    // Under [n, k, p]: the match, its motive under one more binder.
    let scrutinee = fx.var(0);
    let five = fx.lit(5);
    let nat = fx.nat_ty();
    let matched = fx.b.match_on(scrutinee, same, nat, &[(mk, five)]);
    let (n_at, index) = match same_index {
        true => (fx.var(2), fx.var(2)),
        false => (fx.var(2), fx.var(1)),
    };
    let of = fx.type_app(same, &[n_at, index]);
    let matched = on_a_proof(&mut fx, matched, of);
    let five = fx.lit(5);
    let nat = fx.nat_ty();
    let result = fx.eq_of(nat, matched, five);
    let five = fx.lit(5);
    let nat = fx.nat_ty();
    let body = refl_of(&mut fx, nat, five);
    let ty = fx.b.pi(&[n, k, p], result);
    let body = fx.b.lam(&[n, k, p], body);
    let f = fx.define("f", ty, body, true);
    (fx, f)
}

#[test]
fn a_match_on_a_proof_computes_where_its_indices_convert() {
    let (fx, f) = on_a_proof_variable(true);
    says(fx, f, true, Why::Mismatch);
}

#[test]
fn a_match_on_a_proof_waits_where_its_indices_do_not_convert() {
    let (fx, f) = on_a_proof_variable(false);
    says(fx, f, false, Why::Mismatch);
}

/// `function (x: Natural) -> <result>`.
fn from_nat(fx: &mut Fx, result: TermId) -> TermId {
    let nat = fx.nat_ty();
    let x = fx.erased("x", nat);
    fx.b.pi(&[x], result)
}

#[test]
fn an_equality_of_two_function_types_is_one_of_their_binders_and_results() {
    // `function (e: Equal(Type, Natural -> Natural, Natural -> Unit)) -> (Equal(Type, Natural,
    // Natural), function (y: Natural) -> Eq(Type, Natural, Unit)) { e }`.
    let (fx, g) = proves(|fx| {
        let Some(unit) = fx.b.signature.builtins().type_con(Known::PreludeUnit) else {
            panic!("the fixture has Unit");
        };
        let sort = fx.sort();
        let nat = fx.nat_ty();
        let one = from_nat(fx, nat);
        let unit_ty = fx.b.type_con(unit);
        let other = from_nat(fx, unit_ty);
        let ty = fx.eq_of(sort, one, other);
        let e = fx.erased("e", ty);
        let sort = fx.sort();
        let (nat, again) = (fx.nat_ty(), fx.nat_ty());
        let binder = fx.eq_of(sort, nat, again);
        let sort = fx.sort();
        let (nat, unit_ty) = (fx.nat_ty(), fx.b.type_con(unit));
        let point = fx.eq_of(sort, nat, unit_ty);
        let nat = fx.nat_ty();
        let y = fx.many("y", nat);
        let result = fx.b.pi(&[y], point);
        let first = fx.many("x", binder);
        let second = fx.many("result", result);
        let both = fx.b.tuple_ty(&[first, second]);
        let at = fx.var(0);
        let body = fx.here(at);
        (vec![e], both, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn two_tuple_types_of_two_lengths_are_not_equal() {
    // `function (e: Equal(Type, (a: Natural), (a: Natural, b: Natural))) -> Empty { e }`.
    let (fx, g) = proves(|fx| {
        let sort = fx.sort();
        let nat = fx.nat_ty();
        let a = fx.erased("a", nat);
        let short = fx.b.tuple_ty(&[a]);
        let (nat, again) = (fx.nat_ty(), fx.nat_ty());
        let (a, b) = (fx.erased("a", nat), fx.erased("b", again));
        let long = fx.b.tuple_ty(&[a, b]);
        let ty = fx.eq_of(sort, short, long);
        let e = fx.erased("e", ty);
        let empty = fx.empty;
        let result = fx.b.type_con(empty);
        let at = fx.var(0);
        let body = fx.here(at);
        (vec![e], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn an_equality_of_one_former_gives_the_equality_of_the_fields_of_each_constructor() {
    // `function (e: Equal(Type, AtMost(0, 1), AtMost(2, 3))) -> Equal(Type, (k: Natural, rest:
    // AtMost(0, k)), (k: Natural, rest: AtMost(2, k))) { e.1 }`: the field of
    // `at_most_step`, at the parameters of each side.
    let (fx, g) = proves(|fx| {
        let at_most = fx.at_most;
        let sort = fx.sort();
        let (zero, one) = (fx.lit(0), fx.lit(1));
        let left = fx.type_app(at_most, &[zero, one]);
        let (two, three) = (fx.lit(2), fx.lit(3));
        let right = fx.type_app(at_most, &[two, three]);
        let ty = fx.eq_of(sort, left, right);
        let e = fx.erased("e", ty);
        let fields = |fx: &mut Fx, m: u64| {
            let nat = fx.nat_ty();
            let k = fx.erased("k", nat);
            let (m, k_at) = (fx.lit(m), fx.var(0));
            let rest_ty = fx.type_app(at_most, &[m, k_at]);
            let rest = fx.erased("rest", rest_ty);
            fx.b.tuple_ty(&[k, rest])
        };
        let sort = fx.sort();
        let (mine, theirs) = (fields(fx, 0), fields(fx, 2));
        let result = fx.eq_of(sort, mine, theirs);
        let at = fx.var(0);
        let name = fx.b.name("at_most_step");
        let read = fx.b.add(Term::Proj(at, 1, name));
        let body = fx.here(read);
        (vec![e], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn a_field_whose_type_names_an_earlier_field_is_compared_after_a_cast() {
    // `function (n: Natural, m: Natural, p: AtMost(0, n), q: AtMost(0, m), h: Equal(Type,
    // AtMost(0, n), AtMost(0, m)), e: Eq((x: Natural, y: AtMost(0, x)), (n, p), (m, q))) ->
    // Eq(AtMost(0, m), cast(AtMost(0, n), AtMost(0, m), h, p), q) { e.1 }`.
    let (fx, g) = proves(|fx| {
        let at_most = fx.at_most;
        let at_most_of = |fx: &mut Fx, at: u32| {
            let (zero, index) = (fx.lit(0), fx.var(at));
            fx.type_app(at_most, &[zero, index])
        };
        let nat = fx.nat_ty();
        let n = fx.erased("n", nat);
        let nat = fx.nat_ty();
        let m = fx.erased("m", nat);
        // Under [n, m].
        let ty = at_most_of(fx, 1);
        let p = fx.erased("p", ty);
        // Under [n, m, p].
        let ty = at_most_of(fx, 1);
        let q = fx.erased("q", ty);
        // Under [n, m, p, q].
        let sort = fx.sort();
        let (one, other) = (at_most_of(fx, 3), at_most_of(fx, 2));
        let ty = fx.eq_of(sort, one, other);
        let h = fx.erased("h", ty);
        // Under [n, m, p, q, h]: the tuple type and its two values.
        let pair_ty = |fx: &mut Fx| {
            let nat = fx.nat_ty();
            let x = fx.erased("x", nat);
            let field = at_most_of(fx, 0);
            let y = fx.erased("y", field);
            fx.b.tuple_ty(&[x, y])
        };
        let ty = pair_ty(fx);
        let (n_at, p_at) = (fx.var(4), fx.var(2));
        let left = fx.b.tuple(ty, &[n_at, p_at]);
        let ty = pair_ty(fx);
        let (m_at, q_at) = (fx.var(3), fx.var(1));
        let right = fx.b.tuple(ty, &[m_at, q_at]);
        let ty = pair_ty(fx);
        let ty = fx.eq_of(ty, left, right);
        let e = fx.erased("e", ty);
        // Under [n, m, p, q, h, e].
        let (from, to) = (at_most_of(fx, 5), at_most_of(fx, 4));
        let (h_at, p_at) = (fx.var(1), fx.var(3));
        let cast = fx.b.store.add_cast(
            lus_term::term::CastData {
                from,
                to,
                eq: h_at,
                value: p_at,
            },
            Origin::CHECKER,
        );
        let ty = at_most_of(fx, 4);
        let q_at = fx.var(2);
        let result = fx.eq_of(ty, cast, q_at);
        let e_at = fx.var(0);
        let name = fx.b.name("y");
        let read = fx.b.add(Term::Proj(e_at, 1, name));
        let body = fx.here(read);
        (vec![n, m, p, q, h, e], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn a_field_of_a_cast_that_waits_waits_with_it() {
    // `function (n: Natural, m: Natural, h: Equal(Type, (k: Natural, y: AtMost(n, k)), (k: Natural,
    // y: AtMost(m, k))), p: (k: Natural, y: AtMost(n, k))) -> AtMost(m, c.k) { c.y }`, with
    // `c` the cast of `p` along `h`. A variable is no tuple, so the cast
    // waits, and the field `k` the type of `c.y` reads waits on it.
    let (fx, g) = proves(|fx| {
        // `(k: Natural, y: AtMost(<bound>, k))`, with `<bound>` the variable at `at`.
        let pair = |fx: &mut Fx, at: u32| {
            let nat = fx.nat_ty();
            let k = fx.erased("k", nat);
            let (bound, k_at) = (fx.var(at + 1), fx.var(0));
            let field = fx.at_most_of(bound, k_at);
            let y = fx.erased("y", field);
            fx.b.tuple_ty(&[k, y])
        };
        // The cast of `p` along `h`, `under` binders past [n, m, h, p].
        let cast = |fx: &mut Fx, under: u32| {
            let (from, to) = (pair(fx, 3 + under), pair(fx, 2 + under));
            let (eq, value) = (fx.var(1 + under), fx.var(under));
            fx.b.store.add_cast(
                lus_term::term::CastData {
                    from,
                    to,
                    eq,
                    value,
                },
                Origin::CHECKER,
            )
        };
        let nat = fx.nat_ty();
        let n = fx.erased("n", nat);
        let nat = fx.nat_ty();
        let m = fx.erased("m", nat);
        // Under [n, m].
        let sort = fx.sort();
        let (one, other) = (pair(fx, 1), pair(fx, 0));
        let ty = fx.eq_of(sort, one, other);
        let h = fx.erased("h", ty);
        // Under [n, m, h].
        let ty = pair(fx, 2);
        let p = fx.erased("p", ty);
        // Under [n, m, h, p].
        let read = cast(fx, 0);
        let k = fx.b.proj(read, 0, "k");
        let m_at = fx.var(2);
        let result = fx.at_most_of(m_at, k);
        let read = cast(fx, 0);
        let y = fx.b.proj(read, 1, "y");
        let body = fx.here(y);
        (vec![n, m, h, p], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

/// `function (n: Natural, m: Natural, e: Equal(Natural, n, <right>)) -> Equal(Type, AtMost(0, n),
/// AtMost(0, m)) { ap(function (x: Natural) { AtMost(0, x) }, n, m, e) }`, with
/// `<right>` `m`, or `n` where `e` proves the wrong equality.
fn ap_over(right_is_m: bool) -> (Fx, GlobalId) {
    proves(|fx| {
        let nat = fx.nat_ty();
        let n = fx.erased("n", nat);
        let nat = fx.nat_ty();
        let m = fx.erased("m", nat);
        // Under [n, m].
        let nat = fx.nat_ty();
        let n_at = fx.var(1);
        let right = fx.var(if right_is_m { 0 } else { 1 });
        let ty = fx.eq_of(nat, n_at, right);
        let e = fx.erased("e", ty);
        // Under [n, m, e].
        let at_most_at = |fx: &mut Fx, at: u32| {
            let (zero, index) = (fx.lit(0), fx.var(at));
            fx.at_most_of(zero, index)
        };
        let sort = fx.sort();
        let (left, right) = (at_most_at(fx, 2), at_most_at(fx, 1));
        let result = fx.eq_of(sort, left, right);
        let nat = fx.nat_ty();
        let x = fx.erased("x", nat);
        let body = at_most_at(fx, 0);
        let family = fx.b.lam(&[x], body);
        let (left, right, eq) = (fx.var(2), fx.var(1), fx.var(0));
        let ap = fx.b.store.add_ap(
            lus_term::term::ApData {
                family,
                left,
                right,
                eq,
            },
            Origin::CHECKER,
        );
        let body = fx.here(ap);
        (vec![n, m, e], result, body)
    })
}

#[test]
fn ap_proves_a_family_gives_equal_types_at_equal_values() {
    let (fx, g) = ap_over(true);
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn ap_along_the_wrong_equality_is_refused() {
    let (fx, g) = ap_over(false);
    says(fx, g, false, Why::Mismatch);
}

/// `function (u: <T>, P: function (f: function (x: Natural) -> <T>) -> proposition
/// Type, p: P(function (x: Natural) { u })) -> P(function (x: Natural) { <value> })
/// { p }`: the two functions are compared at a point, `u` against `<value>`,
/// and only the scope says what `u` is.
fn at_a_point(ty: impl Fn(&mut Fx) -> TermId, value: impl Fn(&mut Fx) -> TermId) -> (Fx, GlobalId) {
    proves(|fx| {
        let u_ty = ty(fx);
        let u = fx.many("u", u_ty);
        // Under [u].
        let nat = fx.nat_ty();
        let x = fx.erased("x", nat);
        let point_ty = ty(fx);
        let f_ty = fx.b.pi(&[x], point_ty);
        let f = fx.erased("f", f_ty);
        let sort = fx.b.sort_of(SortClass::Prop);
        let family_ty = fx.b.pi(&[f], sort);
        let family = fx.erased("P", family_ty);
        // `P(function (x: Natural) { <body> })`, with `P` at `at`.
        let called = |fx: &mut Fx, at: u32, body: TermId| {
            let nat = fx.nat_ty();
            let x = fx.erased("x", nat);
            let point = fx.b.lam(&[x], body);
            let p_at = fx.var(at);
            fx.b.app(p_at, &[point])
        };
        // Under [u, P], and [u, P, x] in the function.
        let u_at = fx.var(2);
        let p_ty = called(fx, 0, u_at);
        let p = fx.erased("p", p_ty);
        // Under [u, P, p].
        let other = value(fx);
        let result = called(fx, 1, other);
        let p_at = fx.var(0);
        let body = fx.here(p_at);
        (vec![u, family, p], result, body)
    })
}

/// `Unit` of the prelude.
fn unit_ty(fx: &mut Fx) -> TermId {
    let Some(unit) = fx.b.signature.builtins().type_con(Known::PreludeUnit) else {
        panic!("the fixture has Unit");
    };
    fx.b.type_con(unit)
}

#[test]
fn a_variable_of_a_type_of_one_value_is_that_value() {
    // `u: Unit` is convertible with `Unit.Unit` (`lang.md` 1.5).
    let (fx, g) = at_a_point(unit_ty, |fx| {
        let unit = fx.unit;
        fx.ctor(unit)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn a_variable_of_a_type_of_two_values_is_neither() {
    // `u: Bool` against `yes`: `Bool` has two values.
    let (fx, g) = at_a_point(
        |fx| {
            let boolean = fx.boolean;
            fx.b.type_con(boolean)
        },
        |fx| {
            let yes = fx.yes;
            fx.ctor(yes)
        },
    );
    says(fx, g, false, Why::Mismatch);
}

/// `Small = proposition type (n: Natural) { Small }`: a claim with a parameter.
fn small(fx: &mut Fx) -> TypeConId {
    let name = fx.b.name("Small");
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let params = fx.b.telescope(&[n]);
    let indices = fx.b.telescope(&[]);
    let level = fx.b.level();
    let id = fx.b.signature.add_type_con(TypeConDecl {
        tags: Vec::new(),
        name,
        own_params: params,
        own_indices: indices,
        own_level: level,
        class: Some(Class::Zero),
        claim: true,
        ctors: Vec::new(),
        tagged: None,
    });
    fx.b.declare_ctor(id, "Small", &[], &[]);
    id
}

/// `function (i: Natural, j: Natural, p: Small(i), q: Small(j), e: Equal(Natural, i,
/// <right>)) -> Eq((n: Natural, proof: Small(n)), (i, p), (j, q)) { (e,
/// Unit.Unit) }`, the tuple written at `(n: Eq(Natural, i, <right>), proof:
/// Unit)`: the equality of the second fields is at a claim, so it is `Unit`
/// (`lang.md` 1.5), and the constructor of `Unit` proves it.
fn pairs_with_a_proof(right_is_j: bool) -> (Fx, GlobalId) {
    proves(|fx| {
        let small = small(fx);
        let nat = fx.nat_ty();
        let i = fx.erased("i", nat);
        let nat = fx.nat_ty();
        let j = fx.erased("j", nat);
        // Under [i, j].
        let i_at = fx.var(1);
        let ty = fx.type_app(small, &[i_at]);
        let p = fx.erased("p", ty);
        // Under [i, j, p].
        let j_at = fx.var(1);
        let ty = fx.type_app(small, &[j_at]);
        let q = fx.erased("q", ty);
        // Under [i, j, p, q].
        let row = |fx: &mut Fx, under: u32| {
            let nat = fx.nat_ty();
            let i_at = fx.var(3 + under);
            let right = fx.var(if right_is_j { 2 + under } else { 3 + under });
            fx.eq_of(nat, i_at, right)
        };
        let ty = row(fx, 0);
        let e = fx.erased("e", ty);
        // Under [i, j, p, q, e].
        let pair_ty = |fx: &mut Fx| {
            let nat = fx.nat_ty();
            let n = fx.erased("n", nat);
            let n_at = fx.var(0);
            let ty = fx.type_app(small, &[n_at]);
            let proof = fx.erased("proof", ty);
            fx.b.tuple_ty(&[n, proof])
        };
        let ty = pair_ty(fx);
        let (i_at, p_at) = (fx.var(4), fx.var(2));
        let left = fx.b.tuple(ty, &[i_at, p_at]);
        let ty = pair_ty(fx);
        let (j_at, q_at) = (fx.var(3), fx.var(1));
        let right = fx.b.tuple(ty, &[j_at, q_at]);
        let ty = pair_ty(fx);
        let result = fx.eq_of(ty, left, right);
        let ty = row(fx, 1);
        let n = fx.many("n", ty);
        let ty = unit_ty(fx);
        let proof = fx.many("proof", ty);
        let written = fx.b.tuple_ty(&[n, proof]);
        let e_at = fx.var(0);
        let unit = fx.unit;
        let unit = fx.ctor(unit);
        let made = fx.b.tuple(written, &[e_at, unit]);
        let body = fx.here(made);
        (vec![i, j, p, q, e], result, body)
    })
}

#[test]
fn the_equality_of_a_proof_field_is_proved_by_the_value_of_unit() {
    let (fx, g) = pairs_with_a_proof(true);
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn the_equality_of_the_other_fields_is_still_owed() {
    let (fx, g) = pairs_with_a_proof(false);
    says(fx, g, false, Why::Mismatch);
}

/// `function (e: Equal(Type, ghost function (x: Natural) -> <R>, function (x: Natural)
/// -> <R>)) -> Empty { e }`, with `T: Type` before `e` where `variable`
/// holds: `<R>` is given under the binders and `x`, so `T` is at 1 there.
fn of_two_kinds(variable: bool, result: impl Fn(&mut Fx) -> TermId) -> (Fx, GlobalId) {
    proves(|fx| {
        let mut binders = Vec::new();
        if variable {
            let sort = fx.sort();
            binders.push(fx.erased("T", sort));
        }
        let function = |fx: &mut Fx, class: PiClass| {
            let nat = fx.nat_ty();
            let x = fx.many("x", nat);
            let ty = result(fx);
            fx.b.pi_of(&[x], ty, class)
        };
        let sort = fx.sort();
        let (one, other) = (function(fx, PiClass::Zero), function(fx, PiClass::Computed));
        let ty = fx.eq_of(sort, one, other);
        binders.push(fx.erased("e", ty));
        let empty = fx.empty;
        let empty_ty = fx.b.type_con(empty);
        let at = fx.var(0);
        let body = fx.here(at);
        (binders, empty_ty, body)
    })
}

#[test]
fn two_function_types_of_two_kinds_are_not_equal() {
    // `function (x: Natural) -> u64` runs: it is no `ghost function`.
    let (fx, g) = of_two_kinds(false, Fx::u64_ty);
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn two_function_types_of_kinds_not_known_yet_stay_as_written() {
    // `function (x: Natural) -> T` is erased where `T` is a type of class
    // `ghost`, so its equality with the `ghost function` is not refuted.
    let (fx, g) = of_two_kinds(true, |fx| fx.var(1));
    says(fx, g, false, Why::Mismatch);
}
