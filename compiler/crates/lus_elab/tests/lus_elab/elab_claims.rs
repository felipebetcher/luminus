//! Claims and the equality that computes from its type (`lang.md` 1.3,
//! rule 4, and 1.5): two proofs of one claim are one value, a `match` on a
//! proof gives no data out of it, `Eq` computes where a function, a tuple or
//! another form meets it, and a cast along a proof computes where its two
//! sides are one. Each program is written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

/// A claim of two constructors, and a former over it.
const FACT: &str = "Fact = prop type { Yes, Also };\n\
                    Boxed = type (fact: Fact) { Boxed };\n";

/// Two proofs of one claim are skipped where a former declares them: the
/// two applications are one type.
#[test]
fn two_proofs_of_one_claim_are_one_value() {
    let out = run(&format!(
        "{FACT}same = function (one: Fact, two: Fact) -> Eq(Boxed(one), Boxed(two)) {{ .Refl }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The same with data in the place of the proof is a mismatch.
#[test]
fn two_values_of_data_are_not_one() {
    let out = run(
        "Boxed = type (n: Nat) { Boxed };\n\
         same = function (one: Nat, two: Nat) -> Eq(Boxed(one), Boxed(two)) { .Refl };\n",
    );
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// `prop` stands before `type` and `Type` only: on a binder it is LUS2018.
#[test]
fn prop_on_a_binder_is_refused() {
    let out = run("f = function (x: prop Nat) -> Nat { x };\n");
    assert_eq!(out.codes, vec!["LUS2018".to_string()], "{}", out.text);
}

/// `prop Type` holds the claims and no other type.
#[test]
fn prop_type_holds_the_claims_only() {
    let out = run(&format!(
        "{FACT}Keep = type (P: prop Type) {{ Keep }};\n\
         kept: Keep(Fact) = .Keep;\n\
         equal: Keep(Eq(Nat.Zero, Nat.Zero)) = .Keep;\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run("Keep = type (P: prop Type) { Keep };\nnumber: Keep(Nat) = .Keep;\n");
    assert_eq!(out.codes, vec!["LUS2019".to_string()], "{}", out.text);
}

/// A `match` on a proof of a claim of two constructors gives a claim, and
/// one that gives data is LUS2045.
#[test]
fn a_match_on_a_proof_gives_no_data() {
    let out = run(&format!(
        "{FACT}which = function (fact: Fact) -> Nat {{\n\
             match fact {{ .Yes {{ 0 }} .Also {{ 1 }} }}\n\
         }};\n"
    ));
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
    let out = run(&format!(
        "{FACT}again = function (fact: Fact) -> Fact {{\n\
             match fact {{ .Yes {{ .Also }} .Also {{ .Yes }} }}\n\
         }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A claim of one constructor whose fields are claims is taken apart
/// wherever any value is expected; one with a field of data only where a
/// claim is.
#[test]
fn a_claim_of_one_constructor_is_taken_apart_by_its_fields() {
    let out = run(
        "Both = prop type (P: prop Type, Q: prop Type) { Both(left: P, right: Q) };\n\
         count = function (P: prop Type, Q: prop Type, both: Both(P, Q)) -> Nat {\n\
             match both { .Both(_, _) { 3 } }\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run(
        "Some = prop type { Some(n: Nat) };\n\
         get = function (some: Some) -> Nat { match some { .Some(n) { n } } };\n",
    );
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
}

/// A field of a proof is read only where its type is a claim.
#[test]
fn a_field_of_a_proof_is_read_where_it_is_a_claim() {
    let out = run(
        "Some = prop type { Some(n: Nat) };\n\
         get = function (some: Some) -> Nat { some.n };\n",
    );
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
    let out = run(
        "Both = prop type (P: prop Type, Q: prop Type) { Both(left: P, right: Q) };\n\
         first = function (P: prop Type, Q: prop Type, both: Both(P, Q)) -> P { both.left };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two functions equal at every point are equal: a function is a proof of
/// their equality.
#[test]
fn two_functions_equal_at_every_point_are_equal() {
    let out = run(
        "add_zero = function (x: Nat) -> Eq(add(x, 0), x) {\n\
             match x { .Zero { .Refl } .Succ(y) { cong(function (n) { Nat.Succ(n) }, self(x = y)) } }\n\
         };\n\
         plus_zero = function (x: Nat) -> Nat { add(x, 0) };\n\
         same = function (x: Nat) -> Nat { x };\n\
         equal: Eq(plus_zero, same) = function (x) { add_zero(x = x) };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two claims each of which implies the other are equal.
#[test]
fn two_claims_each_implying_the_other_are_equal() {
    let out = run(
        "One = prop type { One };\n\
         Other = prop type { Other };\n\
         equal: Eq(One, Other) = (function (p) { .Other }, function (q) { .One });\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// An equality of two constructors computes: of two constructors it is
/// `Empty`, and of one it is the tuple of the equalities of its fields.
#[test]
fn an_equality_of_constructors_computes() {
    let out = run(
        "apart = function (n: Nat, same: Eq(Nat.Zero, Nat.Succ(n))) -> Empty { same };\n\
         inside = function (a: Nat, b: Nat, same: Eq(Nat.Succ(a), Nat.Succ(b))) -> Eq(a, b) {\n\
             same.pred\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A cast along a lemma computes where its two sides are one: the lemma is
/// never unfolded, and the `match` of `cast` reads the indices.
#[test]
fn a_cast_along_a_lemma_computes_where_its_sides_are_one() {
    let out = run(
        "two: Eq(add(1, 1), 2) = .Refl;\n\
         five: Nat = cast(value = 5, Family = function (x: Nat) -> Type { Nat }, eq = two);\n\
         is_five: Eq(five, 5) = .Refl;\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Eta for tuples and records: a value is its fields again.
#[test]
fn a_value_is_the_tuple_of_its_fields() {
    let out = run(
        "Pair = type { Pair(first: Nat, second: Nat) };\n\
         again = function (e: (a: Nat, b: Nat)) -> Eq(e, (e.a, e.b)) { .Refl };\n\
         record = function (p: Pair) -> Eq(p, Pair.Pair(p.first, p.second)) { .Refl };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}
