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
    let out = run("Boxed = type (n: Nat) { Boxed };\n\
         same = function (one: Nat, two: Nat) -> Eq(Boxed(one), Boxed(two)) { .Refl };\n");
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
    let out = run("Some = prop type { Some(n: Nat) };\n\
         get = function (some: Some) -> Nat { match some { .Some(n) { n } } };\n");
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
}

/// A field of a proof is read only where its type is a claim.
#[test]
fn a_field_of_a_proof_is_read_where_it_is_a_claim() {
    let out = run("Some = prop type { Some(n: Nat) };\n\
         get = function (some: Some) -> Nat { some.n };\n");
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
    let out = run("add_zero = function (x: Nat) -> Eq(add(x, 0), x) {\n\
             match x { .Zero { .Refl } .Succ(y) { cong(function (n) { Nat.Succ(n) }, self(x = y)) } }\n\
         };\n\
         plus_zero = function (x: Nat) -> Nat { add(x, 0) };\n\
         same = function (x: Nat) -> Nat { x };\n\
         equal: Eq(plus_zero, same) = function (x) { add_zero(x = x) };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two claims each of which implies the other are equal.
#[test]
fn two_claims_each_implying_the_other_are_equal() {
    let out = run("One = prop type { One };\n\
         Other = prop type { Other };\n\
         equal: Eq(One, Other) = (function (p) { .Other }, function (q) { .One });\n");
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
    let out = run("two: Eq(add(1, 1), 2) = .Refl;\n\
         five: Nat = cast(value = 5, Family = function (x: Nat) -> Type { Nat }, eq = two);\n\
         is_five: Eq(five, 5) = .Refl;\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Eta for tuples and records: a value is its fields again.
#[test]
fn a_value_is_the_tuple_of_its_fields() {
    let out = run("Pair = type { Pair(first: Nat, second: Nat) };\n\
         again = function (e: (a: Nat, b: Nat)) -> Eq(e, (e.a, e.b)) { .Refl };\n\
         record = function (p: Pair) -> Eq(p, Pair.Pair(p.first, p.second)) { .Refl };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A value of a type of one constructor with no field is that constructor,
/// its type read off the variable.
#[test]
fn a_value_of_a_type_of_no_field_is_its_constructor() {
    let out = run("again = function (u: Unit) -> Eq(u, Unit.Unit) { .Refl };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two proofs given to a function the scope binds are skipped by the type
/// of that function.
#[test]
fn proofs_given_to_a_variable_are_one() {
    let out = run(
        "same = function (P: prop Type, h: function (p: P) -> Nat, one: P, two: P)\n\
         \x20   -> Eq(h(one), h(two)) { .Refl };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two functions equal at every point, and the parameters they fill.
const POINTWISE: &str = "add_zero = function (x: Nat) -> Eq(add(x, 0), x) {\n\
         \x20   match x { .Zero { .Refl } .Succ(y) { cong(function (n) { Nat.Succ(n) }, self(x = y)) } }\n\
         };\n\
         plus_zero = function (x: Nat) -> Nat { add(x, 0) };\n\
         ident = function (x: Nat) -> Nat { x };\n\
         equal: Eq(plus_zero, ident) = function (x) { add_zero(x = x) };\n";

/// A constructor cast between two applications of its type whose
/// parameters are equal and not convertible is the constructor of its
/// fields cast: a `match` on it computes.
#[test]
fn a_constructor_cast_along_equal_parameters_computes() {
    let out = run(&format!(
        "{POINTWISE}Boxed = type (h: function (n: Nat) -> Nat) {{ Box(n: Nat) }};\n\
         moved: Boxed(ident) = cast(value = Boxed.Box(5), Family = function (h: function (n: Nat) -> Nat) -> Type {{ Boxed(h) }}, eq = equal);\n\
         read = function (b: Boxed(ident)) -> Nat {{ match b {{ .Box(n) {{ n }} }} }};\n\
         five: Eq(read(moved), 5) = .Refl;\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A `match` on a constructor under a cast whose index is equal to the
/// one the constructor fixes and not convertible with it takes its branch.
#[test]
fn a_match_on_a_constructor_under_a_cast_takes_its_branch() {
    let out = run(&format!(
        "{POINTWISE}Pin = type (f: function (n: Nat) -> Nat) {{ At: Self(ident) }};\n\
         back: Eq(ident, plus_zero) = sym(equal);\n\
         moved: Pin(plus_zero) = cast(value = Pin.At, Family = function (f: function (n: Nat) -> Nat) -> Type {{ Pin(f) }}, eq = back);\n\
         read = function (p: Pin(plus_zero)) -> Nat {{ match p {{ .At {{ 3 }} }} }};\n\
         three: Eq(read(moved), 3) = .Refl;\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A record whose second field's type names its first, and the family of
/// that type.
const SIZED: &str = "Sized = type { Sized(n: Nat, xs: Array(u64, n)) };\n\
                     Items = function (k: Nat) -> Type { Array(u64, k) };\n";

/// Two records of one constructor whose later field's type names an
/// earlier field are equal by the equality of the earlier field and, under
/// it, the equality of the later field of the left cast along it with the
/// one of the right; where the earlier fields are one, the cast is gone.
#[test]
fn an_equality_of_dependent_fields_computes() {
    let out = run(&format!(
        "{SIZED}equal = function (n: Nat, m: Nat, xs: Array(u64, n), ys: Array(u64, m), e: Eq(n, m),\n\
         \x20   f: Eq(cast(value = xs, Family = Items, eq = e), ys)) -> Eq(Sized.Sized(xs, n = n), Sized.Sized(xs = ys, n = m)) {{\n\
         \x20   (e, f)\n\
         }};\n\
         same = function (xs: Array(u64, 1), ys: Array(u64, 1),\n\
         \x20   h: Eq(Sized.Sized(xs, n = 1), Sized.Sized(xs = ys, n = 1))) -> Eq(xs, ys) {{ h.xs }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The same of a tuple type, its sides read by their projections.
#[test]
fn an_equality_of_dependent_tuple_fields_computes() {
    let out = run(&format!(
        "{SIZED}equal = function (a: (k: Nat, items: Array(u64, k)), b: (k: Nat, items: Array(u64, k)),\n\
         \x20   e: Eq(a.k, b.k), f: Eq(cast(value = a.items, Family = Items, eq = e), b.items)) -> Eq(a, b) {{\n\
         \x20   (e, f)\n\
         }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The fields of a proof of such an equality are the two equalities, the
/// later one cast along the earlier.
#[test]
fn the_fields_of_a_dependent_equality_are_read() {
    let out = run(&format!(
        "{SIZED}first = function (n: Nat, m: Nat, xs: Array(u64, n), ys: Array(u64, m),\n\
         \x20   h: Eq(Sized.Sized(xs, n = n), Sized.Sized(xs = ys, n = m))) -> Eq(n, m) {{ h.n }};\n\
         second = function (n: Nat, m: Nat, xs: Array(u64, n), ys: Array(u64, m),\n\
         \x20   h: Eq(Sized.Sized(xs, n = n), Sized.Sized(xs = ys, n = m))) -> Eq(cast(value = xs, Family = Items, eq = h.n), ys) {{\n\
         \x20   h.xs\n\
         }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Equal earlier fields do not make the later ones equal.
#[test]
fn a_dependent_field_is_still_compared() {
    let out = run(&format!(
        "{SIZED}equal = function (n: Nat, m: Nat, xs: Array(u64, n), ys: Array(u64, m), e: Eq(n, m))\n\
         \x20   -> Eq(Sized.Sized(xs, n = n), Sized.Sized(xs = ys, n = m)) {{ (e, .Refl) }};\n"
    ));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// A claim indexed by a number, and a function that takes a proof of it at
/// its argument and does not compute on a variable.
const SMALL: &str = "Small = prop type (n: Nat) { Small };\n\
                     pick = function (n: Nat, proof: Small(n)) -> List(Nat) {\n\
                     \x20   match n { .Zero { .Nil } .Succ(m) { .Cons(m, .Nil) } }\n\
                     };\n";

/// Congruence is taken at an argument a later claim depends on: the proofs
/// are carried along, and two calls are equal where the arguments are.
#[test]
fn congruence_carries_the_proofs_of_a_claim() {
    let out = run(&format!(
        "{SMALL}same = function (i: Nat, j: Nat, p: Small(i), q: Small(j), e: Eq(i, j))\n\
         \x20   -> Eq(pick(p), pick(q)) {{ _ }};\n\
         also = function (i: Nat, p: Small(i), q: Small(i)) -> Eq(pick(p), pick(q)) {{ .Refl }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Without the equation of the arguments the two calls are not equal.
#[test]
fn congruence_needs_the_equation_of_the_arguments() {
    let out = run(&format!(
        "{SMALL}same = function (i: Nat, j: Nat, p: Small(i), q: Small(j))\n\
         \x20   -> Eq(pick(p), pick(q)) {{ _ }};\n"
    ));
    assert_ne!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The family of the cast in the equality of a dependent field is closed
/// over a value a lambda may not capture, as the casts the checker writes
/// are: `v` is of a type variable, and the field's type names it. The type
/// of `h.items` holds that cast, and `k` is bound at it.
#[test]
fn the_family_of_a_dependent_field_is_closed() {
    let out = run("Spot = type (T: Type, v: T, n: Nat) { Spot };\n\
         Tagged = type (T: Type, v: T) { Tagged(n: Nat, items: Spot(v, n)) };\n\
         get = function (T: Type, v: T, a: Nat, b: Nat, x: Spot(v, a), y: Spot(v, b),\n\
         \x20   h: Eq(Tagged.Tagged(x), Tagged.Tagged(y))) -> Eq(a, b) {\n\
         \x20   k = h.items;\n\
         \x20   h.n\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A function of a length and an array of that length that does not
/// compute on a variable.
const MEASURE: &str = "Items = function (k: Nat) -> Type { Array(u64, k) };\n\
                       measure = function (n: Nat, xs: Array(u64, n)) -> List(Nat) {\n\
                       \x20   match n { .Zero { .Nil } .Succ(m) { .Cons(m, .Nil) } }\n\
                       };\n";

/// Congruence at a position a later argument's type depends on: the later
/// arguments are compared after a cast along the equation of the earlier.
#[test]
fn congruence_casts_an_argument_whose_type_depends() {
    let out = run(&format!(
        "{MEASURE}same = function (n: Nat, m: Nat, xs: Array(u64, n), ys: Array(u64, m), e: Eq(n, m),\n\
         \x20   f: Eq(cast(value = xs, Family = Items, eq = e), ys)) -> Eq(measure(xs), measure(ys)) {{ _ }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The equation of the earlier arguments alone does not make the calls
/// equal: the later arguments differ.
#[test]
fn congruence_compares_the_cast_argument() {
    let out = run(&format!(
        "{MEASURE}same = function (n: Nat, m: Nat, xs: Array(u64, n), ys: Array(u64, m), e: Eq(n, m))\n\
         \x20   -> Eq(measure(xs), measure(ys)) {{ _ }};\n"
    ));
    assert_ne!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two function types of two kinds are unequal: a function that runs and
/// an erased one never convert. Where the computed class is not known yet,
/// an instance may make the two one kind, and the equality refutes nothing.
#[test]
fn function_types_of_two_kinds_are_unequal() {
    let out = run(
        "apart = function (e: Eq(function (x: u64) -> u64, ghost function (x: u64) -> u64)) -> Empty { e };\n\
         also = function (e: Eq(tracked function (x: u64) -> u64, ghost function (x: u64) -> u64)) -> Empty { e };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run(
        "unknown = function (T: Type, e: Eq(ghost function (x: Nat) -> T, function (x: Nat) -> T)) -> Empty { e };\n",
    );
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}
