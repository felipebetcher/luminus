//! Claims and the equality that computes from its type (`lang.md` 1.3,
//! rule 4, and 1.5): two proofs of one claim are one value, a `match` on a
//! proof gives no data out of it, `Equal` computes where a function, a tuple or
//! another form meets it, and a cast along a proof computes where its two
//! sides are one. Each program is written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

/// A claim of two constructors, and a former over it.
const FACT: &str = "Fact = proposition type { Yes, Also };\n\
                    Boxed = type (fact: Fact) { Boxed };\n";

/// Two proofs of one claim are skipped where a former declares them: the
/// two applications are one type.
#[test]
fn two_proofs_of_one_claim_are_one_value() {
    let out = run(&format!(
        "{FACT}same = function (one: Fact = _, two: Fact = _) -> Boxed(one) == Boxed(two) {{ .Reflexivity }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The same with data in the place of the proof is a mismatch.
#[test]
fn two_values_of_data_are_not_one() {
    let out = run("Boxed = type (n: Natural) { Boxed };\n\
         same = function (one: Natural = _, two: Natural = _) -> Boxed(one) == Boxed(two) { .Reflexivity };\n");
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// `proposition` stands before `type` and `Type` only: on a binder it is LUS2018.
#[test]
fn prop_on_a_binder_is_refused() {
    let out = run("f = function (x: proposition Natural) -> Natural { x };\n");
    assert_eq!(out.codes, vec!["LUS2018".to_string()], "{}", out.text);
}

/// `proposition Type` holds the claims and no other type.
#[test]
fn prop_type_holds_the_claims_only() {
    let out = run(&format!(
        "{FACT}Keep = type (P: proposition Type) {{ Keep }};\n\
         kept: Keep(Fact) = .Keep;\n\
         equal: Keep(Natural.Zero == Natural.Zero) = .Keep;\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run("Keep = type (P: proposition Type) { Keep };\nnumber: Keep(Natural) = .Keep;\n");
    assert_eq!(out.codes, vec!["LUS2019".to_string()], "{}", out.text);
}

/// A `match` on a proof of a claim of two constructors gives a claim, and
/// one that gives data is LUS2045.
#[test]
fn a_match_on_a_proof_gives_no_data() {
    let out = run(&format!(
        "{FACT}which = function (fact: Fact) -> Natural {{\n\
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
        "Both = proposition type (P: proposition Type, Q: proposition Type) { Both(left: P, right: Q) };\n\
         count = function (P: proposition Type = _, Q: proposition Type = _, both: Both(P, Q)) -> Natural {\n\
             match both { .Both(_, _) { 3 } }\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run("Some = proposition type { Some(n: Natural) };\n\
         get = function (some: Some) -> Natural { match some { .Some(n) { n } } };\n");
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
}

/// A field of a proof is read only where its type is a claim.
#[test]
fn a_field_of_a_proof_is_read_where_it_is_a_claim() {
    let out = run("Some = proposition type { Some(n: Natural) };\n\
         get = function (some: Some) -> Natural { some.n };\n");
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
    let out = run(
        "Both = proposition type (P: proposition Type, Q: proposition Type) { Both(left: P, right: Q) };\n\
         first = function (P: proposition Type = _, Q: proposition Type = _, both: Both(P, Q)) -> P { both.left };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two functions equal at every point are equal: a function is a proof of
/// their equality.
#[test]
fn two_functions_equal_at_every_point_are_equal() {
    let out = run("add_zero = function (x: Natural = _) -> x + 0 == x {\n\
             match x { .Zero { .Reflexivity } .Successor(y) { cong(function (n) { Natural.Successor(n) }, self(x = y)) } }\n\
         };\n\
         plus_zero = function (x: Natural) -> Natural { x + 0 };\n\
         same = function (x: Natural) -> Natural { x };\n\
         equal: plus_zero == same = function (x) { add_zero(x = x) };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two claims each of which implies the other are equal.
#[test]
fn two_claims_each_implying_the_other_are_equal() {
    let out = run("One = proposition type { One };\n\
         Other = proposition type { Other };\n\
         equal: One == Other = (function (p) { .Other }, function (q) { .One });\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// An equality of two constructors computes: of two constructors it is
/// `Empty`, and of one it is the tuple of the equalities of its fields.
#[test]
fn an_equality_of_constructors_computes() {
    let out = run(
        "apart = function (n: Natural = _, same: Natural.Zero == Natural.Successor(n)) -> Empty { same };\n\
         inside = function (a: Natural = _, b: Natural = _, same: Natural.Successor(a) == Natural.Successor(b)) -> a == b {\n\
             same.predecessor\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A cast along a lemma computes where its two sides are one: the lemma is
/// never unfolded, and the `match` of `cast` reads the indices.
#[test]
fn a_cast_along_a_lemma_computes_where_its_sides_are_one() {
    let out = run("two: natural_sum(1, 1) == 2 = .Reflexivity;\n\
         five: Natural = cast(value = 5, Family = function (x: Natural) -> Type { Natural }, equal = two);\n\
         is_five: five == 5 = .Reflexivity;\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Eta for tuples and records: a value is its fields again.
#[test]
fn a_value_is_the_tuple_of_its_fields() {
    let out = run("Pair = type { Pair(first: Natural, second: Natural) };\n\
         again = function (e: (a: Natural, b: Natural) = _) -> e == (e.a, e.b) { .Reflexivity };\n\
         record = function (p: Pair = _) -> p == Pair.Pair(p.first, p.second) { .Reflexivity };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A value of a type of one constructor with no field is that constructor,
/// its type read off the variable.
#[test]
fn a_value_of_a_type_of_no_field_is_its_constructor() {
    let out = run("again = function (u: Unit = _) -> u == Unit.Unit { .Reflexivity };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two proofs given to a function the scope binds are skipped by the type
/// of that function.
#[test]
fn proofs_given_to_a_variable_are_one() {
    let out = run(
        "same = function (P: proposition Type = _, h: function (p: P) -> Natural, one: P, two: P)\n\
         \x20   -> h(one) == h(two) { .Reflexivity };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two functions equal at every point, and the parameters they fill.
const POINTWISE: &str = "add_zero = function (x: Natural = _) -> x + 0 == x {\n\
         \x20   match x { .Zero { .Reflexivity } .Successor(y) { cong(function (n) { Natural.Successor(n) }, self(x = y)) } }\n\
         };\n\
         plus_zero = function (x: Natural) -> Natural { x + 0 };\n\
         identifier = function (x: Natural) -> Natural { x };\n\
         equal: plus_zero == identifier = function (x) { add_zero(x = x) };\n";

/// A constructor cast between two applications of its type whose
/// parameters are equal and not convertible is the constructor of its
/// fields cast: a `match` on it computes.
#[test]
fn a_constructor_cast_along_equal_parameters_computes() {
    let out = run(&format!(
        "{POINTWISE}Boxed = type (h: function (n: Natural) -> Natural) {{ Box(n: Natural) }};\n\
         moved: Boxed(identifier) = cast(value = Boxed.Box(5), Family = function (h: function (n: Natural) -> Natural) -> Type {{ Boxed(h) }}, equal = equal);\n\
         read = function (b: Boxed(identifier)) -> Natural {{ match b {{ .Box(n) {{ n }} }} }};\n\
         five: read(moved) == 5 = .Reflexivity;\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A `match` on a constructor under a cast whose index is equal to the
/// one the constructor fixes and not convertible with it takes its branch.
#[test]
fn a_match_on_a_constructor_under_a_cast_takes_its_branch() {
    let out = run(&format!(
        "{POINTWISE}Pin = type (f: function (n: Natural) -> Natural) {{ At: Self(identifier) }};\n\
         back: identifier == plus_zero = sym(equal);\n\
         moved: Pin(plus_zero) = cast(value = Pin.At, Family = function (f: function (n: Natural) -> Natural) -> Type {{ Pin(f) }}, equal = back);\n\
         read = function (p: Pin(plus_zero)) -> Natural {{ match p {{ .At {{ 3 }} }} }};\n\
         three: read(moved) == 3 = .Reflexivity;\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A record whose second field's type names its first, and the family of
/// that type.
const SIZED: &str = "Sized = type { Sized(n: Natural, xs: Array(u64, n)) };\n\
                     Items = function (k: Natural) -> Type { Array(u64, k) };\n";

/// Two records of one constructor whose later field's type names an
/// earlier field are equal by the equality of the earlier field and, under
/// it, the equality of the later field of the left cast along it with the
/// one of the right; where the earlier fields are one, the cast is gone.
#[test]
fn an_equality_of_dependent_fields_computes() {
    let out = run(&format!(
        "{SIZED}equal = function (n: Natural = _, m: Natural = _, xs: Array(u64, n) = _, ys: Array(u64, m) = _, e: n == m,\n\
         \x20   f: cast(value = xs, Family = Items, equal = e) == ys) -> Sized.Sized(xs, n = n) == Sized.Sized(xs = ys, n = m) {{\n\
         \x20   (e, f)\n\
         }};\n\
         same = function (xs: Array(u64, 1) = _, ys: Array(u64, 1) = _,\n\
         \x20   h: Sized.Sized(xs, n = 1) == Sized.Sized(xs = ys, n = 1)) -> xs == ys {{ h.xs }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The same of a tuple type, its sides read by their projections.
#[test]
fn an_equality_of_dependent_tuple_fields_computes() {
    let out = run(&format!(
        "{SIZED}equal = function (a: (k: Natural, items: Array(u64, k)) = _, b: (k: Natural, items: Array(u64, k)) = _,\n\
         \x20   e: a.k == b.k, f: cast(value = a.items, Family = Items, equal = e) == b.items) -> a == b {{\n\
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
        "{SIZED}first = function (n: Natural = _, m: Natural = _, xs: Array(u64, n) = _, ys: Array(u64, m) = _,\n\
         \x20   h: Sized.Sized(xs, n = n) == Sized.Sized(xs = ys, n = m)) -> n == m {{ h.n }};\n\
         second = function (n: Natural = _, m: Natural = _, xs: Array(u64, n) = _, ys: Array(u64, m) = _,\n\
         \x20   h: Sized.Sized(xs, n = n) == Sized.Sized(xs = ys, n = m)) -> cast(value = xs, Family = Items, equal = h.n) == ys {{\n\
         \x20   h.xs\n\
         }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Equal earlier fields do not make the later ones equal.
#[test]
fn a_dependent_field_is_still_compared() {
    let out = run(&format!(
        "{SIZED}equal = function (n: Natural = _, m: Natural = _, xs: Array(u64, n) = _, ys: Array(u64, m) = _, e: n == m)\n\
         \x20   -> Sized.Sized(xs, n = n) == Sized.Sized(xs = ys, n = m) {{ (e, .Reflexivity) }};\n"
    ));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// A claim indexed by a number, and a function that takes a proof of it at
/// its argument and does not compute on a variable.
const SMALL: &str = "Small = proposition type (n: Natural) { Small };\n\
                     pick = function (n: Natural = _, proof: Small(n)) -> List(Natural) {\n\
                     \x20   match n { .Zero { .Nil } .Successor(m) { .Prepend(m, .Nil) } }\n\
                     };\n";

/// Congruence is taken at an argument a later claim depends on: the proofs
/// are carried along, and two calls are equal where the arguments are.
#[test]
fn congruence_carries_the_proofs_of_a_claim() {
    let out = run(&format!(
        "{SMALL}same = function (i: Natural = _, j: Natural = _, p: Small(i), q: Small(j), e: i == j)\n\
         \x20   -> pick(p) == pick(q) {{ _ }};\n\
         also = function (i: Natural = _, p: Small(i), q: Small(i)) -> pick(p) == pick(q) {{ .Reflexivity }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Without the equation of the arguments the two calls are not equal.
#[test]
fn congruence_needs_the_equation_of_the_arguments() {
    let out = run(&format!(
        "{SMALL}same = function (i: Natural = _, j: Natural = _, p: Small(i), q: Small(j))\n\
         \x20   -> pick(p) == pick(q) {{ _ }};\n"
    ));
    assert_ne!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The family of the cast in the equality of a dependent field is closed
/// over a value a lambda may not capture, as the casts the checker writes
/// are: `v` is of a type variable, and the field's type names it. The type
/// of `h.items` holds that cast, and `k` is bound at it.
#[test]
fn the_family_of_a_dependent_field_is_closed() {
    let out = run("Spot = type (T: Type = _, v: T, n: Natural) { Spot };\n\
         Tagged = type (T: Type = _, v: T) { Tagged(n: Natural = _, items: Spot(v, n)) };\n\
         get = function (T: Type = _, v: T = _, a: Natural = _, b: Natural = _, x: Spot(v, a) = _, y: Spot(v, b) = _,\n\
         \x20   h: Tagged.Tagged(x) == Tagged.Tagged(y)) -> a == b {\n\
         \x20   k = h.items;\n\
         \x20   h.n\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A function of a length and an array of that length that does not
/// compute on a variable.
const MEASURE: &str = "Items = function (k: Natural) -> Type { Array(u64, k) };\n\
                       measure = function (n: Natural = _, xs: Array(u64, n)) -> List(Natural) {\n\
                       \x20   match n { .Zero { .Nil } .Successor(m) { .Prepend(m, .Nil) } }\n\
                       };\n";

/// Congruence at a position a later argument's type depends on: the later
/// arguments are compared after a cast along the equation of the earlier.
#[test]
fn congruence_casts_an_argument_whose_type_depends() {
    let out = run(&format!(
        "{MEASURE}same = function (n: Natural = _, m: Natural = _, xs: Array(u64, n), ys: Array(u64, m) = _, e: n == m,\n\
         \x20   f: cast(value = xs, Family = Items, equal = e) == ys) -> measure(xs) == measure(ys) {{ _ }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The equation of the earlier arguments alone does not make the calls
/// equal: the later arguments differ.
#[test]
fn congruence_compares_the_cast_argument() {
    let out = run(&format!(
        "{MEASURE}same = function (n: Natural = _, m: Natural = _, xs: Array(u64, n), ys: Array(u64, m), e: n == m)\n\
         \x20   -> measure(xs) == measure(ys) {{ _ }};\n"
    ));
    assert_ne!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two function types of two kinds are unequal: a function that runs and
/// an erased one never convert. Where the computed class is not known yet,
/// an instance may make the two one kind, and the equality refutes nothing.
#[test]
fn function_types_of_two_kinds_are_unequal() {
    let out = run(
        "apart = function (e: { function (x: u64) -> u64 } == { ghost function (x: u64) -> u64 }) -> Empty { e };\n\
         also = function (e: { tracked function (x: u64) -> u64 } == { ghost function (x: u64) -> u64 }) -> Empty { e };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run(
        "unknown = function (T: Type = _, e: { ghost function (x: Natural) -> T } == { function (x: Natural) -> T }) -> Empty { e };\n",
    );
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}
