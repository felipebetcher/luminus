//! Claims and the equality that computes from its type (`lang.md` 1.3,
//! rule 4, and 1.5): two proofs of one claim are one value, a `match` on a
//! proof gives no data out of it, `Equal` computes where a function, a tuple or
//! another form meets it, and a cast along a proof computes where its two
//! sides are one. Each program is written over `std/` as it is.

use crate::std_lib;
use std_lib::run;

/// Two proofs of one claim are skipped where a former declares them: the
/// two applications are one type.
#[test]
fn two_proofs_of_one_claim_are_one_value() {
    let out = run(&lus_testkit::program!(
        "two_proofs_of_one_claim_are_one_value"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The same with data in the place of the proof is a mismatch.
#[test]
fn two_values_of_data_are_not_one() {
    let out = run(&lus_testkit::program!("two_values_of_data_are_not_one"));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// `proposition` stands before `type` and `Type` only: on a binder it is LUS2018.
#[test]
fn prop_on_a_binder_is_refused() {
    let out = run(&lus_testkit::program!("prop_on_a_binder_is_refused"));
    assert_eq!(out.codes, vec!["LUS2018".to_string()], "{}", out.text);
}

/// `proposition Type` holds the claims and no other type.
#[test]
fn prop_type_holds_the_claims_only() {
    let out = run(&lus_testkit::program!("prop_type_holds_the_claims_only"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run(&lus_testkit::program!("prop_type_holds_the_claims_only_2"));
    assert_eq!(out.codes, vec!["LUS2019".to_string()], "{}", out.text);
}

/// A `match` on a proof of a claim of two constructors gives a claim, and
/// one that gives data is LUS2045.
#[test]
fn a_match_on_a_proof_gives_no_data() {
    let out = run(&lus_testkit::program!("a_match_on_a_proof_gives_no_data"));
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
    let out = run(&lus_testkit::program!("a_match_on_a_proof_gives_no_data_2"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A claim of one constructor whose fields are claims is taken apart
/// wherever any value is expected; one with a field of data only where a
/// claim is.
#[test]
fn a_claim_of_one_constructor_is_taken_apart_by_its_fields() {
    let out = run(&lus_testkit::program!(
        "a_claim_of_one_constructor_is_taken_apart_by_its_fields"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run(&lus_testkit::program!(
        "a_claim_of_one_constructor_is_taken_apart_by_its_fields_2"
    ));
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
}

/// A field of a proof is read only where its type is a claim.
#[test]
fn a_field_of_a_proof_is_read_where_it_is_a_claim() {
    let out = run(&lus_testkit::program!(
        "a_field_of_a_proof_is_read_where_it_is_a_claim"
    ));
    assert_eq!(out.codes, vec!["LUS2045".to_string()], "{}", out.text);
    let out = run(&lus_testkit::program!(
        "a_field_of_a_proof_is_read_where_it_is_a_claim_2"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two functions equal at every point are equal: a function is a proof of
/// their equality.
#[test]
fn two_functions_equal_at_every_point_are_equal() {
    let out = run(&lus_testkit::program!(
        "two_functions_equal_at_every_point_are_equal"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two claims each of which implies the other are equal.
#[test]
fn two_claims_each_implying_the_other_are_equal() {
    let out = run(&lus_testkit::program!(
        "two_claims_each_implying_the_other_are_equal"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// An equality of two constructors computes: of two constructors it is
/// `Empty`, and of one it is the tuple of the equalities of its fields.
#[test]
fn an_equality_of_constructors_computes() {
    let out = run(&lus_testkit::program!(
        "an_equality_of_constructors_computes"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A cast along a lemma computes where its two sides are one: the lemma is
/// never unfolded, and the `match` of `cast` reads the indices.
#[test]
fn a_cast_along_a_lemma_computes_where_its_sides_are_one() {
    let out = run(&lus_testkit::program!(
        "a_cast_along_a_lemma_computes_where_its_sides_are_one"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Eta for tuples and records: a value is its fields again.
#[test]
fn a_value_is_the_tuple_of_its_fields() {
    let out = run(&lus_testkit::program!("a_value_is_the_tuple_of_its_fields"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A value of a type of one constructor with no field is that constructor,
/// its type read off the variable.
#[test]
fn a_value_of_a_type_of_no_field_is_its_constructor() {
    let out = run(&lus_testkit::program!(
        "a_value_of_a_type_of_no_field_is_its_constructor"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two proofs given to a function the scope binds are skipped by the type
/// of that function.
#[test]
fn proofs_given_to_a_variable_are_one() {
    let out = run(&lus_testkit::program!("proofs_given_to_a_variable_are_one"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A constructor cast between two applications of its type whose
/// parameters are equal and not convertible is the constructor of its
/// fields cast: a `match` on it computes.
#[test]
fn a_constructor_cast_along_equal_parameters_computes() {
    let out = run(&lus_testkit::program!(
        "a_constructor_cast_along_equal_parameters_computes"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A `match` on a constructor under a cast whose index is equal to the
/// one the constructor fixes and not convertible with it takes its branch.
#[test]
fn a_match_on_a_constructor_under_a_cast_takes_its_branch() {
    let out = run(&lus_testkit::program!(
        "a_match_on_a_constructor_under_a_cast_takes_its_branch"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two records of one constructor whose later field's type names an
/// earlier field are equal by the equality of the earlier field and, under
/// it, the equality of the later field of the left cast along it with the
/// one of the right; where the earlier fields are one, the cast is gone.
#[test]
fn an_equality_of_dependent_fields_computes() {
    let out = run(&lus_testkit::program!(
        "an_equality_of_dependent_fields_computes"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The same of a tuple type, its sides read by their projections.
#[test]
fn an_equality_of_dependent_tuple_fields_computes() {
    let out = run(&lus_testkit::program!(
        "an_equality_of_dependent_tuple_fields_computes"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The fields of a proof of such an equality are the two equalities, the
/// later one cast along the earlier.
#[test]
fn the_fields_of_a_dependent_equality_are_read() {
    let out = run(&lus_testkit::program!(
        "the_fields_of_a_dependent_equality_are_read"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Equal earlier fields do not make the later ones equal.
#[test]
fn a_dependent_field_is_still_compared() {
    let out = run(&lus_testkit::program!(
        "a_dependent_field_is_still_compared"
    ));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// Congruence is taken at an argument a later claim depends on: the proofs
/// are carried along, and two calls are equal where the arguments are.
#[test]
fn congruence_carries_the_proofs_of_a_claim() {
    let out = run(&lus_testkit::program!(
        "congruence_carries_the_proofs_of_a_claim"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Without the equation of the arguments the two calls are not equal.
#[test]
fn congruence_needs_the_equation_of_the_arguments() {
    let out = run(&lus_testkit::program!(
        "congruence_needs_the_equation_of_the_arguments"
    ));
    assert_ne!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The family of the `ap` in the equality of a dependent field names a
/// value of a type variable: `v`, which the field's type names. It is a
/// function to a sort, erased with an objective result, so it captures
/// anything (`lang.md` 1.5, 2.5). The type of `h.items` holds that cast, and
/// `k` is bound at it.
#[test]
fn the_family_of_a_dependent_field_names_a_value_of_a_type_variable() {
    let out = run(&lus_testkit::program!(
        "the_family_of_a_dependent_field_names_a_value_of_a_type_variable"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Congruence at a position a later argument's type depends on: the later
/// arguments are compared after a cast along the equation of the earlier.
#[test]
fn congruence_casts_an_argument_whose_type_depends() {
    let out = run(&lus_testkit::program!(
        "congruence_casts_an_argument_whose_type_depends"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// The equation of the earlier arguments alone does not make the calls
/// equal: the later arguments differ.
#[test]
fn congruence_compares_the_cast_argument() {
    let out = run(&lus_testkit::program!(
        "congruence_compares_the_cast_argument"
    ));
    assert_ne!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Two function types of two kinds are unequal: a function that runs and
/// an erased one never convert. Where the computed class is not known yet,
/// an instance may make the two one kind, and the equality refutes nothing.
#[test]
fn function_types_of_two_kinds_are_unequal() {
    let out = run(&lus_testkit::program!(
        "function_types_of_two_kinds_are_unequal"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    let out = run(&lus_testkit::program!(
        "function_types_of_two_kinds_are_unequal_2"
    ));
    assert_eq!(out.codes, vec!["LUS2001".to_string()], "{}", out.text);
}

/// A program that the checker and the kernel accept.
fn checks(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// A pattern `.Successor(a)` of a rule of computation matches a literal, a
/// closed `Natural` written with that constructor (`lang.md` 1.5, 2.11).
#[test]
fn a_rule_of_computation_matches_a_literal() {
    checks(&lus_testkit::program!(
        "a_rule_of_computation_matches_a_literal"
    ));
}

/// A proposition of one constructor whose field an index fixes is taken
/// apart where data is expected (rule 4 of `lang.md` 1.3).
#[test]
fn a_proposition_whose_field_an_index_fixes_gives_data() {
    checks(&lus_testkit::program!(
        "a_proposition_whose_field_an_index_fixes_gives_data"
    ));
}

/// The row of `Equal` reads a side of an indexed record by eta (`lang.md`
/// 1.5).
#[test]
fn an_equality_at_an_indexed_record_reads_its_fields() {
    checks(&lus_testkit::program!(
        "an_equality_at_an_indexed_record_reads_its_fields"
    ));
}

/// A `match` on a quotient whose type depends on the class owes the branch
/// at one value cast to the type at the other (`lang.md` 2.6).
#[test]
fn a_match_on_a_quotient_whose_type_depends_on_the_class() {
    checks(&lus_testkit::program!(
        "a_match_on_a_quotient_whose_type_depends_on_the_class"
    ));
}
