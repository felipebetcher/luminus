//! The integer types and the literals (`lang.md` 2.11): `FixedInteger` as the one
//! declared former of the eight types, a literal typed by its place, and the
//! size of each type (`lang.md` 3.3).
//!
//! The library of a test is two small files written as the library writes
//! them: `Natural`, `Integer`, `Unit` and `NoSize` in the prelude, and `Sign`,
//! `Width`, `FixedInteger` and its eight definitions in `fixed_integers.lus`.

use crate::elab_lib;
use elab_lib::{Out, as_written};

fn run(text: &str) -> Out {
    as_written(&elab_lib::over(&lus_testkit::suite_dir!(), text))
}

/// The codes of the elaborator and then those of the passes.
fn codes(out: &Out) -> Vec<String> {
    let mut found = out.codes();
    found.extend(out.pass_codes());
    found
}

fn none() -> Vec<String> {
    Vec::new()
}

/// The eight names, each with its sign, its width, its lowest value and its
/// highest.
const TYPES: [(&str, &str, &str, &str, &str); 8] = [
    ("u8", "Unsigned", "Bits8", "0", "255"),
    ("u16", "Unsigned", "Bits16", "0", "65535"),
    ("u32", "Unsigned", "Bits32", "0", "4294967295"),
    ("u64", "Unsigned", "Bits64", "0", "18446744073709551615"),
    ("i8", "Signed", "Bits8", "-128", "127"),
    ("i16", "Signed", "Bits16", "-32768", "32767"),
    ("i32", "Signed", "Bits32", "-2147483648", "2147483647"),
    (
        "i64",
        "Signed",
        "Bits64",
        "-9223372036854775808",
        "9223372036854775807",
    ),
];

/// The number after a decimal number that is not below zero.
fn one_more(text: &str) -> String {
    let number: u128 = text.parse().unwrap_or(0);
    (number + 1).to_string()
}

/// The number before a decimal number that is not above zero.
fn one_less(text: &str) -> String {
    let number: u128 = text.trim_start_matches('-').parse().unwrap_or(0);
    format!("-{}", number + 1)
}

// ---- the former ------------------------------------------------------------

#[test]
fn each_of_the_eight_names_is_the_former_at_its_keys() {
    for (name, _, _, _, _) in TYPES {
        let out = run(&lus_testkit::program!(&format!(
            "each_of_the_eight_names_is_the_former_at_its_keys_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
    }
}

#[test]
fn a_call_finds_the_sign_and_the_width_from_the_type_of_an_operand() {
    let out = run(&lus_testkit::program!(
        "a_call_finds_the_sign_and_the_width_from_the_type_of_an_operand"
    ));
    assert_eq!(codes(&out), none());
    assert!(out.dump.contains("keep(Signed, Bits32, y)"), "{}", out.dump);
}

#[test]
fn two_integer_types_are_the_same_when_their_signs_and_their_widths_are() {
    let sign = run(&lus_testkit::program!(
        "two_integer_types_are_the_same_when_their_signs_and_their_widths_are"
    ));
    assert_eq!(sign.codes(), vec!["LUS2001"]);
    assert_eq!(sign.field("expected"), vec!["i32"]);
    assert_eq!(sign.field("found"), vec!["u32"]);
    let width = run(&lus_testkit::program!(
        "two_integer_types_are_the_same_when_their_signs_and_their_widths_are_2"
    ));
    assert_eq!(width.codes(), vec!["LUS2001"]);
    // The keys of the result are found from the operand, so a result of
    // another type is refused as well.
    let call = run(&lus_testkit::program!(
        "two_integer_types_are_the_same_when_their_signs_and_their_widths_are_3"
    ));
    assert_eq!(call.codes(), vec!["LUS2001"]);
}

// ---- the literals ----------------------------------------------------------

#[test]
fn a_literal_is_a_u64_where_one_is_expected_under_either_spelling() {
    let out = run(&lus_testkit::program!(
        "a_literal_is_a_u64_where_one_is_expected_under_either_spelling"
    ));
    assert_eq!(codes(&out), none());
    assert!(out.dump.contains("five = 5"), "{}", out.dump);
    assert!(out.dump.contains("six = 6"), "{}", out.dump);
    assert!(
        out.dump.contains("most = 18446744073709551615"),
        "{}",
        out.dump
    );
}

#[test]
fn a_literal_above_the_highest_value_of_its_type_names_the_range() {
    for (name, _, _, lowest, highest) in TYPES {
        let literal = one_more(highest);
        let out = run(&lus_testkit::program!(&format!(
            "a_literal_above_the_highest_value_of_its_type_names_the_range_{name}"
        )));
        assert_eq!(out.codes(), vec!["LUS2015"], "{name}");
        assert_eq!(out.field("literal"), vec![literal.clone()], "{name}");
        assert_eq!(out.field("type"), vec![name], "{name}");
        assert_eq!(out.field("lowest"), vec![lowest], "{name}");
        assert_eq!(out.field("highest"), vec![highest], "{name}");
        assert_eq!(
            out.messages(),
            vec![format!(
                "`{literal}` does not fit `{name}`, which holds `{lowest}` to `{highest}`"
            )],
            "{name}"
        );
    }
}

#[test]
fn a_literal_below_the_lowest_value_of_its_type_names_the_range() {
    for (name, _, _, lowest, highest) in TYPES {
        let literal = one_less(lowest);
        let out = run(&lus_testkit::program!(&format!(
            "a_literal_below_the_lowest_value_of_its_type_names_the_range_{name}"
        )));
        assert_eq!(out.codes(), vec!["LUS2015"], "{name}");
        assert_eq!(out.field("literal"), vec![literal], "{name}");
        assert_eq!(out.field("lowest"), vec![lowest], "{name}");
        assert_eq!(out.field("highest"), vec![highest], "{name}");
    }
}

#[test]
fn minus_zero_is_zero_of_an_unsigned_type() {
    let out = run(&lus_testkit::program!(
        "minus_zero_is_zero_of_an_unsigned_type"
    ));
    assert_eq!(codes(&out), none());
    assert!(out.dump.contains("n = 0"), "{}", out.dump);
}

#[test]
fn a_literal_in_the_range_of_each_type_is_a_literal_of_that_type() {
    for (name, _, _, lowest, highest) in TYPES {
        for (case, literal) in [lowest, highest, "0"].into_iter().enumerate() {
            let out = run(&lus_testkit::program!(&format!(
                "a_literal_in_the_range_of_each_type_is_a_literal_of_that_type_{name}_case_{}",
                case + 1
            )));
            assert_eq!(codes(&out), none(), "{name} = {literal}");
            assert!(
                out.dump.contains(&format!("n = {literal}\n")),
                "{name} = {literal} in\n{}",
                out.dump
            );
        }
    }
}

#[test]
fn two_literals_of_one_type_are_the_same_when_their_numbers_are() {
    let same = run(&lus_testkit::program!(
        "two_literals_of_one_type_are_the_same_when_their_numbers_are"
    ));
    assert_eq!(codes(&same), none());
    let apart = run(&lus_testkit::program!(
        "two_literals_of_one_type_are_the_same_when_their_numbers_are_2"
    ));
    assert_eq!(apart.codes(), vec!["LUS2001"]);
}

#[test]
fn a_literal_operand_of_a_narrow_type_takes_the_keys_of_the_other() {
    let out = run(&lus_testkit::program!(
        "a_literal_operand_of_a_narrow_type_takes_the_keys_of_the_other"
    ));
    assert_eq!(codes(&out), none());
    assert!(
        out.dump.contains("pick(Signed, Bits16, -5, y)"),
        "{}",
        out.dump
    );
}

#[test]
fn a_literal_where_an_int_is_expected_is_one_of_its_two_constructors() {
    let out = run(&lus_testkit::program!(
        "a_literal_where_an_int_is_expected_is_one_of_its_two_constructors"
    ));
    assert_eq!(codes(&out), none());
    for line in [
        "five = NonNegative(5)",
        "zero = NonNegative(0)",
        "minus_one = Negative(0)",
        "minus_three = Negative(2)",
        "minus_zero = NonNegative(0)",
        "far = Negative(340282366920938463463374607431768211455)",
    ] {
        assert!(out.dump.contains(line), "{line} in\n{}", out.dump);
    }
}

#[test]
fn a_literal_and_the_constructor_it_stands_for_are_one_int() {
    let out = run(&lus_testkit::program!(
        "a_literal_and_the_constructor_it_stands_for_are_one_int"
    ));
    assert_eq!(codes(&out), none());
    let apart = run(&lus_testkit::program!(
        "a_literal_and_the_constructor_it_stands_for_are_one_int_2"
    ));
    assert_eq!(apart.codes(), vec!["LUS2001"]);
}

#[test]
fn a_literal_where_a_nat_is_expected_is_a_closed_nat() {
    let out = run(&lus_testkit::program!(
        "a_literal_where_a_nat_is_expected_is_a_closed_nat"
    ));
    assert_eq!(codes(&out), none());
    assert!(out.dump.contains("n = 3"), "{}", out.dump);
}

#[test]
fn a_negative_literal_is_no_nat() {
    let out = run(&lus_testkit::program!("a_negative_literal_is_no_nat"));
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("expected"), vec!["Natural"]);
    assert_eq!(out.field("found"), vec!["a negative number"]);
}

#[test]
fn a_negative_literal_with_no_type_asked_cannot_be_inferred() {
    let out = run(&lus_testkit::program!(
        "a_negative_literal_with_no_type_asked_cannot_be_inferred"
    ));
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

#[test]
fn a_literal_where_another_type_is_expected_is_a_mismatch() {
    let out = run(&lus_testkit::program!(
        "a_literal_where_another_type_is_expected_is_a_mismatch"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("found"), vec!["a negative number"]);
}

#[test]
fn a_literal_operand_takes_the_keys_the_other_operand_gives() {
    let out = run(&lus_testkit::program!(
        "a_literal_operand_takes_the_keys_the_other_operand_gives"
    ));
    assert_eq!(codes(&out), none());
    assert!(
        out.dump.contains("pick(Unsigned, Bits64, 5, y)"),
        "{}",
        out.dump
    );
    // The literal does not fit the type the other operand gives.
    let small = run(&lus_testkit::program!(
        "a_literal_operand_takes_the_keys_the_other_operand_gives_2"
    ));
    assert_eq!(small.codes(), vec!["LUS2015"]);
    assert_eq!(small.field("type"), vec!["u8"]);
}

#[test]
fn a_literal_at_keys_that_are_not_closed_is_an_error() {
    let out = run(&lus_testkit::program!(
        "a_literal_at_keys_that_are_not_closed_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS2002"]);
    let half = run(&lus_testkit::program!(
        "a_literal_at_keys_that_are_not_closed_is_an_error_2"
    ));
    assert_eq!(half.codes(), vec!["LUS2002"]);
}

// ---- the size --------------------------------------------------------------

#[test]
fn each_integer_type_has_the_size_of_its_width() {
    for (name, _, _, _, _) in TYPES {
        let out = run(&lus_testkit::program!(&format!(
            "each_integer_type_has_the_size_of_its_width_{name}"
        )));
        assert_eq!(codes(&out), vec!["LUS3003"], "{name}");
        assert_eq!(
            out.field("reason"),
            vec!["`FixedInteger` is in the backend's table"],
            "{name}"
        );
    }
}

#[test]
fn a_field_of_an_integer_type_gives_its_tuple_a_size() {
    let out = run(&lus_testkit::program!(
        "a_field_of_an_integer_type_gives_its_tuple_a_size"
    ));
    assert_eq!(codes(&out), vec!["LUS3003"]);
}

#[test]
fn an_integer_type_at_a_width_that_is_not_closed_counts_as_having_a_size() {
    let out = run(&lus_testkit::program!(
        "an_integer_type_at_a_width_that_is_not_closed_counts_as_having_a_size"
    ));
    assert_eq!(codes(&out), vec!["LUS3003"]);
    // The sign says nothing of the size: a closed width is enough.
    let sign = run(&lus_testkit::program!(
        "an_integer_type_at_a_width_that_is_not_closed_counts_as_having_a_size_2"
    ));
    assert_eq!(codes(&sign), vec!["LUS3003"]);
    assert_eq!(
        sign.field("reason"),
        vec!["`FixedInteger` is in the backend's table"]
    );
}
