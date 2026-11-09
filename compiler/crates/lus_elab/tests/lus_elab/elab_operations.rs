//! The operators at the type of their operands (`lang.md` 2.12): each is
//! the call of one operation of `fixed_integers.lus`, declared once for the eight
//! integer types, with the sign and the width found from an operand and with
//! what the operation owes left as holes.
//!
//! The library of a test is the real `std/`: the formers and the operations
//! are the ones of `fixed_integers.lus` (`lang.md` 2.11 and 2.12). A test of
//! a library that lacks an operation or the module of an address has a
//! small `lib/` of its own.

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

/// Two unsigned types and two signed ones, each with its keys and the number
/// of its bits.
const TYPES: [(&str, &str, &str, u32); 4] = [
    ("u8", "Unsigned", "Bits8", 8),
    ("u64", "Unsigned", "Bits64", 64),
    ("i16", "Signed", "Bits16", 16),
    ("i32", "Signed", "Bits32", 32),
];

/// The two unsigned types of [`TYPES`].
fn unsigned() -> impl Iterator<Item = (&'static str, &'static str, u32)> {
    TYPES
        .into_iter()
        .filter(|(_, sign, _, _)| *sign == "Unsigned")
        .map(|(name, _, width, bits)| (name, width, bits))
}

/// The two signed types of [`TYPES`].
fn signed() -> impl Iterator<Item = (&'static str, &'static str)> {
    TYPES
        .into_iter()
        .filter(|(_, sign, _, _)| *sign == "Signed")
        .map(|(name, _, width, _)| (name, width))
}

// ---- what owes nothing ------------------------------------------------------

#[test]
fn an_operation_on_bits_is_called_at_the_keys_of_its_operands() {
    for (name, sign, width, _) in TYPES {
        for operation in ["and", "or", "xor"] {
            let out = run(&lus_testkit::program!(&format!(
                "an_operation_on_bits_is_called_at_the_keys_of_its_operands_{name}_{operation}"
            )));
            assert_eq!(codes(&out), none(), "{name} {operation}");
            let call = format!("{operation}({sign}, {width}, a, b)");
            assert!(out.dump.contains(&call), "{name} {operation}: {}", out.dump);
        }
    }
}

#[test]
fn a_comparison_is_a_dec_of_the_order_and_of_the_equation_at_either_sign() {
    for (name, sign, width, _) in TYPES {
        let out = run(&lus_testkit::program!(&format!(
            "a_comparison_is_a_dec_of_the_order_and_of_the_equation_at_either_sign_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        let less = format!("less({sign}, {width}, a, b)");
        let same = format!("equal({sign}, {width}, a, b)");
        assert!(out.dump.contains(&less), "{name}: {}", out.dump);
        assert!(out.dump.contains(&same), "{name}: {}", out.dump);
    }
}

#[test]
fn a_comparison_is_matched_where_it_stands() {
    for (name, _, _, _) in TYPES {
        let out = run(&lus_testkit::program!(&format!(
            "a_comparison_is_matched_where_it_stands_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
    }
}

// ---- a literal operand -----------------------------------------------------

#[test]
fn a_literal_operand_takes_the_type_of_the_other_on_either_side() {
    for (name, sign, width, _) in TYPES {
        let out = run(&lus_testkit::program!(&format!(
            "a_literal_operand_takes_the_type_of_the_other_on_either_side_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        let right = format!("and({sign}, {width}, a, 3)");
        let left = format!("and({sign}, {width}, 3, a)");
        assert!(out.dump.contains(&right), "{name}: {}", out.dump);
        assert!(out.dump.contains(&left), "{name}: {}", out.dump);
    }
}

#[test]
fn a_literal_operand_that_does_not_fit_the_type_of_the_other_is_refused() {
    let out = run(&lus_testkit::program!(
        "a_literal_operand_that_does_not_fit_the_type_of_the_other_is_refused"
    ));
    assert_eq!(out.codes(), vec!["LUS2015"]);
    assert_eq!(out.field("type"), vec!["u8"]);
    let negative = run(&lus_testkit::program!(
        "a_literal_operand_that_does_not_fit_the_type_of_the_other_is_refused_2"
    ));
    assert_eq!(negative.codes(), vec!["LUS2015"]);
    let signed = run(&lus_testkit::program!(
        "a_literal_operand_that_does_not_fit_the_type_of_the_other_is_refused_3"
    ));
    assert_eq!(codes(&signed), none());
}

#[test]
fn two_literals_give_no_sign_and_no_width() {
    let out = run(&lus_testkit::program!(
        "two_literals_give_no_sign_and_no_width"
    ));
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

#[test]
fn two_operands_of_two_types_are_a_type_error() {
    let width = run(&lus_testkit::program!(
        "two_operands_of_two_types_are_a_type_error"
    ));
    assert_eq!(width.codes(), vec!["LUS2001"]);
    assert_eq!(
        width.field("expected"),
        vec!["FixedInteger(Unsigned, Bits8)"]
    );
    assert_eq!(width.field("found"), vec!["u16"]);
    let sign = run(&lus_testkit::program!(
        "two_operands_of_two_types_are_a_type_error_2"
    ));
    assert_eq!(sign.codes(), vec!["LUS2001"]);
    let other = run(&lus_testkit::program!(
        "two_operands_of_two_types_are_a_type_error_3"
    ));
    assert_eq!(other.codes(), vec!["LUS2001"]);
    assert_eq!(
        other.field("expected"),
        vec!["an integer type or a float type"]
    );
    assert_eq!(other.field("found"), vec!["Natural"]);
}

// ---- what an operator owes, on an unsigned type ----------------------------

#[test]
fn a_sum_of_an_unsigned_type_owes_that_it_is_below_pow2_of_the_width() {
    for (name, width, _) in unsigned() {
        let out = run(&lus_testkit::program!(&format!(
            "a_sum_of_an_unsigned_type_owes_that_it_is_below_pow2_of_the_width_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        let call = format!("fixed_integer_sum(Unsigned, {width}, a, b, ");
        assert!(out.dump.contains(&call), "{name}: {}", out.dump);
        // With no bound in scope the hole fails, and names what is owed.
        let bare = run(&lus_testkit::program!(&format!(
            "a_sum_of_an_unsigned_type_owes_that_it_is_below_pow2_of_the_width_{name}_2"
        )));
        assert_eq!(bare.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(bare.field("goal"), vec!["Fits(Sum, a, b)"], "{name}");
    }
}

#[test]
fn a_difference_of_an_unsigned_type_owes_that_it_is_not_below_zero() {
    for (name, width, _) in unsigned() {
        let out = run(&lus_testkit::program!(&format!(
            "a_difference_of_an_unsigned_type_owes_that_it_is_not_below_zero_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        let call = format!("fixed_integer_difference(Unsigned, {width}, a, b, ");
        assert!(out.dump.contains(&call), "{name}: {}", out.dump);
        let bare = run(&lus_testkit::program!(&format!(
            "a_difference_of_an_unsigned_type_owes_that_it_is_not_below_zero_{name}_2"
        )));
        assert_eq!(bare.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(bare.field("goal"), vec!["Fits(Difference, a, b)"], "{name}");
    }
}

#[test]
fn a_product_of_an_unsigned_type_owes_that_it_fits() {
    for (name, width, _) in unsigned() {
        let out = run(&lus_testkit::program!(&format!(
            "a_product_of_an_unsigned_type_owes_that_it_fits_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        let call = format!("fixed_integer_product(Unsigned, {width}, a, b, ");
        assert!(out.dump.contains(&call), "{name}: {}", out.dump);
    }
}

#[test]
fn a_division_of_an_unsigned_type_owes_that_the_divisor_is_not_zero() {
    for (name, width, _) in unsigned() {
        for (op, operation) in [
            ("/", "fixed_integer_quotient"),
            ("%", "fixed_integer_remainder"),
        ] {
            // By a literal it is decided.
            let out = run(&lus_testkit::program!(&format!(
                "a_division_of_an_unsigned_type_owes_that_the_divisor_is_not_zero_{name}_{operation}"
            )));
            assert_eq!(codes(&out), none(), "{name} {op}");
            let call = format!("{operation}(Unsigned, {width}, a, 3, ");
            assert!(out.dump.contains(&call), "{name} {op}: {}", out.dump);
            let zero = run(&lus_testkit::program!(&format!(
                "a_division_of_an_unsigned_type_owes_that_the_divisor_is_not_zero_{name}_{operation}_2"
            )));
            assert_eq!(zero.codes().len(), 1, "{name} {op}");
            // Of a variable it is a fact in scope.
            let given = run(&lus_testkit::program!(&format!(
                "a_division_of_an_unsigned_type_owes_that_the_divisor_is_not_zero_{name}_{operation}_3"
            )));
            assert_eq!(codes(&given), none(), "{name} {op}");
        }
    }
}

/// A division by a variable that nothing says is not zero fails, and the
/// error shows what it owes, `NotZero(b)`, with `b = 0`: not the `Empty`
/// that is left once the `Not` is opened (`lang.md` 8, LUS3001).
#[test]
fn a_division_by_a_variable_shows_the_goal_it_owes() {
    for (name, _, _) in unsigned() {
        for (case, op) in ["/", "%"].into_iter().enumerate() {
            let out = run(&lus_testkit::program!(&format!(
                "a_division_by_a_variable_shows_the_goal_it_owes_{name}_case_{}",
                case + 1
            )));
            assert_eq!(out.codes(), vec!["LUS3001"], "{name} {op}");
            assert_eq!(out.field("goal"), vec!["NotZero(b)".to_string()]);
            let message = out.messages().concat();
            assert!(message.contains("`NotZero(b)`"), "{message}");
            assert!(message.contains("break it"), "{message}");
            assert_eq!(
                out.field("counterexample"),
                vec!["natural(b)=0".to_string()]
            );
        }
    }
}

#[test]
fn a_shift_of_an_unsigned_type_owes_that_the_count_is_below_the_width() {
    for (name, width, bits) in unsigned() {
        for op in ["shift_left", "shift_right"] {
            let out = run(&lus_testkit::program!(&format!(
                "a_shift_of_an_unsigned_type_owes_that_the_count_is_below_the_width_{name}_{op}"
            )));
            assert_eq!(codes(&out), none(), "{name} {op}");
            let call = format!("{op}(Unsigned, {width}, a, 3, ");
            assert!(out.dump.contains(&call), "{name} {op}: {}", out.dump);
            // A count of the width itself is one too many.
            let wide = run(&lus_testkit::program!(&format!(
                "a_shift_of_an_unsigned_type_owes_that_the_count_is_below_the_width_{name}_{op}_2"
            )));
            assert_eq!(wide.codes(), vec!["LUS3001"], "{name} {op}");
            assert_eq!(wide.field("goal"), vec![format!("Shifts({bits})")]);
        }
    }
}

// ---- what an operator owes, on a signed type -------------------------------

#[test]
fn arithmetic_of_a_signed_type_owes_its_two_bounds_over_int() {
    for (name, width) in signed() {
        for (op, former, operation, arithmetic) in [
            ("+", "Add", "fixed_integer_sum", "Sum"),
            ("-", "Sub", "fixed_integer_difference", "Difference"),
        ] {
            // With nothing in scope the lower bound, the first of the two,
            // is what fails.
            let bare = run(&lus_testkit::program!(&format!(
                "arithmetic_of_a_signed_type_owes_its_two_bounds_over_int_{name}_{former}"
            )));
            assert_eq!(bare.codes(), vec!["LUS3001"], "{name} {op}");
            let goal = format!("Fits({arithmetic}, a, b)");
            assert_eq!(bare.field("goal"), vec![goal], "{name} {op}");
            // Of two operands that are small both bounds are decided.
            let out = run(&lus_testkit::program!(&format!(
                "arithmetic_of_a_signed_type_owes_its_two_bounds_over_int_{name}_{former}_2"
            )));
            assert_eq!(codes(&out), none(), "{name} {op}");
            let call = format!("{operation}(Signed, {width}, a, b, ");
            assert!(out.dump.contains(&call), "{name} {op}: {}", out.dump);
        }
    }
}

#[test]
fn a_sum_of_a_signed_type_that_does_not_fit_is_refused() {
    for (name, _) in signed() {
        // Two numbers that are not below zero: the sum is not below the
        // lowest value, and nothing says it is not above the highest.
        let above = run(&lus_testkit::program!(&format!(
            "a_sum_of_a_signed_type_that_does_not_fit_is_refused_{name}"
        )));
        assert_eq!(above.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(above.field("goal"), vec!["Under(Sum, a, b)"], "{name}");
        // Two numbers that are not above zero: the lower bound fails.
        let below = run(&lus_testkit::program!(&format!(
            "a_sum_of_a_signed_type_that_does_not_fit_is_refused_{name}_2"
        )));
        assert_eq!(below.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(below.field("goal"), vec!["Fits(Sum, a, b)"], "{name}");
        // One of each sign always fits.
        let mixed = run(&lus_testkit::program!(&format!(
            "a_sum_of_a_signed_type_that_does_not_fit_is_refused_{name}_3"
        )));
        assert_eq!(codes(&mixed), none(), "{name}");
    }
}

#[test]
fn a_product_of_a_signed_type_is_decided_by_a_literal_and_not_of_two_variables() {
    for (name, _) in signed() {
        let out = run(&lus_testkit::program!(&format!(
            "a_product_of_a_signed_type_is_decided_by_a_literal_and_not_of_two_variables_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        // A product of two variables is read as their product, and the
        // facts of products decide neither that it fits nor that it does
        // not: the hole is not decided (`lang.md` 3.1).
        let two = run(&lus_testkit::program!(&format!(
            "a_product_of_a_signed_type_is_decided_by_a_literal_and_not_of_two_variables_{name}_2"
        )));
        assert_eq!(two.codes(), vec!["LUS3008"], "{name}");
        // The goal shown is the half of `Fits` that is not decided.
        let goal = two.field("goal");
        assert!(
            goal.iter().all(|goal| goal.ends_with("(Product, a, b)")),
            "{name}: {goal:?}"
        );
    }
}

#[test]
fn a_division_of_a_signed_type_by_a_literal_is_decided_and_rounds_towards_zero() {
    let out = run(&lus_testkit::program!(
        "a_division_of_a_signed_type_by_a_literal_is_decided_and_rounds_towards_zero"
    ));
    assert_eq!(codes(&out), none());
    assert!(
        out.dump
            .contains("fixed_integer_quotient(Signed, Bits16, a, 2, "),
        "{}",
        out.dump
    );
    // The quotient of the highest value is the highest quotient.
    let tight = run(&lus_testkit::program!(
        "a_division_of_a_signed_type_by_a_literal_is_decided_and_rounds_towards_zero_2"
    ));
    assert_eq!(tight.codes(), vec!["LUS3001"]);
    assert_eq!(
        tight.field("counterexample"),
        vec!["integer(h)=16383", "integer(a)=32766"]
    );
    let zero = run(&lus_testkit::program!(
        "a_division_of_a_signed_type_by_a_literal_is_decided_and_rounds_towards_zero_3"
    ));
    assert_eq!(zero.codes().len(), 1);
}

#[test]
fn a_shift_of_a_signed_type_owes_two_facts_of_its_count() {
    for (name, _) in signed() {
        for op in ["shift_left", "shift_right"] {
            // That the count is not below zero is the first of the two.
            let bare = run(&lus_testkit::program!(&format!(
                "a_shift_of_a_signed_type_owes_two_facts_of_its_count_{name}_{op}"
            )));
            assert_eq!(bare.codes(), vec!["LUS3001"], "{name} {op}");
            assert_eq!(bare.field("goal"), vec!["Counts(b)"], "{name} {op}");
            // That it is below the width is the second.
            let half = run(&lus_testkit::program!(&format!(
                "a_shift_of_a_signed_type_owes_two_facts_of_its_count_{name}_{op}_2"
            )));
            assert_eq!(half.codes(), vec!["LUS3001"], "{name} {op}");
            assert_eq!(half.field("goal"), vec!["Shifts(b)"], "{name} {op}");
            let out = run(&lus_testkit::program!(&format!(
                "a_shift_of_a_signed_type_owes_two_facts_of_its_count_{name}_{op}_3"
            )));
            assert_eq!(codes(&out), none(), "{name} {op}");
        }
    }
}

// ---- the value of an integer is in the range of its type -------------------

#[test]
fn a_nat_is_below_pow2_of_the_width_of_its_type() {
    for (name, _, bits) in unsigned() {
        let out = run(&lus_testkit::program!(&format!(
            "a_nat_is_below_pow2_of_the_width_of_its_type_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        // One less is the highest value, which the type holds.
        let highest = (1u128 << bits) - 1;
        let tight = run(&lus_testkit::program!(&format!(
            "a_nat_is_below_pow2_of_the_width_of_its_type_{name}_2"
        )));
        assert_eq!(tight.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(
            tight.field("counterexample"),
            vec![format!("natural(a)={highest}")],
            "{name}"
        );
    }
}

#[test]
fn an_int_of_a_signed_type_is_within_the_range_of_the_type() {
    let out = run(&lus_testkit::program!(
        "an_int_of_a_signed_type_is_within_the_range_of_the_type"
    ));
    assert_eq!(codes(&out), none());
    let low = run(&lus_testkit::program!(
        "an_int_of_a_signed_type_is_within_the_range_of_the_type_2"
    ));
    assert_eq!(low.codes(), vec!["LUS3001"]);
    assert_eq!(low.field("counterexample"), vec!["integer(a)=-32768"]);
    let high = run(&lus_testkit::program!(
        "an_int_of_a_signed_type_is_within_the_range_of_the_type_3"
    ));
    assert_eq!(high.codes(), vec!["LUS3001"]);
    assert_eq!(high.field("counterexample"), vec!["integer(a)=32767"]);
}

#[test]
fn an_int_of_an_unsigned_type_is_its_nat() {
    let out = run(&lus_testkit::program!(
        "an_int_of_an_unsigned_type_is_its_nat"
    ));
    assert_eq!(codes(&out), none());
}

#[test]
fn the_order_of_a_signed_type_is_decided() {
    for (name, _) in signed() {
        // It is transitive, and of two values that differ one is below the
        // other.
        let out = run(&lus_testkit::program!(&format!(
            "the_order_of_a_signed_type_is_decided_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        // Without the hypothesis that the two differ they may be the same.
        let same = run(&lus_testkit::program!(&format!(
            "the_order_of_a_signed_type_is_decided_{name}_2"
        )));
        assert_eq!(same.codes(), vec!["LUS3001"], "{name}");
    }
}

#[test]
fn two_integers_that_are_equal_have_one_value() {
    // An `Equal` between two integers identifies their values (`lang.md` 3.1),
    // on an unsigned type and on a signed one.
    for (name, _, _, _) in TYPES {
        let out = run(&lus_testkit::program!(&format!(
            "two_integers_that_are_equal_have_one_value_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        let apart = run(&lus_testkit::program!(&format!(
            "two_integers_that_are_equal_have_one_value_{name}_2"
        )));
        assert_eq!(apart.codes(), vec!["LUS3001"], "{name}");
    }
}

// ---- a division by a literal -----------------------------------------------

#[test]
fn a_quotient_and_a_remainder_by_a_literal_are_interpreted() {
    for (name, _, _) in unsigned() {
        let out = run(&lus_testkit::program!(&format!(
            "a_quotient_and_a_remainder_by_a_literal_are_interpreted_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        let tight = run(&lus_testkit::program!(&format!(
            "a_quotient_and_a_remainder_by_a_literal_are_interpreted_{name}_2"
        )));
        assert_eq!(tight.codes(), vec!["LUS3001"], "{name}");
    }
}

#[test]
fn the_middle_of_two_bounds_is_between_them() {
    // The sum of the two bounds may not fit, so the middle is written from
    // the lower one.
    let out = run(&lus_testkit::program!(
        "the_middle_of_two_bounds_is_between_them"
    ));
    assert_eq!(codes(&out), none());
}

// ---- the equation an operator leaves ---------------------------------------

#[test]
fn the_equation_of_an_operator_is_a_hypothesis_of_a_later_hole() {
    for (name, _, _) in unsigned() {
        // The sum is `natural_sum(natural(a), natural(b))`, so `b` is not above it.
        let out = run(&lus_testkit::program!(&format!(
            "the_equation_of_an_operator_is_a_hypothesis_of_a_later_hole_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        // Without the equation of the sum nothing says so.
        let apart = run(&lus_testkit::program!(&format!(
            "the_equation_of_an_operator_is_a_hypothesis_of_a_later_hole_{name}_2"
        )));
        assert_eq!(apart.codes(), vec!["LUS3001"], "{name}");
    }
}

#[test]
fn operators_are_bound_left_to_right_each_at_the_type_of_its_operands() {
    let out = run(&lus_testkit::program!(
        "operators_are_bound_left_to_right_each_at_the_type_of_its_operands"
    ));
    assert_eq!(codes(&out), none());
    for call in ["and(Signed, Bits16, a, b)", "xor(Signed, Bits16, c, 1)"] {
        assert!(out.dump.contains(call), "{}", out.dump);
    }
    assert!(out.dump.contains("or(Signed, Bits16, "), "{}", out.dump);
}

// ---- nat and int of a literal ----------------------------------------------

#[test]
fn nat_of_a_literal_is_that_literal_as_a_nat() {
    for (name, _, _) in unsigned() {
        let out = run(&lus_testkit::program!(&format!(
            "nat_of_a_literal_is_that_literal_as_a_nat_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
    }
}

#[test]
fn int_of_a_literal_is_that_literal_as_an_int() {
    for (name, _, _, _) in TYPES {
        let out = run(&lus_testkit::program!(&format!(
            "int_of_a_literal_is_that_literal_as_an_int_{name}"
        )));
        assert_eq!(codes(&out), none(), "{name}");
    }
    for (name, _) in signed() {
        let out = run(&lus_testkit::program!(&format!(
            "int_of_a_literal_is_that_literal_as_an_int_{name}_2"
        )));
        assert_eq!(codes(&out), none(), "{name}");
        let other = run(&lus_testkit::program!(&format!(
            "int_of_a_literal_is_that_literal_as_an_int_{name}_3"
        )));
        assert_eq!(other.codes().len(), 1, "{name}");
    }
}

// ---- two addresses ----------------------------------------------------------

#[test]
fn two_addresses_are_compared_by_their_numbers() {
    let out = as_written(&lus_testkit::program_files!(
        "two_addresses_are_compared_by_their_numbers"
    ));
    assert_eq!(codes(&out), none());
    assert!(
        out.dump.contains("decide_address_equal(u8, a, b)"),
        "{}",
        out.dump
    );
    // No other operator takes an address.
    let less = as_written(&lus_testkit::program_files!(
        "two_addresses_are_compared_by_their_numbers_2"
    ));
    assert_eq!(less.codes(), vec!["LUS2001"]);
    assert_eq!(
        less.field("expected"),
        vec!["an integer type or a float type"]
    );
}

// ---- the operations on literals ---------------------------------------------

#[test]
fn an_operation_on_two_literals_is_the_value_its_equation_names() {
    // The keys are written: two literals give none. What arithmetic owes on
    // a signed type is a fact of `Integer`, so the signed cases are the
    // operations that owe nothing.
    // Each case is an operation of `fixed_integers.lus` on two literals, at keys
    // written out, beside the value its equation names; its second program
    // names 5, which no case gives.
    for case in 1..=13 {
        let name =
            format!("an_operation_on_two_literals_is_the_value_its_equation_names_case_{case}");
        let out = run(&lus_testkit::program!(&name));
        assert_eq!(codes(&out), none(), "{name}");
        let other = run(&lus_testkit::program!(&format!("{name}_2")));
        assert_eq!(other.codes().len(), 1, "{name}_2");
    }
}

#[test]
fn an_operation_whose_result_does_not_fit_has_no_value() {
    // The sum is one past the highest value of a `u8`, so the hole of what
    // the operation owes fails and the call computes nothing.
    let out = run(&lus_testkit::program!(
        "an_operation_whose_result_does_not_fit_has_no_value"
    ));
    assert!(
        out.codes().contains(&"LUS3001".to_string()),
        "{:?}",
        out.codes()
    );
}

#[test]
fn an_operator_whose_operation_the_library_lacks_names_it() {
    // The library declares `FixedInteger` and no `fixed_integer_product`.
    let out = as_written(&lus_testkit::program_files!(
        "an_operator_whose_operation_the_library_lacks_names_it"
    ));
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["fixed_integer_product"]);
}
