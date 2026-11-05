//! Operators and string literals (`lang.md` 2.11 and 2.12): where the
//! bindings of an operator go, what they leave in scope, and where an
//! operator has no place to be bound in front of.
//!
//! The library of these tests is the one of `machine_lib`, with what `+`
//! owes weakened (see [`machine`]).

use crate::elab_lib;
use crate::machine_lib;
use elab_lib::{Out, as_written};
use machine_lib::{MACHINE, PRELUDE};

/// The machine module of `machine_lib`, where what a sum of an unsigned type
/// owes is weakened to a bound that holds for every pair of numbers.
///
/// This file is about where the bindings of an operator go, and the programs
/// below are written with no bound on their sums, so the real
/// `a + b < power_of_two(64)` would be a counterexample in every one of them and no
/// core term would come out (`lang.md` 3.1). The obligation is still an
/// argument the operator leaves as a hole, which is what the bindings are
/// read for.
fn machine() -> String {
    let real = "_ { natural_operation(operation, a, b) < pow2(bits(width)) }";
    assert!(
        MACHINE.contains(real),
        "the machine module of `machine_lib` changed"
    );
    MACHINE.replace(real, "_ { a <= natural_operation(operation, a, b) }")
}

/// The module a string literal takes its type from.
const EFFECTS: &str = "public external Text: free Type;\n";

/// The module of the address a string literal is (`lang.md` 2.11).
const MEMORY: &str = "public external Pointer: function (T: Type) -> free Type;\n";

/// One file of the caller's own over that prelude and that machine.
fn run(text: &str) -> Out {
    let machine = machine();
    as_written(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", &machine),
        ("lib/effects.lus", EFFECTS),
        ("lib/memory.lus", MEMORY),
        ("main.lus", text),
    ])
}

/// The same with no `effects` module in the run at all.
fn without_effects(text: &str) -> Out {
    let machine = machine();
    as_written(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", &machine),
        ("main.lus", text),
    ])
}

/// The body of one definition of the dump, as it was written out.
fn body(out: &Out, name: &str) -> String {
    let head = format!("{name} = ");
    out.dump
        .lines()
        .find_map(|line| line.strip_prefix(head.as_str()))
        .unwrap_or_default()
        .to_string()
}

/// Where the first `needle` stands in `text`, for tests about what comes
/// before what.
fn at(text: &str, needle: &str) -> usize {
    text.find(needle)
        .unwrap_or_else(|| panic!("no `{needle}` in {text}"))
}

// ---- the bindings one operator stands for -----------------------------------

/// The core term of `mid = lower + { upper - lower } / 2;`: the three bindings
/// of `lang.md` 2.12, in that order. Each one is a `Let` for the call, whose
/// scrutinee a `match` with one branch takes apart into the value and the
/// equation. The branch carries its hypothesis, that the call is that pair
/// (`lang.md` 2.6). The value of the last one is `mid` itself, as 2.12 writes it, so
/// the statement of the source leaves no binding of its own. The block
/// `{ upper - lower }` has no statement, so its operator is bound in front of
/// the statement it stands in, first of the three.
const MID: &str = "\
    function (lower: u64, upper: u64, ok: NaturalLessOrEqual(natural(Bits64, lower), natural(Bits64, upper))) { \
    { _: (diff: MachineInteger(Unsigned, Bits64), same: Is(Unsigned, Bits64, Sub, diff, upper, lower)) = \
    machine_integer_difference(Unsigned, Bits64, upper, lower, _, Unit); match _ as _'1 return u64 { (diff, same) with \
    (_'1: ghost Equal((diff'1: MachineInteger(Unsigned, Bits64), same'1: Is(Unsigned, Bits64, Sub, diff'1, upper, lower)), \
    _, (diff, same))) => \
    { _'2: (quotient: MachineInteger(Unsigned, Bits64), same'1: Is(Unsigned, Bits64, Div, quotient, diff, 2)) = \
    machine_integer_quotient(Unsigned, Bits64, diff, 2, _, Unit); \
    match _'2 as _'3 return u64 { (quotient, same'1) with \
    (_'3: ghost Equal((quotient'1: MachineInteger(Unsigned, Bits64), same'2: Is(Unsigned, Bits64, Div, quotient'1, diff, 2)), \
    _'2, (quotient, same'1))) => \
    { _'4: (sum: MachineInteger(Unsigned, Bits64), same'2: Is(Unsigned, Bits64, Add, sum, lower, quotient)) = \
    machine_integer_sum(Unsigned, Bits64, lower, quotient, _, Unit); \
    match _'4 as _'5 return u64 { (mid, same'2) with \
    (_'5: ghost Equal((sum: MachineInteger(Unsigned, Bits64), same'3: Is(Unsigned, Bits64, Add, sum, lower, quotient)), \
    _'4, (mid, same'2))) => \
    mid, }; }, }; }, }; }; }";

#[test]
fn the_mid_point_of_a_range_is_the_three_bindings_of_the_reference() {
    let out = run("\
public mid = function (lower: u64, upper: u64, ok: natural(lower) <= natural(upper)) -> u64 {
    mid = lower + { upper - lower } / 2;
    mid
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(body(&out, "mid"), MID);
    // Each `+` and each `-` owes its obligation, and `/` that its divisor
    // is not zero.
    assert_eq!(
        out.goals(),
        vec![
            "Fits(Sub, upper, lower)".to_string(),
            "NotZero(2)".to_string(),
            "Fits(Add, lower, quotient)".to_string(),
        ]
    );
}

#[test]
fn an_operator_of_one_value_is_a_binding_and_one_of_a_tuple_is_a_match() {
    let out = run("\
public compare = function (a: u64, b: u64) -> Decision(natural(a) < natural(b)) {
    answer = a < b;
    answer
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "compare");
    // `<` gives one value, so nothing takes it apart.
    assert!(body.contains("less(Unsigned, Bits64, a, b)"), "{body}");
    assert!(!body.contains("match"), "{body}");
}

#[test]
fn the_value_and_the_equation_of_a_sum_are_both_bound() {
    let out = run("\
public grow = function (a: u64, b: u64) -> u64 {
    sum = a + b;
    sum
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "grow");
    // The tuple is taken apart by a `match` with one branch, so the value and
    // the equation are both binders of the term (`lang.md` 2.12).
    assert!(
        body.contains("machine_integer_sum(Unsigned, Bits64, a, b, _, Unit)"),
        "{body}"
    );
    assert!(
        body.contains(concat!(
            "(sum, same) with (_'1: ghost Equal((sum'1: MachineInteger(Unsigned, Bits64), ",
            "same'1: Is(Unsigned, Bits64, Add, sum'1, a, b)), _, (sum, same))) =>"
        )),
        "{body}"
    );
}

#[test]
fn an_operator_gives_its_keys_as_the_value_forms_its_operand_type_computes_to() {
    // A width written as a call is a key of the type all the same, and a key
    // that runs is a value form (`lang.md` 2.15): `equal` is given `Bits64`, and
    // not the call.
    let out = run("\
public wide = function () -> Width { .Bits64 };
public same = function (a: MachineInteger(.Unsigned, wide()), b: MachineInteger(.Unsigned, wide())) -> Decision(a == b) {
    a == b
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "same");
    assert!(body.contains("equal(Unsigned, Bits64, a, b)"), "{body}");
}

// ---- the name of the value --------------------------------------------------

#[test]
fn an_operator_that_is_the_whole_value_of_a_binding_takes_its_name() {
    // `lang.md` 2.12 writes `mid = lower + ...;` as bindings whose last one
    // is `(sum = mid, same = e3) = machine_integer_sum(...);`, so the binding of the source
    // is the binding of the operator and the statement leaves none of its
    // own.
    let out = run("\
public grow = function (a: u64, b: u64) -> u64 {
    total = a + b;
    total
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "grow");
    assert!(
        body.contains(concat!(
            "(total, same) with (_'1: ghost Equal((sum: MachineInteger(Unsigned, Bits64), ",
            "same'1: Is(Unsigned, Bits64, Add, sum, a, b)), _, (total, same))) => total"
        )),
        "{body}"
    );
    assert!(!body.contains("total: u64 ="), "{body}");
}

#[test]
fn every_operator_that_is_the_whole_value_of_a_binding_takes_its_name() {
    let out = run("\
public scale = function (a: u64) -> u64 {
    bigger = a * 2;
    bigger
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "scale");
    assert!(body.contains("(bigger, same) with"), "{body}");
    assert!(!body.contains("bigger: u64 ="), "{body}");
}

#[test]
fn an_operator_inside_a_larger_value_keeps_the_name_of_its_extern() {
    let out = run("\
public twice = function (a: u64) -> u64 { a };
public use_it = function (a: u64, b: u64) -> u64 {
    total = twice(a = a + b);
    total
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "use_it");
    assert!(
        body.contains(concat!(
            "(sum, same) with (_'1: ghost Equal((sum'1: MachineInteger(Unsigned, Bits64), ",
            "same'1: Is(Unsigned, Bits64, Add, sum'1, a, b)), _, (sum, same))) =>"
        )),
        "{body}"
    );
    assert!(body.contains("total: u64 = twice(sum)"), "{body}");
}

#[test]
fn a_comparison_keeps_the_binding_the_source_wrote() {
    // `<` gives a `Decision`, which a binding may take apart, so its value is the
    // nameless local and the statement of the source stands.
    let out = run("\
public compare = function (a: u64, b: u64) -> Decision(natural(a) < natural(b)) {
    answer = a < b;
    answer
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "compare");
    assert!(
        body.contains("answer: Decision(MachineIntegerLess(Unsigned, Bits64, a, b)) ="),
        "{body}"
    );
}

// ---- where a hoist point is -------------------------------------------------

#[test]
fn an_operator_in_a_match_scrutinee_is_bound_in_front_of_the_statement() {
    let out = run("\
public pick = function (a: u64, b: u64) -> u64 {
    match a < b {
        .Yes { a }
        .No { b }
    }
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "pick");
    assert!(
        at(&body, "less(Unsigned, Bits64, a, b)") < at(&body, "match"),
        "{body}"
    );
}

#[test]
fn an_operator_in_a_call_argument_is_bound_in_front_of_the_statement() {
    let out = run("\
public twice = function (a: u64) -> u64 { a };
public use_it = function (a: u64, b: u64) -> u64 {
    twice(a = a + b)
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "use_it");
    assert!(
        body.contains("machine_integer_sum(Unsigned, Bits64, a, b, _, Unit)"),
        "{body}"
    );
    assert!(body.contains("twice(sum)"), "{body}");
}

#[test]
fn an_operator_in_the_value_of_a_definition_is_a_closed_computation() {
    // No variable of the program is in scope at the top level, so an
    // operator there depends on nothing (`lang.md` 2.2 and 2.15).
    let out = run("\
public one: u64 = 1;
public two: u64 = one + one;
");
    assert_eq!(out.codes(), vec!["LUS2028"]);
}

/// A closed block written as an expression is the largest closed term, and
/// the error points at it whole, not at its last expression (`lang.md`
/// 2.15). The statements of a body are no expression: there the error
/// points at the value of the binding.
#[test]
fn a_closed_block_written_as_an_expression_is_named_whole() {
    let out = run("\
public f = function (a: u64) -> u64 {
    b: u64 = { x: u64 = 3; x + 1 };
    xor(a, b).result
};
");
    assert_eq!(out.codes(), vec!["LUS2028"]);
    let message = &out.diagnostics[0].message;
    assert!(
        message.contains("write `constant { x: u64 = 3; x + 1 }`"),
        "{message}"
    );
    let out = run("\
public g = function (a: u64) -> u64 {
    x: u64 = 3;
    y = x + 1;
    xor(a, b = y).result
};
");
    assert_eq!(out.codes(), vec!["LUS2028"]);
    let message = &out.diagnostics[0].message;
    assert!(message.contains("write `constant { x + 1 }`"), "{message}");
}

/// A grouped operand keeps its braces: the closed sum is named from the
/// first brace to the last, and `constant` takes it in braces of its own.
#[test]
fn a_closed_sum_of_grouped_operands_is_named_with_its_braces() {
    let out = run("\
public f = function (a: u64) -> u64 {
    y: u64 = { 0 } + { 3 };
    a + y
};
");
    assert_eq!(out.codes(), vec!["LUS2028"]);
    let message = &out.diagnostics[0].message;
    assert!(
        message.contains("write `constant { { 0 } + { 3 } }`"),
        "{message}"
    );
}

/// A literal in the first branch of a `match` with no type to go by waits
/// for the type a later branch gives (`lang.md` 2.3 and 2.6).
#[test]
fn a_literal_in_a_first_branch_takes_the_type_a_later_branch_gives() {
    let out = run("\
public f = function (a: u64, x: u64) -> u64 {
    y = match a < x { .Yes { 0 } .No { x } };
    y
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_definition_with_no_declared_type_takes_the_type_of_its_value() {
    // The checker computes the sum, and the value settles the type.
    let out = run("\
public one: u64 = 1;
public two = constant { one + one };
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.contains("two : MachineInteger(Unsigned, Bits64)"),
        "{}",
        out.dump
    );
}

#[test]
fn an_operator_in_a_branch_body_is_bound_in_front_of_that_body() {
    let out = run("\
public pick = function (a: u64, b: u64, c: u64) -> u64 {
    match a < b {
        .Yes { a + c }
        .No { b }
    }
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "pick");
    // The binding stands inside the branch and not in front of the `match`.
    assert!(
        at(&body, "Yes(") < at(&body, "machine_integer_sum"),
        "{body}"
    );
}

#[test]
fn an_operator_in_an_else_body_is_bound_in_front_of_that_body() {
    let out = run("\
public pick = function (a: u64, b: u64, c: u64) -> u64 {
    .Yes = a < b else {
        .No { b + c }
    };
    a
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "pick");
    assert!(
        body.contains("machine_integer_sum(Unsigned, Bits64, b, c, _, Unit)"),
        "{body}"
    );
}

#[test]
fn an_operator_in_the_first_value_of_a_loop_state_belongs_to_the_statement() {
    // The first value stands outside the loop, so its operator is bound in
    // front of the statement the loop is, and the loop starts at the
    // variable that value makes (`lang.md` 2.14).
    let out = run("\
public walk = function (a: u64, b: u64) -> u64 {
    loop (upper: u64 = a + b) unbounded {
        upper
    }
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let made = body(&out, "walk");
    assert!(
        made.contains("machine_integer_sum(Unsigned, Bits64, a, b, _, Unit)"),
        "{made}"
    );
    assert!(
        at(&made, "machine_integer_sum") < at(&made, "loop _"),
        "{made}"
    );
    assert!(made.contains("upper: u64 = sum;"), "{made}");
    assert!(made.contains(")(upper)"), "{made}");
}

// ---- the last expression of a block -----------------------------------------

#[test]
fn an_operator_in_the_last_expression_is_bound_after_the_statements() {
    // `lang.md` 2.12: the operators of the last expression are bound in
    // front of it, after the block's own statements, so the sum sees `c`.
    let out = run("\
public grow = function (a: u64, b: u64) -> u64 {
    c = b;
    a + c
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "grow");
    assert!(
        at(&body, "c: u64 = b")
            < at(
                &body,
                "machine_integer_sum(Unsigned, Bits64, a, c, _, Unit)"
            ),
        "{body}"
    );
}

#[test]
fn a_block_with_no_statement_is_bound_in_front_of_the_statement_it_stands_in() {
    // `{ a + b }` groups: it has no statement, so it is no hoist point of its
    // own, and the sum is bound in front of the call it is an argument of
    // (`lang.md` 2.12).
    let out = run("\
public twice = function (a: u64) -> u64 { a };
public use_it = function (a: u64, b: u64) -> u64 {
    total = twice(a = { a + b });
    total
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "use_it");
    assert!(
        at(
            &body,
            "machine_integer_sum(Unsigned, Bits64, a, b, _, Unit)"
        ) < at(&body, "total: u64 ="),
        "{body}"
    );
    assert!(body.contains("twice(sum)"), "{body}");
    // The sum is bound once.
    assert_eq!(body.matches("machine_integer_sum").count(), 1, "{body}");
}

#[test]
fn a_block_with_a_statement_is_a_hoist_point_of_its_own() {
    // A block with a statement inside an argument binds its own operators,
    // after that statement, and nothing of it goes in front of the call.
    let out = run("\
public twice = function (a: u64) -> u64 { a };
public use_it = function (a: u64, b: u64) -> u64 {
    total = twice(a = { c = b; a + c });
    total
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "use_it");
    assert!(
        at(&body, "c: u64 = b")
            < at(
                &body,
                "machine_integer_sum(Unsigned, Bits64, a, c, _, Unit)"
            ),
        "{body}"
    );
}

// ---- where no statement stands to bind an operator --------------------------

#[test]
fn a_comparison_in_a_type_is_its_claim() {
    // `a + a` in a claim is the sum of the numbers, and `<=` there is `NaturalLessOrEqual`
    // of them (`lang.md` 2.12).
    let out = run("\
public good = function (a: u64, ok: a + a <= a) -> u64 {
    a
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_operator_in_an_erased_argument_is_its_call_where_it_stands() {
    // `x` is written `ghost`, so its argument stands in an erased position
    // (`lang.md` 1.2), where the sum is its extern's call, erased with it.
    let out = run("\
public lemma = function (x: ghost u64, y: u64) -> u64 { y };
public good = function (a: u64) -> u64 {
    lemma(y = a, x = a + a)
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_operator_in_the_declared_type_of_a_binding_is_a_claim_over_numbers() {
    let out = run("\
public good = function (a: u64, ok: a <= a) -> u64 {
    same: a <= a = ok;
    a
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_operator_as_the_erased_value_of_a_binding_is_not_bound_in_front() {
    // The binding is a statement that runs: a sum bound in front of it would
    // run for a value nothing uses, so it stands where it is written
    // (`lang.md` 2.12).
    let out = run("\
public good = function (a: u64) -> u64 {
    p: ghost u64 = a + a;
    a
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_operator_in_a_block_of_an_erased_position_is_bound_in_front_of_its_statement() {
    // The block has statements of its own, erased with it, so each sum is
    // bound in front of one of them and nothing runs (`lang.md` 2.12): in
    // the erased value of a binding, and in a type.
    let out = run("\
public good = function (a: u64) -> u64 {
    p: ghost u64 = { z: u64 = a + a; z + a };
    a
};
public typed = function (a: u64, ok: natural({ z: u64 = a + a; z }) <= natural(a)) -> u64 {
    a
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_operand_that_is_not_a_machine_integer_is_a_type_mismatch() {
    let out = run("\
public bad = function (a: u64, n: Natural) -> u64 {
    sum = a + n;
    sum
};
");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn a_comparison_where_a_machine_integer_is_expected_is_a_type_mismatch() {
    let out = run("\
public bad = function (a: u64, b: u64) -> u64 {
    answer = a < b;
    answer
};
");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    let found = out.field("found");
    assert!(
        found
            .first()
            .is_some_and(|text| text.starts_with("Decision(")),
        "{found:?}"
    );
}

// ---- what a later hole sees -------------------------------------------------

#[test]
fn the_equation_of_a_sum_is_a_hypothesis_of_every_later_hole() {
    let out = run("\
public lemma = function (x: u64, y: u64, proof: natural(y) <= natural(x)) -> u64 { x };
public use_it = function (a: u64, b: u64) -> u64 {
    sum = a + b;
    lemma(x = sum, y = a)
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    // The obligation of `+` itself, and then the hole of the call.
    assert_eq!(
        out.goals(),
        vec![
            "Fits(Add, a, b)".to_string(),
            "natural(a) <= natural(sum)".to_string(),
        ]
    );
    let later = out.open_holes.last().map(|hole| hole.hypotheses.clone());
    assert_eq!(
        later,
        Some(vec![
            "the `same` of `a + b` at line 3: Is(Add, sum, a, b)".to_string()
        ])
    );
}

// ---- string literals --------------------------------------------------------

#[test]
fn a_string_literal_is_the_address_of_a_str_of_the_module_effects() {
    let out = run("\
Text = std.effects.Text;
Pointer = std.memory.Pointer;

public greeting: Pointer(Text) = \"hello\";
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(body(&out, "greeting"), "\"hello\"");
}

#[test]
fn the_escapes_of_a_string_literal_are_resolved() {
    let out = run("\
Text = std.effects.Text;
Pointer = std.memory.Pointer;

public lines: Pointer(Text) = \"a\\nb\\t\\\\\\\"\\x41\\0\";
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(body(&out, "lines"), "\"a\\nb\\t\\\\\\\"A\\0\"");
}

#[test]
fn a_string_literal_where_a_machine_integer_is_expected_is_a_type_mismatch() {
    let out = run("\
Text = std.effects.Text;
Pointer = std.memory.Pointer;

public bad: u64 = \"hello\";
");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn a_string_literal_with_no_effects_module_in_the_run_has_no_type() {
    let out = without_effects("public bad: Natural = \"hello\";\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["Text".to_string()]);
    assert_eq!(out.field("where"), vec!["effects".to_string()]);
}
