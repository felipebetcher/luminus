//! Operators and string literals (`lang.md` 2.11 and 2.12): where the
//! bindings of an operator go, what they leave in scope, and where an
//! operator has no place to be bound in front of.
//!
//! The prelude of these tests writes the goal forms the way `prelude.lus`
//! does, because the obligation of `+` and of `-` is a hole the checker
//! leaves open (`lang.md` 3.1), and the machine module writes the five
//! externs of `lang.md` 2.12 with the types `machine.lus` gives them.

mod elab_lib;

use elab_lib::{Out, files};

/// The names of the prelude an operator needs: the goal forms of `lang.md`
/// section 3 and the three `Nat` functions the equations speak of.
const PRELUDE: &str = "\
pub axiom Nat: Type;
pub axiom Unit: Type;
pub Empty = type { };
pub Not = function (P: Type) -> Type {
    function (proof: P) -> Empty;
};
pub Eq = type Eq(T: Type, left: T, right: T) {
    pub refl: Eq(T, left, left);
};
pub Le = type Le(m: Nat, n: Nat) {
    pub le_refl: Le(m, m);
};
pub Lt = function (m: Nat, n: Nat) -> Type {
    Le(m, n);
};
pub Dec = type (P: Type) {
    pub yes(proof: P);
    pub no(refutation: Not(P));
};
pub axiom add: function (* a: Nat, * b: Nat) -> Nat;
pub axiom sub: function (* a: Nat, * b: Nat) -> Nat;
pub axiom half: function (* n: Nat) -> Nat;
";

/// The five externs of `lang.md` 2.12, with the shapes `machine.lus` gives
/// them.
///
/// What `add_u64` owes is weakened to a bound that holds for every pair of
/// numbers. This file is about where the bindings of an operator go, and the
/// programs below are written with no bound on their sums, so the real
/// `Lt(add(nat(a), nat(b)), pow2_64)` would be a counterexample in every one
/// of them and no core term would come out (`lang.md` 3.1). The obligation is
/// still an argument the operator leaves as a hole, which is what the
/// bindings are read for.
const MACHINE: &str = "\
pub extern u64: Type;
pub axiom nat: function (x: u64) -> Nat;
pub axiom pow2_64: Nat;
pub extern lt_u64: function (* a: u64, * b: u64) -> Dec(Lt(nat(a), nat(b)));
pub extern eq_u64: function (* a: u64, * b: u64) -> Dec(Eq(u64, a, b));
pub extern add_u64: function (* a: u64, * b: u64, no_overflow: Le(nat(a), add(nat(a), nat(b))))
    -> tuple out (* sum: u64, eq: Eq(Nat, nat(out.sum), add(nat(a), nat(b))));
pub extern sub_u64: function (* a: u64, * b: u64, no_underflow: Le(nat(b), nat(a)))
    -> tuple out (* diff: u64, eq: Eq(Nat, nat(out.diff), sub(nat(a), nat(b))));
pub extern half_u64: function (* x: u64)
    -> tuple out (* h: u64, eq: Eq(Nat, nat(out.h), half(nat(x))));
";

/// The module a string literal takes its type from.
const EFFECTS: &str = "pub extern Str: Type;\n";

/// One file of the caller's own over that prelude and that machine.
fn run(text: &str) -> Out {
    files(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/effects.lus", EFFECTS),
        ("main.lus", text),
    ])
}

/// The same with no `effects` module in the run at all.
fn without_effects(text: &str) -> Out {
    files(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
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

// ---- the bindings one operator stands for -----------------------------------

/// The core term of `mid = lower + (upper - lower) / 2;`: the three bindings
/// of `lang.md` 2.12, in that order. Each one is a `Let` for the call, whose
/// scrutinee a `match` with one branch takes apart into the value and the
/// equation. The value of the last one is `mid` itself, as 2.12 writes it, so
/// the statement of the source leaves no binding of its own.
const MID: &str = "\
    function (* lower: u64, * upper: u64, ok: Le(nat(lower), nat(upper))) { \
    { _: tuple self (* diff: u64, eq: Eq(Nat, nat(self.diff), sub(nat(upper), \
    nat(lower)))) = sub_u64(upper, lower, _); match _ as _'1 return u64 { \
    (diff, eq) => { _'1: tuple self (* h: u64, eq: Eq(Nat, nat(self.h), \
    half(nat(diff)))) = half_u64(diff); match _'1 as _'2 return u64 { (h, \
    eq'1) => { _'2: tuple self (* sum: u64, eq: Eq(Nat, nat(self.sum), \
    add(nat(lower), nat(h)))) = add_u64(lower, h, _); match _'2 as _'3 \
    return u64 { (mid, eq'2) => mid, }; }, }; }, }; }; \
    }";

#[test]
#[ignore = "LATER: E1b"]
fn the_mid_point_of_a_range_is_the_three_bindings_of_the_reference() {
    let out = run("\
pub mid = function (* lower: u64, * upper: u64, ok: Le(nat(lower), nat(upper))) -> u64 {
    mid = lower + (upper - lower) / 2;
    mid;
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(body(&out, "mid"), MID);
    // Each `+` and each `-` owes its obligation, and `/` owes none.
    assert_eq!(
        out.goals(),
        vec![
            "Le(nat(lower), nat(upper))".to_string(),
            "Le(nat(lower), add(nat(lower), nat(h)))".to_string(),
        ]
    );
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_of_one_value_is_a_binding_and_one_of_a_tuple_is_a_match() {
    let out = run("\
pub compare = function (* a: u64, * b: u64) -> Dec(Lt(nat(a), nat(b))) {
    answer = a < b;
    answer;
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "compare");
    // `<` gives one value, so nothing takes it apart.
    assert!(body.contains("lt_u64(a, b)"), "{body}");
    assert!(!body.contains("match"), "{body}");
}

#[test]
#[ignore = "LATER: E1b"]
fn the_value_and_the_equation_of_a_sum_are_both_bound() {
    let out = run("\
pub grow = function (* a: u64, * b: u64) -> u64 {
    sum = a + b;
    sum;
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "grow");
    // The tuple is taken apart by a `match` with one branch, so the value and
    // the equation are both binders of the term (`lang.md` 2.12).
    assert!(body.contains("add_u64(a, b, _)"), "{body}");
    assert!(body.contains("(sum, eq) =>"), "{body}");
}

// ---- the name of the value --------------------------------------------------

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_that_is_the_whole_value_of_a_binding_takes_its_name() {
    // `lang.md` 2.12 writes `mid = lower + ...;` as bindings whose last one
    // is `(mid, e3) = add_u64(...);`, so the binding of the source is the
    // binding of the operator and the statement leaves none of its own.
    let out = run("\
pub grow = function (* a: u64, * b: u64) -> u64 {
    total = a + b;
    total;
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "grow");
    assert!(body.contains("(total, eq) => total"), "{body}");
    assert!(!body.contains("total: u64 ="), "{body}");
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_inside_a_larger_value_keeps_the_name_of_its_extern() {
    let out = run("\
pub twice = function (* a: u64) -> u64 { a; };
pub use_it = function (* a: u64, * b: u64) -> u64 {
    total = twice(a + b);
    total;
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "use_it");
    assert!(body.contains("(sum, eq) =>"), "{body}");
    assert!(body.contains("total: u64 = twice(sum)"), "{body}");
}

#[test]
#[ignore = "LATER: E1b"]
fn a_comparison_keeps_the_binding_the_source_wrote() {
    // `<` gives a `Dec`, which a binding may take apart, so its value is the
    // nameless local and the statement of the source stands.
    let out = run("\
pub compare = function (* a: u64, * b: u64) -> Dec(Lt(nat(a), nat(b))) {
    answer = a < b;
    answer;
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "compare");
    assert!(body.contains("answer: Dec(Lt(nat(a), nat(b))) ="), "{body}");
}

// ---- where a hoist point is -------------------------------------------------

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_a_match_scrutinee_is_bound_in_front_of_the_statement() {
    let out = run("\
pub pick = function (* a: u64, * b: u64) -> u64 {
    match a < b {
        yes(_) => a,
        no(_) => b,
    };
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "pick");
    assert!(body.contains("lt_u64(a, b)"), "{body}");
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_a_call_argument_is_bound_in_front_of_the_statement() {
    let out = run("\
pub twice = function (* a: u64) -> u64 { a; };
pub use_it = function (* a: u64, * b: u64) -> u64 {
    twice(a + b);
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "use_it");
    assert!(body.contains("add_u64(a, b, _)"), "{body}");
    assert!(body.contains("twice(sum)"), "{body}");
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_the_value_of_a_definition_is_bound_in_front_of_it() {
    let out = run("\
pub one: u64 = 1;
pub two: u64 = one + one;
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "two");
    assert!(body.contains("add_u64(one, one, _)"), "{body}");
    assert!(body.contains("(sum, eq) =>"), "{body}");
}

#[test]
#[ignore = "LATER: E1b"]
fn a_definition_with_no_declared_type_takes_the_type_of_its_value() {
    // The bindings in front of the value are written out with the type of
    // what follows them, which the value itself settles here.
    let out = run("\
pub one: u64 = 1;
pub two = one + one;
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.dump.contains("two : u64"), "{}", out.dump);
    assert!(body(&out, "two").contains("(sum, eq) =>"), "{}", out.dump);
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_a_branch_body_is_bound_in_front_of_that_body() {
    let out = run("\
pub pick = function (* a: u64, * b: u64, * c: u64) -> u64 {
    match a < b {
        yes(_) => a + c,
        no(_) => b,
    };
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "pick");
    // The binding stands inside the branch and not in front of the `match`.
    let branch = body.find("yes(").unwrap_or_default();
    let call = body.find("add_u64").unwrap_or_default();
    assert!(call > branch, "{body}");
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_an_else_body_is_bound_in_front_of_that_body() {
    let out = run("\
pub pick = function (* a: u64, * b: u64, * c: u64) -> u64 {
    yes(smaller) = a < b else {
        no(_) => b + c,
    };
    a;
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = body(&out, "pick");
    assert!(body.contains("add_u64(b, c, _)"), "{body}");
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_the_first_value_of_a_loop_state_belongs_to_the_statement() {
    // The first value stands outside the loop, so its operator is bound in
    // front of the statement the loop is, and the loop starts at that value.
    let out = run("\
pub walk = function (* a: u64, * b: u64) -> u64 {
    loop go(upper = a + b) unbounded {
        upper;
    };
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    let made = body(&out, "walk");
    assert!(made.contains("add_u64(a, b, _)"), "{made}");
    assert!(made.contains("(loop go(upper: u64) -> u64"), "{made}");
    assert!(made.contains(")(sum)"), "{made}");
}

// ---- where an operator cannot be used ---------------------------------------

/// The reason LUS2016 carries when there is no statement to hoist in front of.
const NO_STATEMENT: &str =
    "in a type or an erased argument, where there is no statement to put it in front of";

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_a_type_cannot_be_used() {
    let out = run("\
pub bad = function (* a: u64, ok: Le(nat(a + a), nat(a))) -> u64 {
    a;
};
");
    assert_eq!(out.codes(), vec!["LUS2016"]);
    assert_eq!(out.field("reason"), vec![NO_STATEMENT.to_string()]);
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_an_erased_argument_cannot_be_used() {
    // Neither binder is named by the type of a later one, so both stay
    // explicit; with no mark both are erased (`lang.md` 1.2).
    let out = run("\
pub lemma = function (x: u64, y: u64) -> Nat { nat(x); };
pub bad = function (* a: u64) -> Nat {
    lemma(a + a, a);
};
");
    assert_eq!(out.codes(), vec!["LUS2016"]);
    assert_eq!(out.field("reason"), vec![NO_STATEMENT.to_string()]);
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_in_the_declared_type_of_a_binding_cannot_be_used() {
    let out = run("\
pub bad = function (* a: u64, ok: Le(nat(a), nat(a))) -> u64 {
    same: Le(nat(a + a), nat(a)) = ok;
    a;
};
");
    assert_eq!(out.codes(), vec!["LUS2016"]);
    assert_eq!(out.field("reason"), vec![NO_STATEMENT.to_string()]);
}

#[test]
#[ignore = "LATER: E1b"]
fn a_half_of_anything_but_the_literal_two_cannot_be_used() {
    for right in ["3", "b"] {
        let out = run(&format!(
            "\
pub bad = function (* a: u64, * b: u64) -> u64 {{
    half = a / {right};
    half;
}};
"
        ));
        assert_eq!(out.codes(), vec!["LUS2016"], "with `/ {right}`");
        assert_eq!(
            out.field("reason"),
            vec!["`/` takes only the literal `2`".to_string()],
            "with `/ {right}`"
        );
    }
}

#[test]
#[ignore = "LATER: E1b"]
fn an_operator_with_no_extern_of_that_name_in_the_run_has_no_name() {
    // The `machine` of this run declares `u64` and nothing else, so `+` has
    // nothing to be sugar for (`lang.md` 2.12).
    let out = files(&[(
        "main.lus",
        "pub bad = function (* a: u64, * b: u64) -> u64 {\n\
        \x20   sum = a + b;\n\
        \x20   sum;\n\
         };\n",
    )]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["add_u64".to_string()]);
    assert_eq!(out.field("where"), vec!["machine".to_string()]);
}

// ---- the types of the operands and of the value -----------------------------

#[test]
#[ignore = "LATER: E1b"]
fn an_operand_that_is_not_a_machine_integer_is_a_type_mismatch() {
    let out = run("\
pub bad = function (* a: u64, * n: Nat) -> u64 {
    sum = a + n;
    sum;
};
");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E1b"]
fn a_comparison_where_a_machine_integer_is_expected_is_a_type_mismatch() {
    let out = run("\
pub bad = function (* a: u64, * b: u64) -> u64 {
    answer = a < b;
    answer;
};
");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    let found = out.field("found");
    assert!(
        found.first().is_some_and(|text| text.starts_with("Dec(")),
        "{found:?}"
    );
}

// ---- what a later hole sees -------------------------------------------------

#[test]
#[ignore = "LATER: E1b"]
fn the_equation_of_a_sum_is_a_hypothesis_of_every_later_hole() {
    let out = run("\
pub lemma = function (* x: u64, proof: Lt(nat(x), nat(x))) -> u64 { x; };
pub use_it = function (* a: u64, * b: u64) -> u64 {
    sum = a + b;
    lemma(sum, _);
};
");
    assert_eq!(out.codes(), Vec::<String>::new());
    // The obligation of `+` itself, and then the hole of the call.
    assert_eq!(
        out.goals(),
        vec![
            "Le(nat(a), add(nat(a), nat(b)))".to_string(),
            "Lt(nat(sum), nat(sum))".to_string(),
        ]
    );
    let later = out.open_holes.last().map(|hole| hole.hypotheses.clone());
    assert_eq!(
        later,
        Some(vec![
            "eq: Eq(Nat, nat(sum), add(nat(a), nat(b)))".to_string()
        ])
    );
}

// ---- string literals --------------------------------------------------------

#[test]
#[ignore = "LATER: M1"]
fn a_string_literal_has_the_type_str_of_the_module_effects() {
    let out = run("\
import effects (Str);

pub greeting: Str = \"hello\";
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(body(&out, "greeting"), "\"hello\"");
}

#[test]
#[ignore = "LATER: M1"]
fn the_escapes_of_a_string_literal_are_resolved() {
    let out = run("\
import effects (Str);

pub lines: Str = \"a\\nb\\t\\\\\\\"\\x41\\0\";
");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(body(&out, "lines"), "\"a\\nb\\t\\\\\\\"A\\0\"");
}

#[test]
#[ignore = "LATER: M1"]
fn a_string_literal_where_a_machine_integer_is_expected_is_a_type_mismatch() {
    let out = run("\
import effects (Str);

pub bad: u64 = \"hello\";
");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E1b"]
fn a_string_literal_with_no_effects_module_in_the_run_has_no_type() {
    let out = without_effects("pub bad: Nat = \"hello\";\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["Str".to_string()]);
    assert_eq!(out.field("where"), vec!["effects".to_string()]);
}
