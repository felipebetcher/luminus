//! `match`, index unification in the elaborator, and pattern binding
//! (`lang.md` 2.6 and 2.7).
//!
//! Every test reads a prelude written as the source writes it, the one of
//! `compiler/tests/lus_elab/elab_match/lib/`, so the types a test matches on
//! are the `type` definitions a program would declare.
//!
//! A test that has to know what a term MEANS and not only what it prints
//! evaluates it with [`evaluating`], which calls a definition on numbers and
//! writes the normal form out.

use crate::elab_lib;
use lus_core::eval::eval;
use lus_core::nat::BigUint;
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::Env;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::top::Elaboration;
use lus_elab::{dump, top};
use lus_term::ids::{Lvl, Origin};
use lus_term::term::Term;

/// What one run left.
struct Out {
    diagnostics: Vec<Diagnostic>,
    dump: String,
    /// What the probe of [`evaluating`] computed, when a test asked for one.
    value: Option<String>,
}

impl Out {
    /// The code of each error, in order.
    fn codes(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    }

    /// The only error of the run.
    fn only(&self) -> &Diagnostic {
        assert_eq!(
            self.diagnostics.len(),
            1,
            "expected one error, found {:?}",
            self.diagnostics
                .iter()
                .map(|diag| (diag.code.to_string(), diag.message.clone()))
                .collect::<Vec<_>>()
        );
        &self.diagnostics[0]
    }

    /// One data field of the only error, as text.
    fn field(&self, key: &str) -> Vec<String> {
        let Some((_, value)) = self.only().data.iter().find(|(name, _)| *name == key) else {
            return Vec::new();
        };
        match value {
            Data::Str(text) => vec![text.clone()],
            Data::List(items) => items
                .iter()
                .map(|item| match item {
                    Data::Str(text) => text.clone(),
                    other => format!("{other:?}"),
                })
                .collect(),
            Data::Map(entries) => entries.iter().map(|(name, _)| name.clone()).collect(),
        }
    }

    /// The 1-based line the only error points at.
    fn line(&self, source: &str) -> usize {
        let offset = self.only().loc.span.start as usize;
        source
            .get(..offset.min(source.len()))
            .unwrap_or("")
            .lines()
            .count()
            .max(1)
    }

    /// The body of one definition of the dump, as it was written out.
    fn body(&self, name: &str) -> String {
        let head = format!("{name} = ");
        self.dump
            .lines()
            .find_map(|line| line.strip_prefix(head.as_str()))
            .unwrap_or_default()
            .to_string()
    }
}

/// One file `main.lus` over the prelude of this file's programs.
fn main(text: &str) -> Out {
    run_probing(text, None)
}

/// The same, and then `name(arguments)` evaluated to its normal form, so that a
/// test can say what a term means and not only what it prints.
fn evaluating(text: &str, name: &str, args: &[u64]) -> Out {
    run_probing(text, Some((name, args)))
}

fn run_probing(text: &str, probe: Option<(&str, &[u64])>) -> Out {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), text));
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| format!("{}: {}", diag.code, diag.message))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut elaboration = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut elaboration, module),
        None => String::new(),
    };
    let value = probe.and_then(|(name, args)| evaluated(&mut elaboration, name, args));
    Out {
        diagnostics: elaboration.diagnostics().to_vec(),
        dump,
        value,
    }
}

/// `name(arguments)` in what the run built, evaluated whole and written out. It is
/// how a test tells a term that means the right thing from one that only
/// prints the right way.
fn evaluated(run: &mut Elaboration, name: &str, args: &[u64]) -> Option<String> {
    let global = run
        .definitions()
        .iter()
        .find(|defined| run.ctx().text_of(defined.name) == name)?
        .global;
    let ctx = run.ctx_mut();
    let head = ctx.add(Term::own_global(global), Origin::CHECKER);
    let mut written = Vec::with_capacity(args.len());
    for number in args {
        let id = ctx.cx_mut().store_mut().add_nat(BigUint::from(*number));
        written.push(ctx.add(Term::Nat(id), Origin::CHECKER));
    }
    let range = ctx.cx_mut().store_mut().add_terms(&written);
    let call = ctx.add(Term::App(head, range), Origin::CHECKER);
    let value = eval(ctx.cx(), &Env::empty(), call).ok()?;
    let term = quote(ctx.cx_mut(), Lvl(0), &value, QuoteMode::Unfolded).ok()?;
    Some(ctx.print(term, &[]))
}

// ---- a match on a type with no indices --------------------------------------

#[test]
fn a_match_on_nat_takes_both_branches() {
    let out = main(&lus_testkit::program!("a_match_on_nat_takes_both_branches"));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (n: Natural) { match n as _ return Natural { Zero with (_: ghost Equal(Natural, n, Zero)) => n, Successor(p) with (_: ghost Equal(Natural, n, Successor(p))) => p, }; }"
    );
}

#[test]
fn the_branches_of_the_term_are_in_declaration_order() {
    // The source writes `.Successor` first; the core term has `.Zero` first,
    // because that is the order the type declares them in (lang.md 2.4).
    let out = main(&lus_testkit::program!(
        "the_branches_of_the_term_are_in_declaration_order"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (n: Natural) { match n as _ return Natural { Zero with (_: ghost Equal(Natural, n, Zero)) => n, Successor(p) with (_: ghost Equal(Natural, n, Successor(p))) => p, }; }"
    );
}

#[test]
fn a_catch_all_by_name_takes_the_constructors_that_are_left() {
    let out = main(&lus_testkit::program!(
        "a_catch_all_by_name_takes_the_constructors_that_are_left"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    // The catch-all names the scrutinee, so its body reads it through a
    // transparent binding and computes nothing a second time.
    assert_eq!(
        out.body("f"),
        "function (c: Color) { match c as _ return Color { Red with (_: ghost Equal(Color, c, Red)) => c, _ => { rest: Color = c; rest; }, }; }"
    );
}

#[test]
fn a_catch_all_by_underscore_binds_nothing() {
    let out = main(&lus_testkit::program!(
        "a_catch_all_by_underscore_binds_nothing"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (c: Color) { match c as _ return Color { Red with (_: ghost Equal(Color, c, Red)) => Green, _ => c, }; }"
    );
}

#[test]
fn a_catch_all_alone_covers_every_constructor() {
    let out = main(&lus_testkit::program!(
        "a_catch_all_alone_covers_every_constructor"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("_ => { rest: Natural = n; rest; }"), "{body}");
}

#[test]
fn a_scrutinee_that_is_a_call_is_bound_by_a_binding_first() {
    // The `Match` of the core is always on a path (lang.md 2.6).
    let out = main(&lus_testkit::program!(
        "a_scrutinee_that_is_a_call_is_bound_by_a_binding_first"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("{ natural_sum(a, b): Natural = natural_sum(a, b); match natural_sum(a, b) as _ return Natural {"),
        "{body}"
    );
}

// ---- what the branches have to be -------------------------------------------

#[test]
fn a_second_branch_for_one_constructor_is_unreachable() {
    let source = &lus_testkit::program!("a_second_branch_for_one_constructor_is_unreachable");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.field("covered_by"), vec![".Zero"]);
    assert_eq!(out.line(source), 5, "the marker is on the second branch");
    assert!(!out.only().notes.is_empty(), "it points back at the first");
}

#[test]
fn a_catch_all_with_nothing_left_is_unreachable() {
    let source = &lus_testkit::program!("a_catch_all_with_nothing_left_is_unreachable");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.line(source), 5);
}

#[test]
fn a_constructor_that_fits_and_has_no_branch_is_an_error() {
    let source = &lus_testkit::program!("a_constructor_that_fits_and_has_no_branch_is_an_error");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["Successor"]);
    assert_eq!(out.line(source), 2, "the marker is on the `match`");
}

#[test]
fn a_pattern_with_fields_whose_name_is_no_constructor_is_unknown() {
    let out = main(&lus_testkit::program!(
        "a_pattern_with_fields_whose_name_is_no_constructor_is_unknown"
    ));
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.only().message.contains("`.Zero`, `.Successor`"),
        "{}",
        out.only().message
    );
}

#[test]
fn too_few_fields_in_a_pattern_is_an_error() {
    // `Natural` is erased, so `predecessor` is positional and has to be written
    // (lang.md 2.6).
    let out = main(&lus_testkit::program!(
        "too_few_fields_in_a_pattern_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["predecessor"]);
}

// ---- the type of the scrutinee ----------------------------------------------

#[test]
fn a_match_on_a_function_type_has_nothing_to_look_at() {
    let source = &lus_testkit::program!("a_match_on_a_function_type_has_nothing_to_look_at");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("what"), vec!["a function type"]);
    assert_eq!(out.line(source), 2);
}

#[test]
fn a_match_on_a_declared_former_has_nothing_to_look_at() {
    let out = main(&lus_testkit::program!(
        "a_match_on_a_declared_former_has_nothing_to_look_at"
    ));
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("declared"), vec!["external"]);
    assert_eq!(out.field("type"), vec!["Copy(Natural)"]);
}

#[test]
fn a_match_on_an_extern_type_has_nothing_to_look_at() {
    let out = main(&lus_testkit::program!(
        "a_match_on_an_extern_type_has_nothing_to_look_at"
    ));
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("declared"), vec!["external"]);
}

// ---- indices ----------------------------------------------------------------

#[test]
fn a_branch_the_indices_rule_out_is_unreachable() {
    // `.LessOrEqualReflexive: NaturalLessOrEqual(m, m)`, so for `NaturalLessOrEqual(up(n), .Zero)` its index would make
    // `.Successor(n)` equal to `.Zero`, and two constructors never unify.
    let source = &lus_testkit::program!("a_branch_the_indices_rule_out_is_unreachable");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    // The index is shown as the program wrote it, not as `up` unfolds.
    assert_eq!(out.field("indices"), vec!["up(n)", "0"]);
    assert_eq!(out.line(source), 3);
}

#[test]
fn a_match_on_an_impossible_proof_needs_no_branch_at_all() {
    // Neither `.LessOrEqualReflexive` nor `.LessOrEqualStep` can fit `NaturalLessOrEqual(up(n), .Zero)`, so the `match`
    // has no branch and control never gets past it.
    let out = main(&lus_testkit::program!(
        "a_match_on_an_impossible_proof_needs_no_branch_at_all"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match p as _ return Natural { }"), "{body}");
}

/// A closed number counts as `.Zero` or `.Successor` of the number before it
/// (`lang.md` 2.6), so `0` rules out both constructors of `NaturalLessOrEqual` as `.Zero`
/// does above.
#[test]
fn a_closed_number_in_an_index_counts_as_a_constructor() {
    let out = main(&lus_testkit::program!(
        "a_closed_number_in_an_index_counts_as_a_constructor"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_match_on_a_type_with_no_constructors_needs_no_branch() {
    let out = main(&lus_testkit::program!(
        "a_match_on_a_type_with_no_constructors_needs_no_branch"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_index_that_is_a_stuck_call_keeps_its_branch() {
    // `natural_sum` is recursive, so `natural_sum(a, b)` against `ghost` stops the unification
    // of `.LessOrEqualReflexive`: the branch is required, with the equation as its
    // hypothesis (lang.md 2.6).
    let out = main(&lus_testkit::program!(
        "an_index_that_is_a_stuck_call_keeps_its_branch"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let source = &lus_testkit::program!("an_index_that_is_a_stuck_call_keeps_its_branch_2");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["LessOrEqualReflexive"]);
    assert_eq!(out.line(source), 2, "the marker is on the `match`");
}

#[test]
fn a_vector_of_succ_needs_no_nil_branch() {
    let out = main(&lus_testkit::program!(
        "a_vector_of_succ_needs_no_nil_branch"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_nil_branch_on_a_vector_of_succ_is_unreachable() {
    let source = &lus_testkit::program!("a_nil_branch_on_a_vector_of_succ_is_unreachable");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.field("indices"), vec!["0", "up(n)"]);
    assert_eq!(out.line(source), 3);
}

#[test]
fn a_branch_body_uses_what_the_branch_learnt_about_an_index() {
    // Inside the `.Prepend` branch the length `n` is `.Successor(k)`, so
    // `rebuild(head, tail): ArrayList(T, up(k))` fits `ArrayList(T, n)`.
    let out = main(&lus_testkit::program!(
        "a_branch_body_uses_what_the_branch_learnt_about_an_index"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_branch_body_of_the_length_before_the_refinement_does_not_fit() {
    // The same branch with `tail: ArrayList(T, k)`, which is one shorter than
    // what `n` was refined to.
    let out = main(&lus_testkit::program!(
        "a_branch_body_of_the_length_before_the_refinement_does_not_fit"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn matching_refl_rewrites_the_goal() {
    // The body has type `Equal(a, a)`, which only fits `Equal(a, b)` once the
    // branch has taught the checker that `b` is `a`.
    let out = main(&lus_testkit::program!("matching_refl_rewrites_the_goal"));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn without_the_refinement_the_same_body_does_not_fit() {
    // `same(x = a): Equal(a, a)` where `Equal(a, b)` is asked for and no branch
    // taught anything.
    let out = main(&lus_testkit::program!(
        "without_the_refinement_the_same_body_does_not_fit"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

// ---- the result type --------------------------------------------------------

#[test]
fn a_match_with_no_type_to_go_by_takes_one_from_its_branches() {
    // The binding infers, so the result type is a fresh unknown that the
    // first branch settles (lang.md 2.6).
    let out = main(&lus_testkit::program!(
        "a_match_with_no_type_to_go_by_takes_one_from_its_branches"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- implicit and nested fields ---------------------------------------------

#[test]
fn an_implicit_field_is_left_out_of_a_pattern_and_may_be_bound_by_name() {
    let out = main(&lus_testkit::program!(
        "an_implicit_field_is_left_out_of_a_pattern_and_may_be_bound_by_name"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains(
            "LessOrEqualStep(rest, j: j) with (_: ghost Equal(NaturalLessOrEqual(m, n), p, LessOrEqualStep(m, j, rest))) => j"
        ),
        "{body}"
    );
}

#[test]
fn an_implicit_field_left_out_is_still_bound() {
    let out = main(&lus_testkit::program!(
        "an_implicit_field_left_out_is_still_bound"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains(
            "LessOrEqualStep(rest, p.k: p.k) with (_: ghost Equal(NaturalLessOrEqual(m, n), p, LessOrEqualStep(m, p.k, rest))) => m"
        ),
        "{body}"
    );
}

#[test]
fn a_field_by_a_name_that_is_no_field_is_an_error() {
    let out = main(&lus_testkit::program!(
        "a_field_by_a_name_that_is_no_field_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("fields"), vec!["k", "rest"]);
}

#[test]
fn a_nested_pattern_is_a_match_around_the_branch_body() {
    // `Equal` has one constructor and it fits, so the nested binding is the only
    // case and needs no `else`.
    let out = main(&lus_testkit::program!(
        "a_nested_pattern_is_a_match_around_the_branch_body"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains(concat!(
            "Some(_) with (_'1: ghost Equal(Option(Equal(Natural, a, b)), o, Some(Equal(Natural, a, b), _))) => ",
            "match _ as _'2 return Natural { Reflexivity with (_'2: ghost Equal(Equal(Natural, a, b), _, Reflexivity(Natural, a))) => a, }"
        )),
        "{body}"
    );
}

#[test]
fn a_nested_pattern_that_leaves_a_case_open_names_it() {
    // A nested match is a binding with no `else`, so exactly one constructor
    // of the field's type may fit (lang.md 2.7).
    let out = main(&lus_testkit::program!(
        "a_nested_pattern_that_leaves_a_case_open_names_it"
    ));
    assert_eq!(
        out.codes(),
        vec!["LUS2014"],
        "the inner `.Zero` has no branch"
    );
}

// ---- pattern bindings -------------------------------------------------------

#[test]
fn a_binding_that_is_the_only_case_takes_the_value_apart() {
    let out = main(&lus_testkit::program!(
        "a_binding_that_is_the_only_case_takes_the_value_apart"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match e as _ return Equal(Natural, a, b) { Reflexivity with (_: ghost Equal(Equal(Natural, a, b), e, Reflexivity(Natural, a))) => same(Natural, a), }"),
        "{body}"
    );
}

#[test]
fn a_binding_that_is_not_the_only_case_names_the_others() {
    let source = &lus_testkit::program!("a_binding_that_is_not_the_only_case_names_the_others");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["Zero"]);
    assert_eq!(out.line(source), 2, "the marker is on the binding");
}

#[test]
fn a_binding_with_an_else_covers_the_other_constructors() {
    let out = main(&lus_testkit::program!(
        "a_binding_with_an_else_covers_the_other_constructors"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match n as _ return Natural { Zero with (_: ghost Equal(Natural, n, Zero)) => 0, Successor(p) with (_: ghost Equal(Natural, n, Successor(p))) => p, }"),
        "{body}"
    );
}

#[test]
fn a_binding_whose_index_is_a_stuck_call_is_the_only_case() {
    // `ghost` against `natural_sum(a, b)` stops the unification, so `.Reflexivity` has a branch
    // and it is the only one (lang.md 2.6 and 2.7).
    let out = main(&lus_testkit::program!(
        "a_binding_whose_index_is_a_stuck_call_is_the_only_case"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- metavariables and equations --------------------------------------------

#[test]
fn a_metavariable_made_outside_a_branch_is_solved_inside_it() {
    // The type of the match is an unknown made before any branch, and the
    // first branch settles it under the definitions that branch made.
    let out = main(&lus_testkit::program!(
        "a_metavariable_made_outside_a_branch_is_solved_inside_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_equation_postponed_inside_a_branch_is_solved_after_it() {
    // `natural_sum(?l, ?r) = natural_sum(a, b)` is a call that does not reduce on either
    // side, so it waits; the pinned step of `lang.md` 2.3 settles it at the
    // end of the definition, long after the branch was left.
    let out = main(&lus_testkit::program!(
        "an_equation_postponed_inside_a_branch_is_solved_after_it"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- tuples and a type written in the file ----------------------------------

/// A `match` on a tuple follows the tuple pattern rules (`lang.md` 2.6 and
/// 2.13). A tuple of `Natural` is erased, so its fields are positional.
#[test]
fn a_match_on_a_tuple_binds_every_field() {
    let out = main(&lus_testkit::program!(
        "a_match_on_a_tuple_binds_every_field"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match p as _ return Natural { (a, b) with (_: ghost Equal((a'1: Natural, b'1: Natural), p, (a, b))) => a, }"),
        "{body}"
    );
}

/// The same through a binding, which is what
/// `(got = found, same = found_eq) = array_list.get(..);` is (`lang.md` 2.7).
#[test]
fn a_tuple_binding_takes_every_field() {
    let out = main(&lus_testkit::program!("a_tuple_binding_takes_every_field"));
    assert_eq!(out.codes(), Vec::<String>::new());
}

/// A tuple pattern of one written entry binds that field and leaves the
/// others in the value (`lang.md` 2.13).
#[test]
fn a_tuple_pattern_of_one_entry_binds_that_field_alone() {
    let out = main(&lus_testkit::program!(
        "a_tuple_pattern_of_one_entry_binds_that_field_alone"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match u as _ return Heap { (g, u.left) with (_: ghost Equal((got: Heap, left: Heap), u, (g, u.left))) => g, }"),
        "{body}"
    );
    // `name = name` is allowed there, since `(got)` is no pattern.
    let out = main(&lus_testkit::program!(
        "a_tuple_pattern_of_one_entry_binds_that_field_alone_2"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
}

/// A `type` of the file itself, beside the prelude's.
#[test]
fn a_match_on_a_type_of_the_same_file() {
    let out = main(&lus_testkit::program!("a_match_on_a_type_of_the_same_file"));
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- nested patterns beside one another -------------------------------------
//
// Each nested match stands inside the one before it, so a field's variable has
// a different index in each. These evaluate the term and do not only read it.

#[test]
fn each_of_three_nested_fields_reads_its_own_variable() {
    for (want, body) in [("1", "q"), ("3", "s"), ("6", "w")] {
        let out = evaluating(
            &lus_testkit::program!(&format!(
                "each_of_three_nested_fields_reads_its_own_variable_{want}"
            )),
            "g",
            &[1, 2, 3, 4, 5, 6],
        );
        assert_eq!(out.codes(), Vec::<String>::new(), "for {body}");
        assert_eq!(out.value, Some(want.to_string()), "for {body}");
    }
}

#[test]
fn a_nested_pattern_inside_a_nested_pattern_beside_another_one() {
    let out = evaluating(
        &lus_testkit::program!("a_nested_pattern_inside_a_nested_pattern_beside_another_one"),
        "g",
        &[1, 2, 3, 4, 5, 6],
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.value, Some("6".to_string()));
}

#[test]
fn two_nested_tuple_fields_in_one_pattern_read_their_own_variables() {
    // The same shape with tuples, which bind every field in one branch.
    let out = evaluating(
        &lus_testkit::program!("two_nested_tuple_fields_in_one_pattern_read_their_own_variables"),
        "g",
        &[1, 2, 3, 4],
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.value, Some("3".to_string()));
}

// ---- what LUS2003 says ------------------------------------------------------

#[test]
fn a_second_branch_for_a_real_constructor_names_the_first() {
    let source = &lus_testkit::program!("a_second_branch_for_a_real_constructor_names_the_first");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert!(
        out.only().message.contains("`.Zero` already covers it"),
        "{}",
        out.only().message
    );
}

#[test]
fn a_catch_all_where_nothing_fits_blames_no_branch() {
    // No constructor of `NaturalLessOrEqual(up(n), .Zero)` fits, so the catch-all can never be
    // taken and there is no earlier branch to point at.
    let source = &lus_testkit::program!("a_catch_all_where_nothing_fits_blames_no_branch");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert!(
        out.only()
            .message
            .contains("no constructor of this type fits"),
        "{}",
        out.only().message
    );
    assert!(out.only().notes.is_empty(), "it points at nothing else");
    assert_eq!(out.line(source), 3);
}

// ---- a scrutinee that is a top-level name -----------------------------------

#[test]
fn a_global_scrutinee_is_a_path_and_gets_no_binding() {
    let out = main(&lus_testkit::program!(
        "a_global_scrutinee_is_a_path_and_gets_no_binding"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match three as _ return Natural {"), "{body}");
    assert!(!body.contains("_: Natural = three;"), "{body}");
}

// ---- an unknown among the indices -------------------------------------------

#[test]
fn an_index_the_checker_has_not_worked_out_is_cannot_infer() {
    // The length of the vector is a hole of the body, which nothing fills,
    // so index unification meets an unknown. What cannot be decided is the
    // unknown, not the constructor (lang.md 2.6). In the type of a parameter
    // `_` would be a binder with no name, and no unknown (lang.md 2.3).
    let source = &lus_testkit::program!("an_index_the_checker_has_not_worked_out_is_cannot_infer");
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert!(
        out.only()
            .message
            .contains("cannot tell which constructors fit"),
        "{}",
        out.only().message
    );
    assert_eq!(out.field("waiting").len(), 1);
    assert_eq!(out.line(source), 4, "the marker is at the scrutinee");
}

// ---- the failing files ------------------------------------------------------

/// Every file of `compiler/tests/elab/fail/` whose marker carries a code of
/// this module, run against the prelude of this file.
///
/// They are written against `std/prelude.lus`, which the test helper
/// wires up; each of these uses only names this fixture also has, so the code
/// and the line can be checked now.
const FAILING: &[&str] = &[
    "a_binding_that_is_not_the_only_case",
    "a_branch_after_a_misspelled_constructor",
    "a_branch_that_indices_rule_out",
    "a_catch_all_with_nothing_left",
    "a_constructor_with_no_branch",
    "a_match_on_a_function",
    "a_match_on_an_axiom_type",
    "a_match_on_an_extern_type",
    "a_second_branch_for_one_constructor",
];

#[test]
fn the_failing_files_of_this_module_say_what_their_markers_do() {
    for name in FAILING {
        let path = lus_testkit::repo_root()
            .join("compiler/tests/elab/fail")
            .join(name)
            .join("main.lus");
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
        let out = main(&source);
        let mut found: Vec<(u32, String)> = out
            .diagnostics
            .iter()
            .map(|diag| (line_of(&source, diag.loc.span.start), diag.code.to_string()))
            .collect();
        found.sort();
        assert_eq!(found, lus_testkit::expectations(&source), "in {name}");
    }
}

/// The 1-based line a byte offset falls on.
fn line_of(source: &str, offset: u32) -> u32 {
    let offset = (offset as usize).min(source.len());
    let before = source.get(..offset).unwrap_or("");
    u32::try_from(before.lines().count().max(1)).unwrap_or(1)
}
// ---- the grammar of `lang.md` 2.6 -------------------------------------------
//
// These tests write their types as the source does, in the prelude of this
// file's programs, and read the codes and the dump of `main.lus`.

/// What one run of `main.lus` over the prelude left: the code and message of
/// each error of the elaborator, and the dump.
struct Typed {
    errors: Vec<(String, String)>,
    dump: String,
}

impl Typed {
    fn codes(&self) -> Vec<String> {
        self.errors.iter().map(|(code, _)| code.clone()).collect()
    }

    fn message(&self) -> String {
        self.errors
            .first()
            .map(|(_, message)| message.clone())
            .unwrap_or_default()
    }
}

/// Elaborates `main.lus` over the prelude of this file's programs.
fn typed(text: &str) -> Typed {
    let session = elab_lib::session(&elab_lib::over(&lus_testkit::suite_dir!(), text));
    assert!(session.diagnostics().is_empty(), "phase 1 failed");
    let mut run = top::elaborate(&session);
    let errors = run
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect();
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    Typed { errors, dump }
}

/// A program whose function `f` of one `Natural` is a `match` on it.
fn on_nat(text: &str) -> Typed {
    typed(text)
}

/// The same on an `Option(Natural)`.
fn on_option(text: &str) -> Typed {
    typed(text)
}

/// The same on a proof of `NaturalLessOrEqual(m, n)`, in an erased function.
fn on_le(text: &str) -> Typed {
    typed(text)
}

#[test]
fn a_misspelled_constructor_lists_the_constructors_of_the_type() {
    let out = on_nat(&lus_testkit::program!(
        "a_misspelled_constructor_lists_the_constructors_of_the_type"
    ));
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.message().contains("`.Zero`, `.Successor`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_bare_name_is_a_variable_and_never_a_constructor() {
    // `Zero` is a catch-all of both constructors, so the branch after it can
    // never be taken.
    let out = on_nat(&lus_testkit::program!(
        "a_bare_name_is_a_variable_and_never_a_constructor"
    ));
    assert_eq!(out.codes(), vec!["LUS2003"]);
    // In an expression a bare name is a local or a definition.
    let out = typed(&lus_testkit::program!(
        "a_bare_name_is_a_variable_and_never_a_constructor_2"
    ));
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

#[test]
fn a_constructor_where_another_type_is_expected_is_unknown_there() {
    let out = typed(&lus_testkit::program!(
        "a_constructor_where_another_type_is_expected_is_unknown_there"
    ));
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.message().contains("`.Zero`, `.Successor`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_constructor_with_nothing_to_give_its_type_names_the_full_names() {
    let out = typed(&lus_testkit::program!(
        "a_constructor_with_nothing_to_give_its_type_names_the_full_names"
    ));
    assert_eq!(out.codes(), vec!["LUS2025"]);
    assert!(out.message().contains("`Color.Red`"), "{}", out.message());
    assert!(out.message().contains("`Fruit.Red`"), "{}", out.message());
    let out = typed(&lus_testkit::program!(
        "a_constructor_with_nothing_to_give_its_type_names_the_full_names_2"
    ));
    assert_eq!(out.codes(), vec!["LUS2025"]);
}

#[test]
fn a_constructor_where_a_tuple_type_is_expected_is_unknown() {
    let out = typed(&lus_testkit::program!(
        "a_constructor_where_a_tuple_type_is_expected_is_unknown"
    ));
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(out.message().contains("tuple type"), "{}", out.message());
}

#[test]
fn a_catch_all_of_one_constructor_says_which_to_write() {
    let out = on_nat(&lus_testkit::program!(
        "a_catch_all_of_one_constructor_says_which_to_write"
    ));
    assert_eq!(out.codes(), vec!["LUS2026"]);
    assert!(
        out.message()
            .contains("`_` covers only `.Successor`; write `.Successor(_)`"),
        "{}",
        out.message()
    );
    let out = on_option(&lus_testkit::program!(
        "a_catch_all_of_one_constructor_says_which_to_write_2"
    ));
    assert_eq!(out.codes(), vec!["LUS2026"]);
    assert!(
        out.message().contains("write `.Some as other`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_wildcard_on_a_field_is_never_a_catch_all_of_one_constructor() {
    let out = on_nat(&lus_testkit::program!(
        "a_wildcard_on_a_field_is_never_a_catch_all_of_one_constructor"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn as_names_the_whole_value_the_pattern_takes_apart() {
    // A use of the name is the value it names, written where the use stands.
    let out = on_nat(&lus_testkit::program!(
        "as_names_the_whole_value_the_pattern_takes_apart"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    assert!(
        out.dump.contains(
            "Successor(p) with (_: ghost Equal(Natural, n, Successor(p))) => Successor(p)"
        ),
        "{}",
        out.dump
    );
    let out = typed(&lus_testkit::program!(
        "as_names_the_whole_value_the_pattern_takes_apart_2"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_runtime_value_takes_its_fields_by_name() {
    let out = on_option(&lus_testkit::program!(
        "a_runtime_value_takes_its_fields_by_name"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_option(&lus_testkit::program!(
        "a_runtime_value_takes_its_fields_by_name_2"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // A field may be left out: it stays in the value.
    let out = on_option(&lus_testkit::program!(
        "a_runtime_value_takes_its_fields_by_name_3"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn an_entry_of_a_runtime_value_not_written_as_asked_is_an_error() {
    for (case, (code, rule)) in [
        ("LUS2020", "leave it out"),
        ("LUS2020", "write `value`"),
        ("LUS2055", "name = pattern"),
        ("LUS2055", "write `value = v`"),
    ]
    .into_iter()
    .enumerate()
    {
        let name = format!(
            "an_entry_of_a_runtime_value_not_written_as_asked_is_an_error_case_{}",
            case + 1
        );
        let out = on_option(&lus_testkit::program!(&name));
        assert_eq!(out.codes(), vec![code], "{name}");
        assert!(out.message().contains(rule), "{name}: {}", out.message());
    }
}

#[test]
fn the_implicit_fields_of_a_runtime_value_come_after_the_named_ones() {
    let out = typed(&lus_testkit::program!(
        "the_implicit_fields_of_a_runtime_value_come_after_the_named_ones"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&lus_testkit::program!(
        "the_implicit_fields_of_a_runtime_value_come_after_the_named_ones_2"
    ));
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(out.message().contains("write `n = n`"), "{}", out.message());
    let out = typed(&lus_testkit::program!(
        "the_implicit_fields_of_a_runtime_value_come_after_the_named_ones_3"
    ));
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(
        out.message().contains("write it after `h`"),
        "{}",
        out.message()
    );
}

#[test]
fn an_erased_value_takes_its_fields_by_position() {
    let out = on_le(&lus_testkit::program!(
        "an_erased_value_takes_its_fields_by_position"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(&lus_testkit::program!(
        "an_erased_value_takes_its_fields_by_position_2"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(&lus_testkit::program!(
        "an_erased_value_takes_its_fields_by_position_3"
    ));
    assert_eq!(out.codes(), vec!["LUS2020"]);
    // A field taken by position written by its name means that field, and
    // has no fix that writes it alone, so nothing is said (`lang.md` 8).
    let out = on_le(&lus_testkit::program!(
        "an_erased_value_takes_its_fields_by_position_4"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(&lus_testkit::program!(
        "an_erased_value_takes_its_fields_by_position_5"
    ));
    assert_eq!(out.codes(), vec!["LUS2008"]);
}

#[test]
fn a_pattern_with_no_entry_is_written_bare() {
    let out = on_option(&lus_testkit::program!(
        "a_pattern_with_no_entry_is_written_bare"
    ));
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(out.message().contains("write `.None`"), "{}", out.message());
}

#[test]
fn a_scrutinee_that_is_not_a_path_is_abstracted_in_the_expected_type() {
    // Each branch is checked against `Is` of its constructor, which only the
    // abstraction of `natural_sum(a, b)` gives.
    let out = typed(&lus_testkit::program!(
        "a_scrutinee_that_is_not_a_path_is_abstracted_in_the_expected_type"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn an_index_no_rule_settles_leaves_the_branch_required() {
    // `natural_sum(a, b)` against `.Zero` and `.Successor(k)` is open: both branches are
    // needed.
    let out = typed(&lus_testkit::program!(
        "an_index_no_rule_settles_leaves_the_branch_required"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&lus_testkit::program!(
        "an_index_no_rule_settles_leaves_the_branch_required_2"
    ));
    assert_eq!(out.codes(), vec!["LUS2014"]);
}

// ---- refinement, the class of a pattern, and the messages -------------------

/// The files of a program over the prelude of `checked/`, elaborated and
/// then read by the passes, which report the usage errors. The prelude has
/// `Unit`, which a function with no result returns.
fn checked_with(files: &[(String, String)]) -> elab_lib::Out {
    let mut all = elab_lib::library(&lus_testkit::suite_dir!().join("checked"));
    all.extend_from_slice(files);
    elab_lib::as_written(&all)
}

/// The same with no other file.
fn checked(text: &str) -> elab_lib::Out {
    checked_with(&[("main.lus".to_string(), text.to_string())])
}

/// The code of every error, the elaborator's and then the passes'.
fn all_codes(out: &elab_lib::Out) -> Vec<String> {
    let mut codes = out.codes();
    codes.extend(out.pass_codes());
    codes
}

#[test]
fn a_path_scrutinee_is_refined_in_the_expected_type() {
    let out = typed(&lus_testkit::program!(
        "a_path_scrutinee_is_refined_in_the_expected_type"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_name_bound_to_a_value_is_refined_in_the_expected_type() {
    let out = typed(&lus_testkit::program!(
        "a_name_bound_to_a_value_is_refined_in_the_expected_type"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // Refined, the branch is checked against its constructor.
    let out = typed(&lus_testkit::program!(
        "a_name_bound_to_a_value_is_refined_in_the_expected_type_2"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn the_scrutinee_is_abstracted_under_the_binders_of_the_expected_type() {
    // In a tuple type and in a function type the scrutinee stands under
    // binders of its own.
    let out = typed(&lus_testkit::program!(
        "the_scrutinee_is_abstracted_under_the_binders_of_the_expected_type"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&lus_testkit::program!(
        "the_scrutinee_is_abstracted_under_the_binders_of_the_expected_type_2"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // The branches are still checked against their own constructor.
    let out = typed(&lus_testkit::program!(
        "the_scrutinee_is_abstracted_under_the_binders_of_the_expected_type_3"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
    let out = typed(&lus_testkit::program!(
        "the_scrutinee_is_abstracted_under_the_binders_of_the_expected_type_4"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn a_mismatch_in_a_branch_prints_the_scrutinee_it_refined() {
    let out = typed(&lus_testkit::program!(
        "a_mismatch_in_a_branch_prints_the_scrutinee_it_refined"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
    // The branch refines the call to its constructor in the whole branch
    // (`lang.md` 2.6), so the expected type shows the constructor.
    assert!(
        out.message().contains("expected `Is(Zero)`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_mismatch_where_the_expected_type_keeps_the_scrutinee_says_so() {
    // `Equal(i, i)` with `i: Is(natural_sum(a, b))` does not check with `natural_sum(a, b)` read
    // as a constructor, so it keeps the scrutinee.
    let out = checked(&lus_testkit::program!(
        "checked/a_mismatch_where_the_expected_type_keeps_the_scrutinee_says_so"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"], "{:?}", out.messages());
    let notes: Vec<&str> = out
        .only()
        .notes
        .iter()
        .map(|note| note.message.as_str())
        .collect();
    assert!(
        notes
            .iter()
            .any(|note| note.contains("the expected type keeps this scrutinee")),
        "{notes:?}"
    );
}

#[test]
fn a_type_and_one_of_its_constructors_is_that_constructor() {
    for case in 1..=5 {
        let name = format!("a_type_and_one_of_its_constructors_is_that_constructor_case_{case}");
        let out = typed(&lus_testkit::program!(&name));
        assert!(out.codes().is_empty(), "{name}: {:?}", out.errors);
    }
    // The constructor comes with its type: a field of the wrong type is the
    // ordinary mismatch.
    let out = typed(&lus_testkit::program!(
        "a_type_and_one_of_its_constructors_is_that_constructor"
    ));
    assert_eq!(out.codes(), vec!["LUS2001"]);
    let out = typed(&lus_testkit::program!(
        "a_type_and_one_of_its_constructors_is_that_constructor_2"
    ));
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(out.message().contains("`.Red`"), "{}", out.message());
}

#[test]
fn the_full_name_a_missing_type_asks_for_is_one_that_works() {
    let out = typed(&lus_testkit::program!(
        "the_full_name_a_missing_type_asks_for_is_one_that_works"
    ));
    assert_eq!(out.codes(), vec!["LUS2025"]);
    assert!(out.message().contains("`Fruit.Pear`"), "{}", out.message());
    let out = typed(&lus_testkit::program!(
        "the_full_name_a_missing_type_asks_for_is_one_that_works_2"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

/// A type of another module that the file does not bind is named by its
/// whole path, as a program writes it from the root (`lang.md` 2.9).
#[test]
fn a_type_of_another_module_is_named_by_its_module() {
    let out = checked_with(&lus_testkit::program_files!(
        "a_type_of_another_module_is_named_by_its_module"
    ));
    assert_eq!(out.codes(), vec!["LUS2024"], "{:?}", out.messages());
    assert!(
        out.only().message.contains("`std.shade.Shade`"),
        "{}",
        out.only().message
    );
    // The file reads the module, so its types are in the run.
    let out = checked_with(&lus_testkit::program_files!(
        "a_type_of_another_module_is_named_by_its_module_2"
    ));
    assert_eq!(out.codes(), vec!["LUS2025"], "{:?}", out.messages());
    assert!(
        out.only().message.contains("`std.shade.Shade.Dark`"),
        "{}",
        out.only().message
    );
    let out = checked_with(&lus_testkit::program_files!(
        "a_type_of_another_module_is_named_by_its_module_3"
    ));
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let out = checked_with(&lus_testkit::program_files!(
        "a_type_of_another_module_is_named_by_its_module_4"
    ));
    assert_eq!(out.codes(), vec!["LUS2024"], "{:?}", out.messages());
    assert!(
        out.only().message.contains("`shade.Shade`"),
        "{}",
        out.only().message
    );
}

#[test]
fn an_unused_name_of_as_is_no_use_of_the_fields() {
    let text = &lus_testkit::program!("checked/an_unused_name_of_as_is_no_use_of_the_fields");
    let out = checked(text);
    assert_eq!(
        all_codes(&out),
        Vec::<String>::new(),
        "{:?} {:?}",
        out.messages(),
        out.passes
    );
    // Used alone, the name is one use of every field.
    let out = checked(&lus_testkit::program!(
        "checked/an_unused_name_of_as_is_no_use_of_the_fields_2"
    ));
    assert_eq!(
        all_codes(&out),
        Vec::<String>::new(),
        "{:?} {:?}",
        out.messages(),
        out.passes
    );
}

#[test]
fn a_match_on_the_name_of_as_takes_the_value_apart_once() {
    let out = checked(&lus_testkit::program!(
        "checked/a_match_on_the_name_of_as_takes_the_value_apart_once"
    ));
    assert_eq!(
        all_codes(&out),
        Vec::<String>::new(),
        "{:?} {:?}",
        out.messages(),
        out.passes
    );
}

#[test]
fn a_field_used_by_itself_and_through_the_name_of_as_is_used_twice() {
    let out = checked(&lus_testkit::program!(
        "checked/a_field_used_by_itself_and_through_the_name_of_as_is_used_twice"
    ));
    assert_eq!(all_codes(&out), vec!["LUS4001"], "{:?}", out.passes);
    let passes = &out.passes;
    assert_eq!(elab_lib::field(&passes[0], "path"), vec!["value"]);
}

/// A path on the name of `as` is the field of the value it names: the
/// variable the pattern bound for it, or the path on the scrutinee for a
/// field the pattern left out (`lang.md` 2.6).
#[test]
fn a_path_on_the_name_of_as_is_the_field_of_its_value() {
    let out = checked(&lus_testkit::program!(
        "checked/a_path_on_the_name_of_as_is_the_field_of_its_value"
    ));
    assert_eq!(
        all_codes(&out),
        Vec::<String>::new(),
        "{:?} {:?}",
        out.messages(),
        out.passes
    );
    assert!(out.dump.contains("=> p.h"), "{}", out.dump);
    assert!(out.dump.contains("=> k"), "{}", out.dump);
}

#[test]
fn a_field_left_out_of_a_pattern_on_a_path_is_reached_by_the_path() {
    let out = checked(&lus_testkit::program!(
        "checked/a_field_left_out_of_a_pattern_on_a_path_is_reached_by_the_path"
    ));
    assert_eq!(
        all_codes(&out),
        Vec::<String>::new(),
        "{:?} {:?}",
        out.messages(),
        out.passes
    );
    // Left in the value and never used, it is lost: the error names its path.
    let out = checked(&lus_testkit::program!(
        "checked/a_field_left_out_of_a_pattern_on_a_path_is_reached_by_the_path_2"
    ));
    assert_eq!(all_codes(&out), vec!["LUS4001"], "{:?}", out.passes);
    assert_eq!(elab_lib::field(&out.passes[0], "path"), vec!["p.h"]);
}

#[test]
fn a_field_left_out_of_a_pattern_on_a_call_is_an_error_at_the_binding() {
    let text = &lus_testkit::program!(
        "checked/a_field_left_out_of_a_pattern_on_a_call_is_an_error_at_the_binding"
    );
    let out = checked(text);
    assert_eq!(all_codes(&out), vec!["LUS4001"], "{:?}", out.passes);
    let error = &out.passes[0];
    // The call gives a value used once, so it is bound in front of the
    // binding (`lang.md` 2.7): the path is on what the call gave.
    assert_eq!(elab_lib::field(error, "path"), vec!["pair().h"]);
    // It stands at the binding.
    let at = error.loc.span.start as usize;
    assert!(
        text.get(at..)
            .is_some_and(|rest| rest.starts_with(".Pair(n = m)")),
        "{}",
        text.get(at..).unwrap_or("")
    );
}

/// `Maybe` is `free` and its one field is erased: a pattern on it names the
/// field, as a call does (`lang.md` 2.3 and 2.6).
#[test]
fn a_pattern_follows_the_class_of_the_type_it_takes_apart() {
    let out = typed(&lus_testkit::program!(
        "a_pattern_follows_the_class_of_the_type_it_takes_apart"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&lus_testkit::program!(
        "a_pattern_follows_the_class_of_the_type_it_takes_apart_2"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&lus_testkit::program!(
        "a_pattern_follows_the_class_of_the_type_it_takes_apart_3"
    ));
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(
        out.message().contains("write `proof = proof`"),
        "{}",
        out.message()
    );
    let out = typed(&lus_testkit::program!(
        "a_pattern_follows_the_class_of_the_type_it_takes_apart_4"
    ));
    assert_eq!(out.codes(), vec!["LUS2055"]);
    assert!(out.message().contains("missing"), "{}", out.message());
}

#[test]
fn a_defaulted_field_of_an_erased_value_is_positional_too() {
    // `.D(x, b = y)` and `.D(x)` take the value apart: the field with a
    // default is implicit, so it is written by name after the others or left
    // out, and `.D(x, y)` writes one entry too many (`lang.md` 2.3).
    let name = "a_defaulted_field_of_an_erased_value_is_positional_too_case_1";
    let out = typed(&lus_testkit::program!(name));
    assert_eq!(out.codes(), vec!["LUS2008"], "{name}: {:?}", out.errors);
    for case in 2..=3 {
        let name = format!("a_defaulted_field_of_an_erased_value_is_positional_too_case_{case}");
        let out = typed(&lus_testkit::program!(&name));
        assert!(out.codes().is_empty(), "{name}: {:?}", out.errors);
    }
    let out = typed(&lus_testkit::program!(
        "a_defaulted_field_of_an_erased_value_is_positional_too"
    ));
    assert_eq!(out.codes(), vec!["LUS2008"]);
    let out = typed(&lus_testkit::program!(
        "a_defaulted_field_of_an_erased_value_is_positional_too_2"
    ));
    assert_eq!(out.codes(), vec!["LUS2020"]);
}

#[test]
fn a_name_bound_twice_in_one_pattern_is_an_error() {
    let out = typed(&lus_testkit::program!(
        "a_name_bound_twice_in_one_pattern_is_an_error"
    ));
    assert_eq!(out.codes(), vec!["LUS1007"]);
    assert!(out.message().contains("`x`"), "{}", out.message());
    // `as` and a nested pattern are part of the one pattern.
    let out = on_option(&lus_testkit::program!(
        "a_name_bound_twice_in_one_pattern_is_an_error_2"
    ));
    assert_eq!(out.codes(), vec!["LUS1007"]);
}

#[test]
fn a_branch_covered_by_one_with_as_is_named_once() {
    let out = typed(&lus_testkit::program!(
        "a_branch_covered_by_one_with_as_is_named_once"
    ));
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert!(
        out.message().contains("`.Some as b` already covers it"),
        "{}",
        out.message()
    );
}
