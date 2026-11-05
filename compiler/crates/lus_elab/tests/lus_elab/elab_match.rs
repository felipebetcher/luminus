//! `match`, index unification in the elaborator, and pattern binding
//! (`lang.md` 2.6 and 2.7).
//!
//! Every test reads a prelude written as the source writes it, [`TYPES`], so
//! the types a test matches on are the `type` definitions a program would
//! declare.
//!
//! A test that has to know what a term MEANS and not only what it prints
//! evaluates it with [`evaluating`], which calls a definition on numbers and
//! writes the normal form out.

use crate::elab_lib;
use lus_core::eval::eval;
use lus_core::ids::{Lvl, Origin};
use lus_core::nat::BigUint;
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::Term;
use lus_core::value::Env;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::top::Elaboration;
use lus_elab::{dump, top};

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

/// One file `main.lus` over [`TYPES`].
fn main(text: &str) -> Out {
    run_probing(text, None)
}

/// The same, and then `name(arguments)` evaluated to its normal form, so that a
/// test can say what a term means and not only what it prints.
fn evaluating(text: &str, name: &str, args: &[u64]) -> Out {
    run_probing(text, Some((name, args)))
}

fn run_probing(text: &str, probe: Option<(&str, &[u64])>) -> Out {
    let session = elab_lib::session(&[("lib/prelude.lus", TYPES), ("main.lus", text)]);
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
    let head = ctx.add(Term::Global(global), Origin::CHECKER);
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
    let out = main(
        "f = function (n: Natural) -> Natural {\n\
         \x20   match n {\n\
         \x20       .Zero { n }\n\
         \x20       .Successor(p) { p }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = main(
        "f = function (n: Natural) -> Natural {\n\
         \x20   match n {\n\
         \x20       .Successor(p) { p }\n\
         \x20       .Zero { n }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (n: Natural) { match n as _ return Natural { Zero with (_: ghost Equal(Natural, n, Zero)) => n, Successor(p) with (_: ghost Equal(Natural, n, Successor(p))) => p, }; }"
    );
}

#[test]
fn a_catch_all_by_name_takes_the_constructors_that_are_left() {
    let out = main(
        "f = function (c: Color) -> Color {\n\
         \x20   match c {\n\
         \x20       .Red { c }\n\
         \x20       rest { rest }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = main(
        "f = function (c: Color) -> Color {\n\
         \x20   match c {\n\
         \x20       .Red { .Green }\n\
         \x20       _ { c }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (c: Color) { match c as _ return Color { Red with (_: ghost Equal(Color, c, Red)) => Green, _ => c, }; }"
    );
}

#[test]
fn a_catch_all_alone_covers_every_constructor() {
    let out = main(
        "f = function (n: Natural) -> Natural {\n\
         \x20   match n {\n\
         \x20       rest { rest }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("_ => { rest: Natural = n; rest; }"), "{body}");
}

#[test]
fn a_scrutinee_that_is_a_call_is_bound_by_a_binding_first() {
    // The `Match` of the core is always on a path (lang.md 2.6).
    let out = main(
        "f = function (a: Natural, b: Natural) -> Natural {\n\
         \x20   match a + b {\n\
         \x20       .Zero { a }\n\
         \x20       .Successor(p) { p }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("{ a + b: Natural = natural_sum(a, b); match a + b as _ return Natural {"),
        "{body}"
    );
}

// ---- what the branches have to be -------------------------------------------

#[test]
fn a_second_branch_for_one_constructor_is_unreachable() {
    let source = "f = function (n: Natural) -> Natural {\n\
                  \x20   match n {\n\
                  \x20       .Zero { n }\n\
                  \x20       .Successor(p) { p }\n\
                  \x20       .Zero { n }\n\
                  \x20   }\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.field("covered_by"), vec![".Zero"]);
    assert_eq!(out.line(source), 5, "the marker is on the second branch");
    assert!(!out.only().notes.is_empty(), "it points back at the first");
}

#[test]
fn a_catch_all_with_nothing_left_is_unreachable() {
    let source = "f = function (n: Natural) -> Natural {\n\
                  \x20   match n {\n\
                  \x20       .Zero { n }\n\
                  \x20       .Successor(p) { p }\n\
                  \x20       rest { n }\n\
                  \x20   }\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.line(source), 5);
}

#[test]
fn a_constructor_that_fits_and_has_no_branch_is_an_error() {
    let source = "f = function (n: Natural) -> Natural {\n\
                  \x20   match n {\n\
                  \x20       .Zero { n }\n\
                  \x20   }\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["Successor"]);
    assert_eq!(out.line(source), 2, "the marker is on the `match`");
}

#[test]
fn a_pattern_with_fields_whose_name_is_no_constructor_is_unknown() {
    let out = main(
        "f = function (n: Natural) -> Natural {\n\
         \x20   match n {\n\
         \x20       .Zero { n }\n\
         \x20       .Soem(p) { n }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = main(
        "f = function (n: Natural) -> Natural {\n\
         \x20   match n {\n\
         \x20       .Zero { n }\n\
         \x20       .Successor { n }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["predecessor"]);
}

// ---- the type of the scrutinee ----------------------------------------------

#[test]
fn a_match_on_a_function_type_has_nothing_to_look_at() {
    let source = "f = function (g: function (x: Natural) -> Natural) -> Natural {\n\
                  \x20   match g {\n\
                  \x20       _ { .Zero }\n\
                  \x20   }\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("what"), vec!["a function type"]);
    assert_eq!(out.line(source), 2);
}

#[test]
fn a_match_on_a_declared_former_has_nothing_to_look_at() {
    let out = main(
        "f = function (c: Copy(Natural)) -> Natural {\n\
         \x20   match c {\n\
         \x20       _ { .Zero }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("declared"), vec!["external"]);
    assert_eq!(out.field("type"), vec!["Copy(Natural)"]);
}

#[test]
fn a_match_on_an_extern_type_has_nothing_to_look_at() {
    let out = main(
        "f = function (x: u64) -> Natural {\n\
         \x20   match x {\n\
         \x20       _ { .Zero }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("declared"), vec!["external"]);
}

// ---- indices ----------------------------------------------------------------

#[test]
fn a_branch_the_indices_rule_out_is_unreachable() {
    // `.LessOrEqualReflexive: NaturalLessOrEqual(m, m)`, so for `NaturalLessOrEqual(up(n), .Zero)` its index would make
    // `.Successor(n)` equal to `.Zero`, and two constructors never unify.
    let source = "f = function (n: Natural, p: up(n) <= .Zero) -> Natural {\n\
                  \x20   match p {\n\
                  \x20       .LessOrEqualReflexive { n }\n\
                  \x20   }\n\
                  };\n";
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
    let out = main(
        "f = function (n: Natural, p: up(n) <= .Zero) -> Natural {\n\
         \x20   match p { }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match p as _ return Natural { }"), "{body}");
}

/// A closed number counts as `.Zero` or `.Successor` of the number before it
/// (`lang.md` 2.6), so `0` rules out both constructors of `NaturalLessOrEqual` as `.Zero`
/// does above.
#[test]
fn a_closed_number_in_an_index_counts_as_a_constructor() {
    let out = main(
        "f = function (n: Natural, p: up(n) <= 0) -> Natural {\n\
         \x20   match p { }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_match_on_a_type_with_no_constructors_needs_no_branch() {
    let out = main(
        "f = function (e: Empty) -> Natural {\n\
         \x20   match e { }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_index_that_is_a_stuck_call_keeps_its_branch() {
    // `natural_sum` is recursive, so `natural_sum(a, b)` against `ghost` stops the unification
    // of `.LessOrEqualReflexive`: the branch is required, with the equation as its
    // hypothesis (lang.md 2.6).
    let text = "f = function (a: Natural, b: Natural, p: 0 <= a + b) -> Natural {\n\
                \x20   match p {\n";
    let out = main(&format!(
        "{text}        .LessOrEqualReflexive {{ a }}\n        .LessOrEqualStep(rest) {{ a }}\n    }}\n}};\n"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let source = format!("{text}        .LessOrEqualStep(rest) {{ a }}\n    }}\n}};\n");
    let out = main(&source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["LessOrEqualReflexive"]);
    assert_eq!(out.line(&source), 2, "the marker is on the `match`");
}

#[test]
fn a_vector_of_succ_needs_no_nil_branch() {
    let out = main(
        "f = function (T: Type = _, n: Natural, v: ArrayList(T, up(n))) -> Natural {\n\
         \x20   match v {\n\
         \x20       .Prepend(head, tail) { n }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_nil_branch_on_a_vector_of_succ_is_unreachable() {
    let source = "f = function (T: Type = _, n: Natural, v: ArrayList(T, up(n))) -> Natural {\n\
                  \x20   match v {\n\
                  \x20       .Nil { n }\n\
                  \x20       .Prepend(head, tail) { n }\n\
                  \x20   }\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.field("indices"), vec!["0", "up(n)"]);
    assert_eq!(out.line(source), 3);
}

#[test]
fn a_branch_body_uses_what_the_branch_learnt_about_an_index() {
    // Inside the `.Prepend` branch the length `n` is `.Successor(k)`, so
    // `node_of_views_is_map(head, tail): ArrayList(T, up(k))` fits `ArrayList(T, n)`.
    let out = main(
        "f = function (T: Type, n: Natural, v: ArrayList(T, n)) -> ArrayList(T, n) {\n\
         \x20   match v {\n\
         \x20       .Nil { v }\n\
         \x20       .Prepend(head, tail) { node_of_views_is_map(head, tail) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_branch_body_of_the_length_before_the_refinement_does_not_fit() {
    // The same branch with `tail: ArrayList(T, k)`, which is one shorter than
    // what `n` was refined to.
    let out = main(
        "f = function (T: Type, n: Natural, v: ArrayList(T, n)) -> ArrayList(T, n) {\n\
         \x20   match v {\n\
         \x20       .Nil { v }\n\
         \x20       .Prepend(head, tail) { tail }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn matching_refl_rewrites_the_goal() {
    // The body has type `Equal(a, a)`, which only fits `Equal(a, b)` once the
    // branch has taught the checker that `b` is `a`.
    let out = main(
        "f = function (a: Natural = _, b: Natural = _, e: a == b) -> a == b {\n\
         \x20   match e {\n\
         \x20       .Reflexivity { same(x = a) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn without_the_refinement_the_same_body_does_not_fit() {
    // `same(x = a): Equal(a, a)` where `Equal(a, b)` is asked for and no branch
    // taught anything.
    let out = main(
        "f = function (a: Natural = _, b: Natural = _) -> a == b {\n\
         \x20   same(x = a)\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

// ---- the result type --------------------------------------------------------

#[test]
fn a_match_with_no_type_to_go_by_takes_one_from_its_branches() {
    // The binding infers, so the result type is a fresh unknown that the
    // first branch settles (lang.md 2.6).
    let out = main(
        "f = function (n: Natural) -> Natural {\n\
         \x20   m = match n {\n\
         \x20       .Zero { n }\n\
         \x20       .Successor(p) { p }\n\
         \x20   };\n\
         \x20   m\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- implicit and nested fields ---------------------------------------------

#[test]
fn an_implicit_field_is_left_out_of_a_pattern_and_may_be_bound_by_name() {
    let out = main(
        "f = function (m: Natural = _, n: Natural = _, p: m <= n) -> Natural {\n\
         \x20   match p {\n\
         \x20       .LessOrEqualReflexive { m }\n\
         \x20       .LessOrEqualStep(rest, k = j) { j }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = main(
        "f = function (m: Natural = _, n: Natural = _, p: m <= n) -> Natural {\n\
         \x20   match p {\n\
         \x20       .LessOrEqualReflexive { m }\n\
         \x20       .LessOrEqualStep(rest) { m }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = main(
        "f = function (m: Natural = _, n: Natural = _, p: m <= n) -> Natural {\n\
         \x20   match p {\n\
         \x20       .LessOrEqualReflexive { m }\n\
         \x20       .LessOrEqualStep(rest, j = j) { m }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("fields"), vec!["k", "rest"]);
}

#[test]
fn a_nested_pattern_is_a_match_around_the_branch_body() {
    // `Equal` has one constructor and it fits, so the nested binding is the only
    // case and needs no `else`.
    let out = main(
        "f = function (a: Natural = _, b: Natural = _, o: Option(a == b)) -> Natural {\n\
         \x20   match o {\n\
         \x20       .None { a }\n\
         \x20       .Some(value = .Reflexivity) { a }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = main(
        "f = function (o: Option(Natural)) -> Natural {\n\
         \x20   match o {\n\
         \x20       .None { 0 }\n\
         \x20       .Some(value = .Successor(.Successor(k))) { k }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(
        out.codes(),
        vec!["LUS2014"],
        "the inner `.Zero` has no branch"
    );
}

// ---- pattern bindings -------------------------------------------------------

#[test]
fn a_binding_that_is_the_only_case_takes_the_value_apart() {
    let out = main(
        "f = function (a: Natural = _, b: Natural = _, e: a == b) -> a == b {\n\
         \x20   .Reflexivity = e;\n\
         \x20   same(x = a)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match e as _ return Equal(Natural, a, b) { Reflexivity with (_: ghost Equal(Equal(Natural, a, b), e, Reflexivity(Natural, a))) => same(Natural, a), }"),
        "{body}"
    );
}

#[test]
fn a_binding_that_is_not_the_only_case_names_the_others() {
    let source = "f = function (n: Natural) -> Natural {\n\
                  \x20   .Successor(p) = n;\n\
                  \x20   p\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["Zero"]);
    assert_eq!(out.line(source), 2, "the marker is on the binding");
}

#[test]
fn a_binding_with_an_else_covers_the_other_constructors() {
    let out = main(
        "f = function (n: Natural) -> Natural {\n\
         \x20   .Successor(p) = n else {\n\
         \x20       .Zero { 0 }\n\
         \x20   };\n\
         \x20   p\n\
         };\n",
    );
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
    let out = main(
        "f = function (a: Natural, b: Natural, e: 0 == a + b) -> Natural {\n\
         \x20   .Reflexivity = e;\n\
         \x20   a\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- metavariables and equations --------------------------------------------

#[test]
fn a_metavariable_made_outside_a_branch_is_solved_inside_it() {
    // The type of the match is an unknown made before any branch, and the
    // first branch settles it under the definitions that branch made.
    let out = main(
        "f = function (T: Type = _, n: Natural = _, v: ArrayList(T, n)) -> Natural {\n\
         \x20   m = match v {\n\
         \x20       .Nil { n }\n\
         \x20       .Prepend(head, tail) { n }\n\
         \x20   };\n\
         \x20   m\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_equation_postponed_inside_a_branch_is_solved_after_it() {
    // `natural_sum(?l, ?r) = natural_sum(a, b)` is a call that does not reduce on either
    // side, so it waits; the pinned step of `lang.md` 2.3 settles it at the
    // end of the definition, long after the branch was left.
    let out = main(
        "f = function (a: Natural, b: Natural, n: Natural, e: a + b == a + b) -> Natural {\n\
         \x20   match n {\n\
         \x20       .Zero { a }\n\
         \x20       .Successor(p) { told(_, _, e) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- tuples and a type written in the file ----------------------------------

/// A `match` on a tuple follows the tuple pattern rules (`lang.md` 2.6 and
/// 2.13). A tuple of `Natural` is erased, so its fields are positional.
#[test]
fn a_match_on_a_tuple_binds_every_field() {
    let out = main(
        "f = function (p: (a: Natural, b: Natural)) -> Natural {\n\
         \x20   match p {\n\
         \x20       (a, b) { a }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = main(
        "f = function (p: (a: Natural, b: Natural)) -> Natural {\n\
         \x20   (a, b) = p;\n\
         \x20   a\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

/// A tuple pattern of one written entry binds that field and leaves the
/// others in the value (`lang.md` 2.13).
#[test]
fn a_tuple_pattern_of_one_entry_binds_that_field_alone() {
    let out = main(
        "f = function (u: (got: Heap, left: Heap)) -> Heap {\n\
         \x20   (got = g) = u;\n\
         \x20   g\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match u as _ return Heap { (g, u.left) with (_: ghost Equal((got: Heap, left: Heap), u, (g, u.left))) => g, }"),
        "{body}"
    );
    // `name = name` is allowed there, since `(got)` is no pattern.
    let out = main(
        "f = function (u: (got: Heap, left: Heap)) -> Heap {\n\
         \x20   (got = got) = u;\n\
         \x20   got\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

/// A `type` of the file itself, beside the prelude's.
#[test]
fn a_match_on_a_type_of_the_same_file() {
    let out = main(
        "Bit = type { Off, On };\n\
         g = function (b: Bit) -> Natural {\n\
         \x20   match b {\n\
         \x20       .Off { 0 }\n\
         \x20       .On { 1 }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- nested patterns beside one another -------------------------------------
//
// Each nested match stands inside the one before it, so a field's variable has
// a different index in each. These evaluate the term and do not only read it.

/// Types with one constructor each, so that every nested pattern is the only
/// case. They hold `Natural`, so they are erased and their fields positional.
const NESTED: &str = "\
Two = type { Two(x: Natural, y: Natural) };
Four = type { Four(l: Two, r: Two) };
Six = type { Six(l: Two, m: Two, r: Two) };
Deep = type { Deep(l: Four, r: Two) };
";

#[test]
fn each_of_three_nested_fields_reads_its_own_variable() {
    for (want, body) in [("1", "q"), ("3", "s"), ("6", "w")] {
        let out = evaluating(
            &format!(
                "{NESTED}\
                 g = function (a: Natural, b: Natural, c: Natural, d: Natural, e: Natural, f: Natural) -> Natural {{\n\
                 \x20   x: Six = .Six(.Two(a, b), .Two(c, d), .Two(e, f));\n\
                 \x20   match x {{\n\
                 \x20       .Six(.Two(q, r), .Two(s, t), .Two(v, w)) {{ {body} }}\n\
                 \x20   }}\n\
                 }};\n"
            ),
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
        &format!(
            "{NESTED}\
             g = function (a: Natural, b: Natural, c: Natural, d: Natural, e: Natural, f: Natural) -> Natural {{\n\
             \x20   x: Deep = .Deep(.Four(.Two(a, b), .Two(c, d)), .Two(e, f));\n\
             \x20   match x {{\n\
             \x20       .Deep(.Four(.Two(q, r), .Two(s, t)), .Two(v, w)) {{ w }}\n\
             \x20   }}\n\
             }};\n"
        ),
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
        "g = function (a: Natural, b: Natural, c: Natural, d: Natural) -> Natural {\n\
         \x20   p: (l: (x: Natural, y: Natural), r: (x: Natural, y: Natural)) = ((a, b), (c, d));\n\
         \x20   match p {\n\
         \x20       ((q, r), (s, t)) { s }\n\
         \x20   }\n\
         };\n",
        "g",
        &[1, 2, 3, 4],
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.value, Some("3".to_string()));
}

// ---- what LUS2003 says ------------------------------------------------------

#[test]
fn a_second_branch_for_a_real_constructor_names_the_first() {
    let source = "f = function (n: Natural) -> Natural {\n\
                  \x20   match n {\n\
                  \x20       .Zero { n }\n\
                  \x20       .Successor(p) { p }\n\
                  \x20       .Zero { n }\n\
                  \x20   }\n\
                  };\n";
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
    let source = "f = function (n: Natural, p: up(n) <= .Zero) -> Natural {\n\
                  \x20   match p {\n\
                  \x20       rest { n }\n\
                  \x20   }\n\
                  };\n";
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
    let out = main(
        "three: Natural = 3;\n\
         f = function () -> Natural {\n\
         \x20   match three {\n\
         \x20       .Zero { 0 }\n\
         \x20       .Successor(p) { p }\n\
         \x20   }\n\
         };\n",
    );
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
    let source = "external some: function (T: Type = _, n: Natural = _) -> ArrayList(T, n);\n\
                  f = function (T: Type) -> Natural {\n\
                  \x20   v: ArrayList(T, _) = some();\n\
                  \x20   match v {\n\
                  \x20       .Nil { 0 }\n\
                  \x20       .Prepend(head, tail) { 1 }\n\
                  \x20   }\n\
                  };\n";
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
// These tests write their types as the source does, in the prelude below, and
// read the codes and the dump of `main.lus`.

/// The prelude of every test, in the grammar of `lang.md` 2.4: `Natural`, `NaturalLessOrEqual`,
/// `Is`, `Equal` and `ArrayList` of `Natural` are of class `ghost`, `Option` and `Pair` hold
/// runtime values. `up` is `.Successor` behind a name, so an index written with it
/// still unifies with a constructor; `natural_sum` is recursive, so a call of it on
/// variables is stuck.
const TYPES: &str = "\
public Natural = type { public Zero, public Successor(predecessor: Self) };
public NaturalLessOrEqual = type (m: Natural, n: Natural) {
    public LessOrEqualReflexive: Self(m, m),
    public LessOrEqualStep(k: Natural = _, rest: Self(m, k)): Self(m, .Successor(k)),
};
public Is = type (n: Natural) { public IsZero: Self(.Zero), public IsSucc(k: Natural = _): Self(.Successor(k)) };
public Option = type (T: Type) { public None, public Some(value: T) };
public Color = free type { public Red, public Green, public Blue };
public Fruit = free type { public Red, public Pear };
public external Heap: linear Type;
public Pair = type { public Pair(h: Heap, n: Natural, g: ghost Heap) };
public natural_sum = function (a: Natural, b: Natural) -> Natural {
    match a {
        .Zero { b }
        .Successor(a1) { .Successor(self(a1, b)) }
    }
};
public Empty = type { };
public Equal = type (T: Type = _, left: T, right: T) { public Reflexivity: Self(left, left) };
public ArrayList = type (T: Type, count: Natural) {
    public Nil: Self(T, .Zero),
    public Prepend(k: Natural, head: T, tail: Self(T, k)): Self(T, .Successor(k)),
};
public up = function (n: Natural) -> Natural { .Successor(n) };
public same = function (T: Type = _, x: T = _) -> x == x { .Reflexivity };
public external node_of_views_is_map: function (T: Type = _, k: Natural = _, head: T, tail: ArrayList(T, k)) -> ArrayList(T, up(k));
public external told: function (l: Natural, r: Natural, e: l + r == l + r) -> Natural;
public external Copy: function (T: Type) -> ghost Type;
";

/// What one run of `main.lus` over [`TYPES`] left: the code and message of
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

/// Elaborates `main.lus` over [`TYPES`].
fn typed(text: &str) -> Typed {
    let session = elab_lib::session(&[("lib/prelude.lus", TYPES), ("main.lus", text)]);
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

/// A function of one `Natural` whose body is a `match` on it with these
/// branches.
fn on_nat(branches: &str) -> Typed {
    typed(&format!(
        "f = function (n: Natural) -> Natural {{\n    match n {{\n{branches}\n    }}\n}};\n"
    ))
}

/// The same on an `Option(Natural)`.
fn on_option(branches: &str) -> Typed {
    typed(&format!(
        "f = function (o: Option(Natural)) -> Natural {{\n    match o {{\n{branches}\n    }}\n}};\n"
    ))
}

/// The same on a proof of `NaturalLessOrEqual(m, n)`, in an erased function.
fn on_le(branches: &str) -> Typed {
    typed(&format!(
        "f = ghost function (m: Natural = _, n: Natural = _, less_or_equal: m <= n) -> Natural {{\n    match less_or_equal {{\n{branches}\n    }}\n}};\n"
    ))
}

#[test]
fn a_misspelled_constructor_lists_the_constructors_of_the_type() {
    let out = on_nat(".Zeor { .Zero }\n.Successor(p) { p }");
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
    let out = on_nat("Zero { .Zero }\n.Successor(p) { p }");
    assert_eq!(out.codes(), vec!["LUS2003"]);
    // In an expression a bare name is a local or a definition.
    let out = typed("x: Natural = Zero;\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

#[test]
fn a_constructor_where_another_type_is_expected_is_unknown_there() {
    let out = typed("x: Natural = .Red;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.message().contains("`.Zero`, `.Successor`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_constructor_with_nothing_to_give_its_type_names_the_full_names() {
    let out = typed("x = .Red;\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
    assert!(out.message().contains("`Color.Red`"), "{}", out.message());
    assert!(out.message().contains("`Fruit.Red`"), "{}", out.message());
    let out = typed("x = .Some(value = .Zero);\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
}

#[test]
fn a_constructor_where_a_tuple_type_is_expected_is_unknown() {
    let out = typed("x: (a: Natural, b: Natural) = .None;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(out.message().contains("tuple type"), "{}", out.message());
}

#[test]
fn a_catch_all_of_one_constructor_says_which_to_write() {
    let out = on_nat(".Zero { .Zero }\n_ { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2026"]);
    assert!(
        out.message()
            .contains("`_` covers only `.Successor`; write `.Successor(_)`"),
        "{}",
        out.message()
    );
    let out = on_option(".None { .Zero }\nother { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2026"]);
    assert!(
        out.message().contains("write `.Some as other`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_wildcard_on_a_field_is_never_a_catch_all_of_one_constructor() {
    let out = on_nat(".Zero { .Zero }\n.Successor(_) { .Zero }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn as_names_the_whole_value_the_pattern_takes_apart() {
    // A use of the name is the value it names, written where the use stands.
    let out = on_nat(".Zero { .Zero }\n.Successor(p) as whole { whole }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    assert!(
        out.dump.contains(
            "Successor(p) with (_: ghost Equal(Natural, n, Successor(p))) => Successor(p)"
        ),
        "{}",
        out.dump
    );
    let out = typed(
        "f = function (c: Color) -> Color {\n    match c {\n        .Red { .Red }\n        _ as other { other }\n    }\n};\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_runtime_value_takes_its_fields_by_name() {
    let out = on_option(".None { .Zero }\n.Some(value) { value }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_option(".None { .Zero }\n.Some(value = v) { v }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // A field may be left out: it stays in the value.
    let out = on_option(".None { .Zero }\n.Some { .Zero }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn an_entry_of_a_runtime_value_not_written_as_asked_is_an_error() {
    for (entry, code, rule) in [
        ("value = _", "LUS2020", "leave it out"),
        ("value = value", "LUS2020", "write `value`"),
        ("_", "LUS2020", "name = pattern"),
        ("v", "LUS2020", "write `value = v`"),
    ] {
        let out = on_option(&format!(".None {{ .Zero }}\n.Some({entry}) {{ .Zero }}"));
        assert_eq!(out.codes(), vec![code], "{entry}");
        assert!(out.message().contains(rule), "{entry}: {}", out.message());
    }
}

#[test]
fn the_implicit_fields_of_a_runtime_value_come_after_the_named_ones() {
    let out = typed("f = function (p: Pair) -> Heap {\n    .Pair(h, n = m) = p;\n    h\n};\n");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed("f = function (p: Pair) -> Heap {\n    .Pair(h, n) = p;\n    h\n};\n");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(out.message().contains("write `n = n`"), "{}", out.message());
    let out = typed("f = function (p: Pair) -> Heap {\n    .Pair(n = m, h) = p;\n    h\n};\n");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(
        out.message().contains("write it after `h`"),
        "{}",
        out.message()
    );
}

#[test]
fn an_erased_value_takes_its_fields_by_position() {
    let out = on_le(".LessOrEqualReflexive { .Zero }\n.LessOrEqualStep(rest) { .Zero }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(".LessOrEqualReflexive { .Zero }\n.LessOrEqualStep(rest, k = j) { j }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(".LessOrEqualReflexive { .Zero }\n.LessOrEqualStep(k = j, rest) { j }");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    let out = on_le(".LessOrEqualReflexive { .Zero }\n.LessOrEqualStep(rest = r) { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    let out = on_le(".LessOrEqualReflexive { .Zero }\n.LessOrEqualStep { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2008"]);
}

#[test]
fn a_pattern_with_no_entry_is_written_bare() {
    let out = on_option(".None() { .Zero }\n.Some { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(out.message().contains("write `.None`"), "{}", out.message());
}

#[test]
fn a_scrutinee_that_is_not_a_path_is_abstracted_in_the_expected_type() {
    // Each branch is checked against `Is` of its constructor, which only the
    // abstraction of `natural_sum(a, b)` gives.
    let out = typed(
        "f = ghost function (a: Natural, b: Natural) -> Is(a + b) {\n    match a + b {\n        .Zero { .IsZero }\n        .Successor(k) { .IsSucc(k = k) }\n    }\n};\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn an_index_no_rule_settles_leaves_the_branch_required() {
    // `natural_sum(a, b)` against `.Zero` and `.Successor(k)` is open: both branches are
    // needed.
    let text =
        "f = ghost function (a: Natural, b: Natural, i: Is(a + b)) -> Natural {\n    match i {\n";
    let out = typed(&format!(
        "{text}        .IsZero {{ .Zero }}\n        .IsSucc(k = j) {{ j }}\n    }}\n}};\n"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&format!("{text}        .IsZero {{ .Zero }}\n    }}\n}};\n"));
    assert_eq!(out.codes(), vec!["LUS2014"]);
}

// ---- refinement, the class of a pattern, and the messages -------------------

/// `main.lus` over [`TYPES`] with the files of `extra` beside it, elaborated
/// and then read by the passes, which report the usage errors.
/// The prelude has `Unit` too, which a function with no result returns.
fn checked_with(text: &str, extra: &[(&str, &str)]) -> elab_lib::Out {
    let prelude = format!("{TYPES}public Unit = free type {{ public Unit }};\n");
    let mut files = vec![("lib/prelude.lus", prelude.as_str()), ("main.lus", text)];
    files.extend_from_slice(extra);
    elab_lib::as_written(&files)
}

/// The same with no other file.
fn checked(text: &str) -> elab_lib::Out {
    checked_with(text, &[])
}

/// The code of every error, the elaborator's and then the passes'.
fn all_codes(out: &elab_lib::Out) -> Vec<String> {
    let mut codes = out.codes();
    codes.extend(out.pass_codes());
    codes
}

#[test]
fn a_path_scrutinee_is_refined_in_the_expected_type() {
    let out = typed(
        "R = ghost type { public R(count: Natural) };\n\
         f = ghost function (v: R) -> Is(v.count) {\n\
         \x20   match v.count {\n\
         \x20       .Zero { .IsZero }\n\
         \x20       .Successor(k) { .IsSucc(k = k) }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_name_bound_to_a_value_is_refined_in_the_expected_type() {
    let out = typed(
        "f = ghost function (a: Natural, b: Natural) -> Natural {\n\
         \x20   x = a + b;\n\
         \x20   p: Is(x) = match x {\n\
         \x20       .Zero { .IsZero }\n\
         \x20       .Successor(k) { .IsSucc(k = k) }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // Refined, the branch is checked against its constructor.
    let out = typed(
        "f = ghost function (a: Natural, b: Natural) -> Natural {\n\
         \x20   x = a + b;\n\
         \x20   p: Is(x) = match x {\n\
         \x20       .Zero { .IsSucc(k = .Zero) }\n\
         \x20       .Successor(k) { .IsSucc(k = k) }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn the_scrutinee_is_abstracted_under_the_binders_of_the_expected_type() {
    // In a tuple type and in a function type the scrutinee stands under
    // binders of its own.
    let out = typed(
        "f = ghost function (a: Natural, b: Natural) -> (k: Natural, p: Is(a + b)) {\n\
         \x20   match a + b {\n\
         \x20       .Zero { (.Zero, .IsZero) }\n\
         \x20       .Successor(j) { (.Zero, .IsSucc(k = j)) }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(
        "f = ghost function (a: Natural, b: Natural) -> Natural {\n\
         \x20   g: function (u: Natural) -> Is(a + b) = match a + b {\n\
         \x20       .Zero { function (u) { .IsZero } }\n\
         \x20       .Successor(j) { function (u) { .IsSucc(k = j) } }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // The branches are still checked against their own constructor.
    let out = typed(
        "f = ghost function (a: Natural, b: Natural) -> Natural {\n\
         \x20   g: function (u: Natural) -> Is(a + b) = match a + b {\n\
         \x20       .Zero { function (u) { .IsSucc(k = .Zero) } }\n\
         \x20       .Successor(j) { function (u) { .IsZero } }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
    let out = typed(
        "f = ghost function (a: Natural, b: Natural) -> Natural {\n\
         \x20   g: (k: Natural, p: Is(a + b)) = match a + b {\n\
         \x20       .Zero { (.Zero, .IsSucc(k = .Zero)) }\n\
         \x20       .Successor(j) { (.Zero, .IsZero) }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn a_mismatch_in_a_branch_prints_the_scrutinee_it_refined() {
    let out = typed(
        "f = ghost function (a: Natural, b: Natural) -> Is(a + b) {\n\
         \x20   match a + b {\n\
         \x20       .Zero { .IsSucc(k = .Zero) }\n\
         \x20       .Successor(k) { .IsSucc(k = k) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert!(
        out.message().contains("expected `Is(a + b)`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_mismatch_where_the_expected_type_keeps_the_scrutinee_says_so() {
    // `Equal(i, i)` with `i: Is(natural_sum(a, b))` does not check with `natural_sum(a, b)` read
    // as a constructor, so it keeps the scrutinee.
    let out = checked(
        "f = ghost function (a: Natural, b: Natural, i: Is(a + b) = _) -> i == i {\n\
         \x20   match a + b {\n\
         \x20       .Zero { a }\n\
         \x20       .Successor(k) { .Reflexivity }\n\
         \x20   }\n\
         };\n",
    );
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
    for text in [
        "x = Color.Red;\n",
        "y: Color = Color.Red;\n",
        "w = Option.Some(value = Color.Red);\n",
        "v: Option(Color) = Option.Some(value = .Red);\n",
        "u: Option(Color) = Option.None;\n",
    ] {
        let out = typed(text);
        assert!(out.codes().is_empty(), "{text}: {:?}", out.errors);
    }
    // The constructor comes with its type: a field of the wrong type is the
    // ordinary mismatch.
    let out = typed("x: Option(Natural) = Option.Some(value = Color.Red);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    let out = typed("x = Color.Rde;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(out.message().contains("`.Red`"), "{}", out.message());
}

#[test]
fn the_full_name_a_missing_type_asks_for_is_one_that_works() {
    let out = typed("x = .Pear;\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
    assert!(out.message().contains("`Fruit.Pear`"), "{}", out.message());
    let out = typed("x = Fruit.Pear;\n");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

/// A type of another module that the file does not bind is named by its
/// whole path, as a program writes it from the root (`lang.md` 2.9).
#[test]
fn a_type_of_another_module_is_named_by_its_module() {
    let shade = [(
        "lib/shade.lus",
        "public Shade = free type { public Dark, public Light };\n",
    )];
    let out = checked_with("x: std.shade.Shade = .Drak;\n", &shade);
    assert_eq!(out.codes(), vec!["LUS2024"], "{:?}", out.messages());
    assert!(
        out.only().message.contains("`std.shade.Shade`"),
        "{}",
        out.only().message
    );
    // The file reads the module, so its types are in the run.
    let out = checked_with("x: std.shade.Shade = .Dark;\ny = .Dark;\n", &shade);
    assert_eq!(out.codes(), vec!["LUS2025"], "{:?}", out.messages());
    assert!(
        out.only().message.contains("`std.shade.Shade.Dark`"),
        "{}",
        out.only().message
    );
    let out = checked_with("y = std.shade.Shade.Dark;\n", &shade);
    assert_eq!(out.codes(), Vec::<String>::new(), "{:?}", out.messages());
    let out = checked_with(
        "f = function (s: std.shade.Shade) -> Natural {\n\
         \x20   match s {\n\
         \x20       .Lihgt { .Zero }\n\
         \x20       _ { .Zero }\n\
         \x20   }\n\
         };\n",
        &shade,
    );
    assert_eq!(out.codes(), vec!["LUS2024"], "{:?}", out.messages());
    assert!(
        out.only().message.contains("`shade.Shade`"),
        "{}",
        out.only().message
    );
}

#[test]
fn an_unused_name_of_as_is_no_use_of_the_fields() {
    let text = "external drop_heap: function (h: Heap);\n\
                f = function (o: Option(Heap)) -> Option(Heap) {\n\
                \x20   match o {\n\
                \x20       .None { .None }\n\
                \x20       .Some(value) as whole { drop_heap(h = value); .None }\n\
                \x20   }\n\
                };\n";
    let out = checked(text);
    assert_eq!(
        all_codes(&out),
        Vec::<String>::new(),
        "{:?} {:?}",
        out.messages(),
        out.passes
    );
    // Used alone, the name is one use of every field.
    let out = checked(
        "f = function (o: Option(Heap)) -> Option(Heap) {\n\
         \x20   match o {\n\
         \x20       .None { .None }\n\
         \x20       .Some(value) as whole { whole }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = checked(
        "f = function (o: Option(Heap)) -> Option(Heap) {\n\
         \x20   match o {\n\
         \x20       .None { .None }\n\
         \x20       .Some(value) as whole {\n\
         \x20           match whole {\n\
         \x20               .None { .None }\n\
         \x20               .Some(value = v) { .Some(value = v) }\n\
         \x20           }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = checked(
        "external drop_heap: function (h: Heap);\n\
         f = function (o: Option(Heap)) -> Option(Heap) {\n\
         \x20   match o {\n\
         \x20       .None { .None }\n\
         \x20       .Some(value) as whole { drop_heap(h = value); whole }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(all_codes(&out), vec!["LUS4001"], "{:?}", out.passes);
    let passes = &out.passes;
    assert_eq!(elab_lib::field(&passes[0], "path"), vec!["value"]);
}

/// A path on the name of `as` is the field of the value it names: the
/// variable the pattern bound for it, or the path on the scrutinee for a
/// field the pattern left out (`lang.md` 2.6).
#[test]
fn a_path_on_the_name_of_as_is_the_field_of_its_value() {
    let out = checked(
        "f = function (p: Pair) -> Heap {\n\
         \x20   .Pair(n = m) as whole = p;\n\
         \x20   whole.h\n\
         };\n\
         g = function (p: Pair) -> Heap {\n\
         \x20   match p {\n\
         \x20       .Pair(h = k) as whole { whole.h }\n\
         \x20   }\n\
         };\n",
    );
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
    let out = checked(
        "f = function (p: Pair) -> Heap {\n\
         \x20   .Pair(n = m) = p;\n\
         \x20   p.h\n\
         };\n",
    );
    assert_eq!(
        all_codes(&out),
        Vec::<String>::new(),
        "{:?} {:?}",
        out.messages(),
        out.passes
    );
    // Left in the value and never used, it is lost: the error names its path.
    let out = checked(
        "external make: function () -> Heap;\n\
         f = function (p: Pair) -> Heap {\n\
         \x20   .Pair(n = m) = p;\n\
         \x20   make()\n\
         };\n",
    );
    assert_eq!(all_codes(&out), vec!["LUS4001"], "{:?}", out.passes);
    assert_eq!(elab_lib::field(&out.passes[0], "path"), vec!["p.h"]);
}

#[test]
fn a_field_left_out_of_a_pattern_on_a_call_is_an_error_at_the_binding() {
    let text = "external make: function () -> Heap;\n\
                external pair: function () -> Pair;\n\
                f = function () -> Heap {\n\
                \x20   .Pair(n = m) = pair();\n\
                \x20   make()\n\
                };\n";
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
    let maybe = "Maybe = free type (P: ghost Type) { Yes(proof: P), No };\n";
    let branches = |yes: &str| {
        format!(
            "{maybe}f = function (P: ghost Type = _, m: Maybe(P)) -> Natural {{\n\
             \x20   match m {{\n\
             \x20       {yes} {{ .Zero }}\n\
             \x20       .No {{ .Zero }}\n\
             \x20   }}\n\
             }};\n"
        )
    };
    let out = typed(&branches(".Yes(proof = p)"));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&branches(".Yes"));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&branches(".Yes(proof)"));
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(
        out.message().contains("write `proof = proof`"),
        "{}",
        out.message()
    );
    let out = typed(&branches(".Yes(p)"));
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(out.message().contains("missing"), "{}", out.message());
}

#[test]
fn a_defaulted_field_of_an_erased_value_is_positional_too() {
    let text = |pattern: &str| {
        format!(
            "D = ghost type {{ D(a: Natural, b: Natural = .Zero) }};\n\
             f = ghost function (d: D) -> Natural {{\n\
             \x20   {pattern} = d;\n\
             \x20   .Zero\n\
             }};\n"
        )
    };
    for pattern in [".D(x, y)", ".D(x, b = y)", ".D(x)"] {
        let out = typed(&text(pattern));
        assert!(out.codes().is_empty(), "{pattern}: {:?}", out.errors);
    }
    let out = typed(&text(".D(x, y, z)"));
    assert_eq!(out.codes(), vec!["LUS2008"]);
    let out = typed(&text(".D(b = y, x)"));
    assert_eq!(out.codes(), vec!["LUS2020"]);
}

#[test]
fn a_name_bound_twice_in_one_pattern_is_an_error() {
    let out = typed(
        "f = function (p: Pair) -> Heap {\n\
         \x20   .Pair(h = x, n = x) = p;\n\
         \x20   x\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS1007"]);
    assert!(out.message().contains("`x`"), "{}", out.message());
    // `as` and a nested pattern are part of the one pattern.
    let out = on_option(".None { .Zero }\n.Some(value = y) as y { .Zero }");
    assert_eq!(out.codes(), vec!["LUS1007"]);
}

#[test]
fn a_branch_covered_by_one_with_as_is_named_once() {
    let out = typed(
        "f = function (o: Option(Option(Natural))) -> Natural {\n\
         \x20   match o {\n\
         \x20       .None { .Zero }\n\
         \x20       .Some as b { .Zero }\n\
         \x20       .Some(value = .None) { .Zero }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert!(
        out.message().contains("`.Some as b` already covers it"),
        "{}",
        out.message()
    );
}
