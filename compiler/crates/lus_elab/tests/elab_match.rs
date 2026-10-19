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

mod elab_lib;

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

/// The same, and then `name(args)` evaluated to its normal form, so that a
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

/// `name(args)` in what the run built, evaluated whole and written out. It is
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
        "f = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .Zero { n }\n\
         \x20       .Succ(p) { p }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (n: Nat) { match n as _ return Nat { Zero with (_: 0 Eq(Nat, n, Zero)) => n, Succ(p) with (_: 0 Eq(Nat, n, Succ(p))) => p, }; }"
    );
}

#[test]
fn the_branches_of_the_term_are_in_declaration_order() {
    // The source writes `.Succ` first; the core term has `.Zero` first,
    // because that is the order the type declares them in (lang.md 2.4).
    let out = main(
        "f = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .Succ(p) { p }\n\
         \x20       .Zero { n }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (n: Nat) { match n as _ return Nat { Zero with (_: 0 Eq(Nat, n, Zero)) => n, Succ(p) with (_: 0 Eq(Nat, n, Succ(p))) => p, }; }"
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
        "function (c: Color) { match c as _ return Color { Red with (_: 0 Eq(Color, c, Red)) => c, _ => { rest: Color = c; rest; }, }; }"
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
        "function (c: Color) { match c as _ return Color { Red with (_: 0 Eq(Color, c, Red)) => Green, _ => c, }; }"
    );
}

#[test]
fn a_catch_all_alone_covers_every_constructor() {
    let out = main(
        "f = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       rest { rest }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("_ => { rest: Nat = n; rest; }"), "{body}");
}

#[test]
fn a_scrutinee_that_is_a_call_is_bound_by_a_binding_first() {
    // The `Match` of the core is always on a path (lang.md 2.6).
    let out = main(
        "f = function (a: Nat, b: Nat) -> Nat {\n\
         \x20   match add(a, b) {\n\
         \x20       .Zero { a }\n\
         \x20       .Succ(p) { p }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("{ add(a, b): Nat = add(a, b); match add(a, b) as _ return Nat {"),
        "{body}"
    );
}

// ---- what the branches have to be -------------------------------------------

#[test]
fn a_second_branch_for_one_constructor_is_unreachable() {
    let source = "f = function (n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       .Zero { n }\n\
                  \x20       .Succ(p) { p }\n\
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
    let source = "f = function (n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       .Zero { n }\n\
                  \x20       .Succ(p) { p }\n\
                  \x20       rest { n }\n\
                  \x20   }\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.line(source), 5);
}

#[test]
fn a_constructor_that_fits_and_has_no_branch_is_an_error() {
    let source = "f = function (n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       .Zero { n }\n\
                  \x20   }\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["Succ"]);
    assert_eq!(out.line(source), 2, "the marker is on the `match`");
}

#[test]
fn a_pattern_with_fields_whose_name_is_no_constructor_is_unknown() {
    let out = main(
        "f = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .Zero { n }\n\
         \x20       .Soem(p) { n }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.only().message.contains("`.Zero`, `.Succ`"),
        "{}",
        out.only().message
    );
}

#[test]
fn too_few_fields_in_a_pattern_is_an_error() {
    // `Nat` is erased, so `pred` is positional and has to be written
    // (lang.md 2.6).
    let out = main(
        "f = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .Zero { n }\n\
         \x20       .Succ { n }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["pred"]);
}

// ---- the type of the scrutinee ----------------------------------------------

#[test]
fn a_match_on_a_function_type_has_nothing_to_look_at() {
    let source = "f = function (g: function (x: Nat) -> Nat) -> Nat {\n\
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
        "f = function (c: Copy(Nat)) -> Nat {\n\
         \x20   match c {\n\
         \x20       _ { .Zero }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("declared"), vec!["extern"]);
    assert_eq!(out.field("type"), vec!["Copy(Nat)"]);
}

#[test]
fn a_match_on_an_extern_type_has_nothing_to_look_at() {
    let out = main(
        "f = function (x: u64) -> Nat {\n\
         \x20   match x {\n\
         \x20       _ { .Zero }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("declared"), vec!["extern"]);
}

// ---- indices ----------------------------------------------------------------

#[test]
fn a_branch_the_indices_rule_out_is_unreachable() {
    // `.LeRefl: Le(m, m)`, so for `Le(up(n), .Zero)` its index would make
    // `.Succ(n)` equal to `.Zero`, and two constructors never unify.
    let source = "f = function (n: Nat, p: Le(up(n), .Zero)) -> Nat {\n\
                  \x20   match p {\n\
                  \x20       .LeRefl { n }\n\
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
    // Neither `.LeRefl` nor `.LeStep` can fit `Le(up(n), .Zero)`, so the `match`
    // has no branch and control never gets past it.
    let out = main(
        "f = function (n: Nat, p: Le(up(n), .Zero)) -> Nat {\n\
         \x20   match p { }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match p as _ return Nat { }"), "{body}");
}

/// A closed number counts as `.Zero` or `.Succ` of the number before it
/// (`lang.md` 2.6), so `0` rules out both constructors of `Le` as `.Zero`
/// does above.
#[test]
fn a_closed_number_in_an_index_counts_as_a_constructor() {
    let out = main(
        "f = function (n: Nat, p: Le(up(n), 0)) -> Nat {\n\
         \x20   match p { }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_match_on_a_type_with_no_constructors_needs_no_branch() {
    let out = main(
        "f = function (e: Empty) -> Nat {\n\
         \x20   match e { }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_index_that_is_a_stuck_call_keeps_its_branch() {
    // `add` is recursive, so `add(a, b)` against `0` stops the unification
    // of `.LeRefl`: the branch is required, with the equation as its
    // hypothesis (lang.md 2.6).
    let text = "f = function (a: Nat, b: Nat, p: Le(0, add(a, b))) -> Nat {\n\
                \x20   match p {\n";
    let out = main(&format!(
        "{text}        .LeRefl {{ a }}\n        .LeStep(rest) {{ a }}\n    }}\n}};\n"
    ));
    assert_eq!(out.codes(), Vec::<String>::new());
    let source = format!("{text}        .LeStep(rest) {{ a }}\n    }}\n}};\n");
    let out = main(&source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["LeRefl"]);
    assert_eq!(out.line(&source), 2, "the marker is on the `match`");
}

#[test]
fn a_vector_of_succ_needs_no_nil_branch() {
    let out = main(
        "f = function (T: Type, n: Nat, v: Vec(T, up(n))) -> Nat {\n\
         \x20   match v {\n\
         \x20       .Cons(head, tail) { n }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_nil_branch_on_a_vector_of_succ_is_unreachable() {
    let source = "f = function (T: Type, n: Nat, v: Vec(T, up(n))) -> Nat {\n\
                  \x20   match v {\n\
                  \x20       .Nil { n }\n\
                  \x20       .Cons(head, tail) { n }\n\
                  \x20   }\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.field("indices"), vec!["0", "up(n)"]);
    assert_eq!(out.line(source), 3);
}

#[test]
fn a_branch_body_uses_what_the_branch_learnt_about_an_index() {
    // Inside the `.Cons` branch the length `n` is `.Succ(k)`, so
    // `rebuild(head, tail): Vec(T, up(k))` fits `Vec(T, n)`.
    let out = main(
        "f = function (T: Type, n: Nat, v: Vec(T, n)) -> Vec(T, n) {\n\
         \x20   match v {\n\
         \x20       .Nil { v }\n\
         \x20       .Cons(head, tail) { rebuild(head, tail) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_branch_body_of_the_length_before_the_refinement_does_not_fit() {
    // The same branch with `tail: Vec(T, k)`, which is one shorter than
    // what `n` was refined to.
    let out = main(
        "f = function (T: Type, n: Nat, v: Vec(T, n)) -> Vec(T, n) {\n\
         \x20   match v {\n\
         \x20       .Nil { v }\n\
         \x20       .Cons(head, tail) { tail }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn matching_refl_rewrites_the_goal() {
    // The body has type `Eq(a, a)`, which only fits `Eq(a, b)` once the
    // branch has taught the checker that `b` is `a`.
    let out = main(
        "f = function (a: Nat, b: Nat, e: Eq(a, b)) -> Eq(a, b) {\n\
         \x20   match e {\n\
         \x20       .Refl { same(x = a) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn without_the_refinement_the_same_body_does_not_fit() {
    // `same(x = a): Eq(a, a)` where `Eq(a, b)` is asked for and no branch
    // taught anything.
    let out = main(
        "f = function (a: Nat, b: Nat) -> Eq(a, b) {\n\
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
        "f = function (n: Nat) -> Nat {\n\
         \x20   m = match n {\n\
         \x20       .Zero { n }\n\
         \x20       .Succ(p) { p }\n\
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
        "f = function (m: Nat, n: Nat, p: Le(m, n)) -> Nat {\n\
         \x20   match p {\n\
         \x20       .LeRefl { m }\n\
         \x20       .LeStep(rest, k = j) { j }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("LeStep(rest, j: j) with (_: 0 Eq(Le(m, n), p, LeStep(m, j, rest))) => j"),
        "{body}"
    );
}

#[test]
fn an_implicit_field_left_out_is_still_bound() {
    let out = main(
        "f = function (m: Nat, n: Nat, p: Le(m, n)) -> Nat {\n\
         \x20   match p {\n\
         \x20       .LeRefl { m }\n\
         \x20       .LeStep(rest) { m }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains(
            "LeStep(rest, p.k: p.k) with (_: 0 Eq(Le(m, n), p, LeStep(m, p.k, rest))) => m"
        ),
        "{body}"
    );
}

#[test]
fn a_field_by_a_name_that_is_no_field_is_an_error() {
    let out = main(
        "f = function (m: Nat, n: Nat, p: Le(m, n)) -> Nat {\n\
         \x20   match p {\n\
         \x20       .LeRefl { m }\n\
         \x20       .LeStep(rest, j = j) { m }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("fields"), vec!["k", "rest"]);
}

#[test]
fn a_nested_pattern_is_a_match_around_the_branch_body() {
    // `Eq` has one constructor and it fits, so the nested binding is the only
    // case and needs no `else`.
    let out = main(
        "f = function (a: Nat, b: Nat, o: Option(Eq(a, b))) -> Nat {\n\
         \x20   match o {\n\
         \x20       .None { a }\n\
         \x20       .Some(value = .Refl) { a }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains(concat!(
            "Some(_) with (_'1: 0 Eq(Option(Eq(Nat, a, b)), o, Some(Eq(Nat, a, b), _))) => ",
            "match _ as _'2 return Nat { Refl with (_'2: 0 Eq(Eq(Nat, a, b), _, Refl(Nat, a))) => a, }"
        )),
        "{body}"
    );
}

#[test]
fn a_nested_pattern_that_leaves_a_case_open_names_it() {
    // A nested match is a binding with no `else`, so exactly one constructor
    // of the field's type may fit (lang.md 2.7).
    let out = main(
        "f = function (o: Option(Nat)) -> Nat {\n\
         \x20   match o {\n\
         \x20       .None { 0 }\n\
         \x20       .Some(value = .Succ(.Succ(k))) { k }\n\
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
        "f = function (a: Nat, b: Nat, e: Eq(a, b)) -> Eq(a, b) {\n\
         \x20   .Refl = e;\n\
         \x20   same(x = a)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match e as _ return Eq(Nat, a, b) { Refl with (_: 0 Eq(Eq(Nat, a, b), e, Refl(Nat, a))) => same(Nat, a), }"),
        "{body}"
    );
}

#[test]
fn a_binding_that_is_not_the_only_case_names_the_others() {
    let source = "f = function (n: Nat) -> Nat {\n\
                  \x20   .Succ(p) = n;\n\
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
        "f = function (n: Nat) -> Nat {\n\
         \x20   .Succ(p) = n else {\n\
         \x20       .Zero { 0 }\n\
         \x20   };\n\
         \x20   p\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match n as _ return Nat { Zero with (_: 0 Eq(Nat, n, Zero)) => 0, Succ(p) with (_: 0 Eq(Nat, n, Succ(p))) => p, }"),
        "{body}"
    );
}

#[test]
fn a_binding_whose_index_is_a_stuck_call_is_the_only_case() {
    // `0` against `add(a, b)` stops the unification, so `.Refl` has a branch
    // and it is the only one (lang.md 2.6 and 2.7).
    let out = main(
        "f = function (a: Nat, b: Nat, e: Eq(0, add(a, b))) -> Nat {\n\
         \x20   .Refl = e;\n\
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
        "f = function (T: Type, n: Nat, v: Vec(T, n)) -> Nat {\n\
         \x20   m = match v {\n\
         \x20       .Nil { n }\n\
         \x20       .Cons(head, tail) { n }\n\
         \x20   };\n\
         \x20   m\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_metavariable_made_inside_a_branch_is_solved_there() {
    // `rebuild` leaves two implicit arguments, both made inside the branch
    // and both a function of its fields.
    let out = main(
        "f = function (T: Type, n: Nat, v: Vec(T, n)) -> Vec(T, n) {\n\
         \x20   match v {\n\
         \x20       .Nil { v }\n\
         \x20       .Cons(head, tail) { rebuild(head, tail) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_equation_postponed_inside_a_branch_is_solved_after_it() {
    // `add(?l, ?r) = add(a, b)` is a call that does not reduce on either
    // side, so it waits; the pinned step of `lang.md` 2.3 settles it at the
    // end of the definition, long after the branch was left.
    let out = main(
        "f = function (a: Nat, b: Nat, n: Nat, e: Eq(add(a, b), add(a, b))) -> Nat {\n\
         \x20   match n {\n\
         \x20       .Zero { a }\n\
         \x20       .Succ(p) { told(_, _, e) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- tuples and a type written in the file ----------------------------------

/// A `match` on a tuple follows the tuple pattern rules (`lang.md` 2.6 and
/// 2.13). A tuple of `Nat` is erased, so its fields are positional.
#[test]
fn a_match_on_a_tuple_binds_every_field() {
    let out = main(
        "f = function (p: (a: Nat, b: Nat)) -> Nat {\n\
         \x20   match p {\n\
         \x20       (a, b) { a }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match p as _ return Nat { (a, b) with (_: 0 Eq((a'1: Nat, b'1: Nat), p, (a, b))) => a, }"),
        "{body}"
    );
}

/// The same through a binding, which is what
/// `(got = found, same = found_eq) = vec.get(..);` is (`lang.md` 2.7).
#[test]
fn a_tuple_binding_takes_every_field() {
    let out = main(
        "f = function (p: (a: Nat, b: Nat)) -> Nat {\n\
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
        body.contains("match u as _ return Heap { (g, u.left) with (_: 0 Eq((got: Heap, left: Heap), u, (g, u.left))) => g, }"),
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
         g = function (b: Bit) -> Nat {\n\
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
/// case. They hold `Nat`, so they are erased and their fields positional.
const NESTED: &str = "\
Two = type { Two(x: Nat, y: Nat) };
Four = type { Four(l: Two, r: Two) };
Six = type { Six(l: Two, m: Two, r: Two) };
Deep = type { Deep(l: Four, r: Two) };
";

#[test]
fn two_nested_fields_in_one_pattern_read_their_own_variables() {
    let out = evaluating(
        &format!(
            "{NESTED}\
             g = function (a: Nat, b: Nat, c: Nat, d: Nat) -> Nat {{\n\
             \x20   f: Four = .Four(.Two(a, b), .Two(c, d));\n\
             \x20   match f {{\n\
             \x20       .Four(.Two(q, r), .Two(s, t)) {{ s }}\n\
             \x20   }}\n\
             }};\n"
        ),
        "g",
        &[1, 2, 3, 4],
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // `s` is the third number. Reading the second nested match at the depth
    // the first one left gave `r`, or a term that could not be evaluated.
    assert_eq!(out.value, Some("3".to_string()));
}

#[test]
fn each_of_three_nested_fields_reads_its_own_variable() {
    for (want, body) in [("1", "q"), ("3", "s"), ("6", "w")] {
        let out = evaluating(
            &format!(
                "{NESTED}\
                 g = function (a: Nat, b: Nat, c: Nat, d: Nat, e: Nat, f: Nat) -> Nat {{\n\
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
             g = function (a: Nat, b: Nat, c: Nat, d: Nat, e: Nat, f: Nat) -> Nat {{\n\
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
        "g = function (a: Nat, b: Nat, c: Nat, d: Nat) -> Nat {\n\
         \x20   p: (l: (x: Nat, y: Nat), r: (x: Nat, y: Nat)) = ((a, b), (c, d));\n\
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
    let source = "f = function (n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       .Zero { n }\n\
                  \x20       .Succ(p) { p }\n\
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
    // No constructor of `Le(up(n), .Zero)` fits, so the catch-all can never be
    // taken and there is no earlier branch to point at.
    let source = "f = function (n: Nat, p: Le(up(n), .Zero)) -> Nat {\n\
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
        "three: Nat = 3;\n\
         f = function () -> Nat {\n\
         \x20   match three {\n\
         \x20       .Zero { 0 }\n\
         \x20       .Succ(p) { p }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match three as _ return Nat {"), "{body}");
    assert!(!body.contains("_: Nat = three;"), "{body}");
}

// ---- an unknown among the indices -------------------------------------------

#[test]
fn an_index_the_checker_has_not_worked_out_is_cannot_infer() {
    // The length of the vector is a hole of the body, which nothing fills,
    // so index unification meets an unknown. What cannot be decided is the
    // unknown, not the constructor (lang.md 2.6). In the type of a parameter
    // `_` would be a binder with no name, and no unknown (lang.md 2.3).
    let source = "extern some: function (T: Type, n: Nat) -> Vec(T, n);\n\
                  f = function (T: Type) -> Nat {\n\
                  \x20   v: Vec(T, _) = some();\n\
                  \x20   match v {\n\
                  \x20       .Nil { 0 }\n\
                  \x20       .Cons(head, tail) { 1 }\n\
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

/// The prelude of every test, in the grammar of `lang.md` 2.4: `Nat`, `Le`,
/// `Is`, `Eq` and `Vec` of `Nat` are of class `0`, `Option` and `Pair` hold
/// runtime values. `up` is `.Succ` behind a name, so an index written with it
/// still unifies with a constructor; `add` is recursive, so a call of it on
/// variables is stuck.
const TYPES: &str = "\
pub Nat = type { pub Zero, pub Succ(pred: Self) };
pub Le = type (m: Nat, n: Nat) {
    pub LeRefl: Self(m, m),
    pub LeStep(k: Nat, rest: Self(m, k)): Self(m, .Succ(k)),
};
pub Is = type (n: Nat) { pub IsZero: Self(.Zero), pub IsSucc(k: Nat): Self(.Succ(k)) };
pub Option = type (T: Type) { pub None, pub Some(value: T) };
pub Color = * type { pub Red, pub Green, pub Blue };
pub Fruit = * type { pub Red, pub Pear };
pub extern Heap: 1 Type;
pub Pair = type { pub Pair(h: Heap, n: Nat, g: 0 Heap) };
pub add = function (a: Nat, b: Nat) -> Nat {
    match a {
        .Zero { b }
        .Succ(a1) { .Succ(self(a1, b)) }
    }
};
pub Empty = type { };
pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };
pub Vec = type (T: Type, len: Nat) {
    pub Nil: Self(T, .Zero),
    pub Cons(k: Nat, head: T, tail: Self(T, k)): Self(T, .Succ(k)),
};
pub up = function (n: Nat) -> Nat { .Succ(n) };
pub same = function (T: Type, x: T) -> Eq(x, x) { .Refl };
pub extern rebuild: function (T: Type, k: Nat, head: T, tail: Vec(T, k)) -> Vec(T, up(k));
pub extern told: function (l: Nat, r: Nat, e: Eq(add(l, r), add(l, r))) -> Nat;
pub extern Copy: function (T: Type) -> 0 Type;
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

/// A function of one `Nat` whose body is a `match` on it with these
/// branches.
fn on_nat(branches: &str) -> Typed {
    typed(&format!(
        "f = function (n: Nat) -> Nat {{\n    match n {{\n{branches}\n    }}\n}};\n"
    ))
}

/// The same on an `Option(Nat)`.
fn on_option(branches: &str) -> Typed {
    typed(&format!(
        "f = function (o: Option(Nat)) -> Nat {{\n    match o {{\n{branches}\n    }}\n}};\n"
    ))
}

/// The same on a proof of `Le(m, n)`, in an erased function.
fn on_le(branches: &str) -> Typed {
    typed(&format!(
        "f = 0 function (m: Nat, n: Nat, le: Le(m, n)) -> Nat {{\n    match le {{\n{branches}\n    }}\n}};\n"
    ))
}

#[test]
fn the_types_of_this_section_elaborate() {
    let out = typed("x: Nat = .Zero;\n");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_constructor_in_a_pattern_is_looked_up_in_the_matched_type() {
    let out = on_nat(".Zero { .Zero }\n.Succ(p) { p }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_misspelled_constructor_lists_the_constructors_of_the_type() {
    let out = on_nat(".Zeor { .Zero }\n.Succ(p) { p }");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.message().contains("`.Zero`, `.Succ`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_bare_name_is_a_variable_and_never_a_constructor() {
    // `Zero` is a catch-all of both constructors, so the branch after it can
    // never be taken.
    let out = on_nat("Zero { .Zero }\n.Succ(p) { p }");
    assert_eq!(out.codes(), vec!["LUS2003"]);
    // In an expression a bare name is a local or a definition.
    let out = typed("x: Nat = Zero;\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

#[test]
fn a_constructor_where_another_type_is_expected_is_unknown_there() {
    let out = typed("x: Nat = .Red;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.message().contains("`.Zero`, `.Succ`"),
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
    let out = typed("x: (a: Nat, b: Nat) = .None;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(out.message().contains("tuple type"), "{}", out.message());
}

#[test]
fn a_catch_all_of_one_constructor_says_which_to_write() {
    let out = on_nat(".Zero { .Zero }\n_ { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2026"]);
    assert!(
        out.message()
            .contains("`_` covers only `.Succ`; write `.Succ(_)`"),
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
fn a_catch_all_of_two_constructors_is_allowed() {
    let out = typed(
        "f = function (c: Color) -> Nat {\n    match c {\n        .Red { .Zero }\n        _ { .Zero }\n    }\n};\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_wildcard_on_a_field_is_never_a_catch_all_of_one_constructor() {
    let out = on_nat(".Zero { .Zero }\n.Succ(_) { .Zero }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn as_names_the_whole_value_the_pattern_takes_apart() {
    // A use of the name is the value it names, written where the use stands.
    let out = on_nat(".Zero { .Zero }\n.Succ(p) as whole { whole }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    assert!(
        out.dump
            .contains("Succ(p) with (_: 0 Eq(Nat, n, Succ(p))) => Succ(p)"),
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
    let out = on_le(".LeRefl { .Zero }\n.LeStep(rest) { .Zero }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(".LeRefl { .Zero }\n.LeStep(rest, k = j) { j }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(".LeRefl { .Zero }\n.LeStep(k = j, rest) { j }");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    let out = on_le(".LeRefl { .Zero }\n.LeStep(rest = r) { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    let out = on_le(".LeRefl { .Zero }\n.LeStep { .Zero }");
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
    // abstraction of `add(a, b)` gives.
    let out = typed(
        "f = 0 function (a: Nat, b: Nat) -> Is(add(a, b)) {\n    match add(a, b) {\n        .Zero { .IsZero }\n        .Succ(k) { .IsSucc(k = k) }\n    }\n};\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn an_index_no_rule_settles_leaves_the_branch_required() {
    // `add(a, b)` against `.Zero` and `.Succ(k)` is open: both branches are
    // needed.
    let text = "f = 0 function (a: Nat, b: Nat, i: Is(add(a, b))) -> Nat {\n    match i {\n";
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
    let prelude = format!("{TYPES}pub Unit = * type {{ pub Unit }};\n");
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
        "R = 0 type { pub R(len: Nat) };\n\
         f = 0 function (v: R) -> Is(v.len) {\n\
         \x20   match v.len {\n\
         \x20       .Zero { .IsZero }\n\
         \x20       .Succ(k) { .IsSucc(k = k) }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_name_bound_to_a_value_is_refined_in_the_expected_type() {
    let out = typed(
        "f = 0 function (a: Nat, b: Nat) -> Nat {\n\
         \x20   x = add(a, b);\n\
         \x20   p: Is(x) = match x {\n\
         \x20       .Zero { .IsZero }\n\
         \x20       .Succ(k) { .IsSucc(k = k) }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // Refined, the branch is checked against its constructor.
    let out = typed(
        "f = 0 function (a: Nat, b: Nat) -> Nat {\n\
         \x20   x = add(a, b);\n\
         \x20   p: Is(x) = match x {\n\
         \x20       .Zero { .IsSucc(k = .Zero) }\n\
         \x20       .Succ(k) { .IsSucc(k = k) }\n\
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
        "f = 0 function (a: Nat, b: Nat) -> (k: Nat, p: Is(add(a, b))) {\n\
         \x20   match add(a, b) {\n\
         \x20       .Zero { (.Zero, .IsZero) }\n\
         \x20       .Succ(j) { (.Zero, .IsSucc(k = j)) }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(
        "f = 0 function (a: Nat, b: Nat) -> Nat {\n\
         \x20   g: function (u: Nat) -> Is(add(a, b)) = match add(a, b) {\n\
         \x20       .Zero { function (u) { .IsZero } }\n\
         \x20       .Succ(j) { function (u) { .IsSucc(k = j) } }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // The branches are still checked against their own constructor.
    let out = typed(
        "f = 0 function (a: Nat, b: Nat) -> Nat {\n\
         \x20   g: function (u: Nat) -> Is(add(a, b)) = match add(a, b) {\n\
         \x20       .Zero { function (u) { .IsSucc(k = .Zero) } }\n\
         \x20       .Succ(j) { function (u) { .IsZero } }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
    let out = typed(
        "f = 0 function (a: Nat, b: Nat) -> Nat {\n\
         \x20   g: (k: Nat, p: Is(add(a, b))) = match add(a, b) {\n\
         \x20       .Zero { (.Zero, .IsSucc(k = .Zero)) }\n\
         \x20       .Succ(j) { (.Zero, .IsZero) }\n\
         \x20   };\n\
         \x20   .Zero\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn a_mismatch_in_a_branch_prints_the_scrutinee_it_refined() {
    let out = typed(
        "f = 0 function (a: Nat, b: Nat) -> Is(add(a, b)) {\n\
         \x20   match add(a, b) {\n\
         \x20       .Zero { .IsSucc(k = .Zero) }\n\
         \x20       .Succ(k) { .IsSucc(k = k) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert!(
        out.message().contains("expected `Is(add(a, b))`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_mismatch_where_the_expected_type_keeps_the_scrutinee_says_so() {
    // `Eq(i, i)` with `i: Is(add(a, b))` does not check with `add(a, b)` read
    // as a constructor, so it keeps the scrutinee.
    let out = checked(
        "f = 0 function (a: Nat, b: Nat, i: Is(add(a, b))) -> Eq(i, i) {\n\
         \x20   match add(a, b) {\n\
         \x20       .Zero { a }\n\
         \x20       .Succ(k) { .Refl }\n\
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
    let out = typed("x: Option(Nat) = Option.Some(value = Color.Red);\n");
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

/// A type of another module is named by its module, and a program writes it
/// by its path from the root (`lang.md` 2.9).
#[test]
fn a_type_of_another_module_is_named_by_its_module() {
    let shade = [(
        "lib/shade.lus",
        "pub Shade = * type { pub Dark, pub Light };\n",
    )];
    let out = checked_with("x: std.shade.Shade = .Drak;\n", &shade);
    assert_eq!(out.codes(), vec!["LUS2024"], "{:?}", out.messages());
    assert!(
        out.only().message.contains("`shade.Shade`"),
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
        "f = function (s: std.shade.Shade) -> Nat {\n\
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
    let text = "extern drop_heap: function (h: Heap);\n\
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
        "extern drop_heap: function (h: Heap);\n\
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
        "extern make: function () -> Heap;\n\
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
    let text = "extern make: function () -> Heap;\n\
                extern pair: function () -> Pair;\n\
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

/// `Maybe` is `*` and its one field is erased: a pattern on it names the
/// field, as a call does (`lang.md` 2.3 and 2.6).
#[test]
fn a_pattern_follows_the_class_of_the_type_it_takes_apart() {
    let maybe = "Maybe = * type (P: 0 Type) { Yes(proof: P), No };\n";
    let branches = |yes: &str| {
        format!(
            "{maybe}f = function (P: 0 Type, m: Maybe(P)) -> Nat {{\n\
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
            "D = 0 type {{ D(a: Nat, b: Nat = .Zero) }};\n\
             f = 0 function (d: D) -> Nat {{\n\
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
        "f = function (o: Option(Option(Nat))) -> Nat {\n\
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
