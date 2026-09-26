//! Tests of `type` definitions and the constructors they bring (lang.md 2.4).
//!
//! A test of this file writes its own `prelude`, with the types written as the
//! source writes them, and reads back the text of `dump.rs` and the
//! diagnostics. The helper of `elab_lib` builds the session; the run itself is
//! started here, because `elab_lib::files` puts an inductive `Nat` and `Unit`
//! behind the items of those names before the run, which is needed while a
//! prelude that defines them cannot take.
//!
//! The section for source-dependent forms at the end holds tests for forms that
//! need `match`, a tuple, a lambda or a path.

mod elab_lib;

use std::path::PathBuf;

use lus_core::ids::TypeConId;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::{dump, top};

/// True when the source of a test may say `match`, tuples, lambdas and paths.
/// The tests below it pin rules of this module that cannot run without them.
const ALL_SOURCE_FORMS_ARE_READ: bool = true;

/// The prelude most tests of this file read: the types of the library that
/// the library has to build, written as `prelude.lus` writes them.
const PRELUDE: &str = "\
pub Unit = type Unit {
    pub unit;
};

pub Empty = type Empty { };

pub Nat = type Nat {
    pub zero;
    pub succ(* pred: Nat);
};

pub Eq = type Eq(T: Type, left: T, right: T) {
    pub refl: Eq(T, left, left);
};

pub Le = type Le(m: Nat, n: Nat) {
    pub le_refl: Le(m, m);
    pub le_step(k: Nat, * rest: Le(m, k)): Le(m, succ(k));
};

pub Option = type Option(T: Type) {
    pub none;
    pub some(* value: T);
};

pub List = type List(T: Type) {
    pub nil;
    pub cons(* head: T, * tail: List(T));
};

pub Vec = type Vec(T: Type, n: Nat) {
    pub vnil: Vec(T, zero);
    pub vcons(k: Nat, * head: T, * tail: Vec(T, k)): Vec(T, succ(k));
};

pub axiom add: function (* a: Nat, * b: Nat) -> Nat;
";

/// What one run left: the errors, the dump of `main.lus`, and what the
/// signature holds about each type former.
struct Out {
    /// The errors, in the order the run reports them.
    diagnostics: Vec<Diagnostic>,
    /// What `lus dump core` writes for `main.lus`.
    dump: String,
    /// The same for `prelude.lus`.
    prelude: String,
    /// Each type former of the run: its name, how many parameters it kept and
    /// how many indices it has.
    types: Vec<(String, u32, u32)>,
    /// The definitions that were not checked, each with the reason.
    not_checked: Vec<(String, String)>,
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
            self.codes()
        );
        match self.diagnostics.first() {
            Some(diagnostic) => diagnostic,
            // The assertion above is what fails first.
            None => unreachable!(),
        }
    }

    /// One data field of the only error, as text.
    fn field(&self, key: &str) -> Vec<String> {
        elab_lib::field(self.only(), key)
    }

    /// What is known about one type former, by name.
    fn type_of(&self, name: &str) -> Option<(u32, u32)> {
        self.types
            .iter()
            .find(|(found, _, _)| found == name)
            .map(|(_, params, indices)| (*params, *indices))
    }
}

/// `main.lus` with the prelude of this file.
fn main(text: &str) -> Out {
    run(&[("lib/prelude.lus", PRELUDE), ("main.lus", text)])
}

/// A run over files of the caller's own, with no type put in the context
/// before it: everything this file tests, the source writes.
fn run(files: &[(&str, &str)]) -> Out {
    let session = elab_lib::session(files);
    let phase_one: Vec<(String, String)> = session
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut elaborated = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut elaborated, module),
        None => String::new(),
    };
    let prelude = match session.module_by_name("prelude") {
        Some(module) => dump::print_module(&mut elaborated, module),
        None => String::new(),
    };
    let count = elaborated.ctx().cx().signature().type_con_count();
    let mut types = Vec::new();
    for index in 0..count {
        let id = TypeConId::new(index);
        let Some(decl) = elaborated.ctx().cx().signature().type_con(id) else {
            continue;
        };
        let name = elaborated.ctx().text_of(decl.name);
        let params = elaborated.ctx().cx().store().telescope_len(decl.params);
        let indices = elaborated.ctx().cx().store().telescope_len(decl.indices);
        types.push((name, params, indices));
    }
    let not_checked = elaborated
        .not_checked()
        .iter()
        .map(|entry| (entry.name.clone(), entry.because.clone()))
        .collect();
    Out {
        diagnostics: elaborated.diagnostics().to_vec(),
        dump,
        prelude,
        types,
        not_checked,
    }
}

// ---- the types of the library ----------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_type_with_one_constructor_and_no_field_is_a_type_former() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        ("main.lus", "pub Unit = type Unit { unit; };\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "Unit : Type\nUnit = Unit\n");
    assert_eq!(out.type_of("Unit"), Some((0, 0)));
}

#[test]
fn a_type_with_no_constructor_is_a_type_former_all_the_same() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        ("main.lus", "pub Empty = type Empty { };\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "Empty : Type\nEmpty = Empty\n");
    assert_eq!(out.type_of("Empty"), Some((0, 0)));
}

#[test]
#[ignore = "LATER: E1a"]
fn a_type_with_a_parameter_is_a_function_into_type() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.prelude.contains(
            "Option : function (T: Type) -> Type\nOption = function (T: Type) { Option(T); }\n"
        ),
        "{}",
        out.prelude
    );
    assert_eq!(out.type_of("Option"), Some((1, 0)));
    assert_eq!(out.type_of("List"), Some((1, 0)));
}

#[test]
#[ignore = "LATER: E1a"]
fn the_types_of_the_prelude_elaborate() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Nat"), Some((0, 0)));
    assert_eq!(out.type_of("Unit"), Some((0, 0)));
    assert_eq!(out.type_of("Empty"), Some((0, 0)));
}

// ---- parameters and indices -------------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn eq_keeps_its_type_and_its_left_side_and_makes_the_right_one_an_index() {
    // Parameter `i` stays a parameter while every constructor
    // gives back the variable at that place. `refl : Eq(T, left, left)` gives
    // back `T` and `left`, and `left` where `right` stands.
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Eq"), Some((2, 1)));
}

#[test]
#[ignore = "LATER: E1a"]
fn le_keeps_its_first_parameter_only() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Le"), Some((1, 1)));
}

#[test]
#[ignore = "LATER: E1a"]
fn a_vector_keeps_its_element_type_and_makes_its_length_an_index() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Vec"), Some((1, 1)));
}

#[test]
#[ignore = "LATER: E1a"]
fn a_parameter_after_an_index_is_an_index_too() {
    // The rule is a prefix: once a place varies, everything after it is an
    // index, even when every constructor gives that one back (lang.md 2.4).
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub Nat = type Nat { zero; succ(* pred: Nat); };\n\
             pub Pair = type Pair(n: Nat, T: Type) {\n\
             \x20   one: Pair(zero, Nat);\n\
             };\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Pair"), Some((0, 2)));
}

#[test]
#[ignore = "LATER: E1a"]
fn an_index_is_no_name_inside_a_constructor() {
    // The fields of a constructor stand under the parameters of the type and
    // not under its indices, so a name that is an index is no name here. A
    // constructor that wants one binds it as a field, as `le_step` does.
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub Nat = type Nat { zero; succ(* pred: Nat); };\n\
             pub Pair = type Pair(n: Nat, T: Type) {\n\
             \x20   one(* value: T): Pair(zero, T);\n\
             };\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["T"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_constructor_of_a_type_with_indices_writes_its_result() {
    // With an index, the place it stands at is the constructor's to say, and
    // a constructor with no result type says nothing.
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub Nat = type Nat { zero; succ(* pred: Nat); };\n\
             pub Odd = type Odd(n: Nat) {\n\
             \x20   one: Odd(succ(zero));\n\
             \x20   any;\n\
             };\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

#[test]
fn a_type_with_no_constructor_keeps_every_parameter() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub Nothing = type Nothing(T: Type, U: Type) { };\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Nothing"), Some((2, 0)));
}

// ---- the written result of a constructor -----------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_result_that_is_not_the_type_is_an_error() {
    let out = main("pub Bad = type Bad { c: Nat; };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("found"), vec!["Nat"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_result_that_is_not_the_type_leaves_the_parameters_alone() {
    // The constructor that is wrong is the error the writer sees, and not an
    // unknown name in the constructor before it.
    let out = main("pub Bad = type Bad(T: Type) { good(* x: T); wrong: Nat; };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("found"), vec!["Nat"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_result_that_names_the_type_with_no_argument_is_an_error() {
    let out = main("pub Bad = type Bad(a: Nat) { c: Bad; };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a"]);
    assert_eq!(out.field("found"), vec!["0"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_result_with_too_many_arguments_is_an_error() {
    let out = main("pub Bad = type Bad(a: Nat) { c: Bad(a, a); };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_result_of_a_type_with_no_self_name_is_an_error() {
    // With no self name nothing names the type being defined, so the result
    // below is another type and the constructor is refused.
    let out = main("pub Bad = type { c: Nat; };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

// ---- constructors in expressions -------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_constructor_with_no_field_is_written_bare() {
    let out = main("pub x: Nat = zero;\npub y: Unit = unit;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // The dump writes the term as the source wrote it, and a constructor of
    // no field is a term of its own (lang.md 2.4).
    assert_eq!(out.dump, "x : Nat\nx = zero\ny : Unit\ny = unit\n");
}

#[test]
#[ignore = "LATER: E1a"]
fn the_parameters_of_a_constructor_come_from_the_expected_type() {
    // `none` takes the parameter of `Option` from where it stands, and the
    // dump writes it because it shows the implicit arguments (lang.md 2.3).
    let out = main("pub x: Option(Nat) = none;\npub y: Option(Nat) = some(zero);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "x : Option(Nat)\nx = none(Nat)\ny : Option(Nat)\ny = some(Nat, zero)\n"
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_constructor_of_a_type_with_an_index_unifies_the_index() {
    let out = main("pub x: Vec(Nat, zero) = vnil;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "x : Vec(Nat, zero)\nx = vnil(Nat)\n");
}

#[test]
#[ignore = "LATER: E1a"]
fn an_index_that_does_not_fit_is_a_mismatch() {
    // `vnil : Vec(T, zero)`, so its index cannot be one.
    let out = main("pub x: Vec(Nat, succ(zero)) = vnil;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E2"]
fn a_constructor_takes_its_fields_like_a_call() {
    let out = main("pub x: Nat = succ(succ(zero));\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "x : Nat\nx = succ(succ(zero))\n");
}

#[test]
#[ignore = "LATER: E2"]
fn too_few_fields_for_a_constructor_is_an_error() {
    let out = main("pub bad: Nat = succ();\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["pred"]);
    assert_eq!(out.field("found"), vec!["0"]);
}

#[test]
#[ignore = "LATER: E2"]
fn too_many_fields_for_a_constructor_is_an_error() {
    let out = main("pub bad: Nat = succ(zero, zero);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn an_implicit_field_is_left_out_and_inferred() {
    // `k` of `le_step` is erased and its name is in the type of `rest`, so it
    // is implicit (lang.md 2.3), and the index of the expected type fixes it.
    let out = main("pub x: Le(zero, succ(zero)) = le_step(le_refl);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // The implicit field and the parameter of the type come from the expected
    // type as values, so they are written as numbers.
    assert_eq!(
        out.dump,
        "x : Le(zero, succ(zero))\nx = le_step(0, 0, le_refl(0))\n"
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn an_implicit_field_given_by_name_is_taken() {
    let out = main("pub x: Le(zero, succ(zero)) = le_step(le_refl, k: zero);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // The field that is written by name keeps the term the source wrote.
    assert_eq!(
        out.dump,
        "x : Le(zero, succ(zero))\nx = le_step(0, zero, le_refl(0))\n"
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_name_that_is_no_implicit_field_is_an_error() {
    let out = main("pub bad: Le(zero, succ(zero)) = le_step(le_refl, j: zero);\n");
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("implicit"), vec!["k"]);
}

// ---- `refl` and the equality of two numbers --------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn refl_makes_the_two_sides_of_an_equality_equal() {
    let out = main("pub p: Eq(Nat, succ(zero), succ(zero)) = refl;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "p : Eq(Nat, succ(zero), succ(zero))\np = refl(Nat, 1)\n"
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn refl_between_two_sides_that_differ_is_a_mismatch() {
    let out = main("pub bad: Eq(Nat, zero, succ(zero)) = refl;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

// ---- the builtins ----------------------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_literal_and_the_constructors_of_nat_are_one_value() {
    // `Nat`, `zero` and `succ` of the module `prelude` are the builtins
    // (`lang.md` 2.11), so `succ(zero)` and `1` are the same value and `refl`
    // holds between them.
    let out = main("pub p: Eq(Nat, succ(zero), 1) = refl;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // `refl` needs its two sides to be one value, and they are: the parameter
    // it took from the expected type is the number.
    assert_eq!(out.dump, "p : Eq(Nat, succ(zero), 1)\np = refl(Nat, 1)\n");
}

#[test]
#[ignore = "LATER: E1a"]
fn a_literal_against_a_nat_of_another_module_is_no_builtin() {
    // Only the `Nat` of `prelude` counts. This `Nat` is a known type of
    // another kind, so the literal is a mismatch.
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub Nat = type Nat { zero; succ(* pred: Nat); };\npub bad: Nat = 1;\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn the_constructors_of_nat_make_closed_numbers() {
    let out = main("pub n: Nat = succ(succ(succ(zero)));\npub p: Eq(Nat, n, 3) = refl;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Nat\nn = succ(succ(succ(zero)))\np : Eq(Nat, n, 3)\np = refl(Nat, n)\n"
    );
}

// ---- which type a constructor belongs to -----------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn two_types_may_share_a_constructor_name_and_the_expected_type_chooses() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub Color = type Color { red; green; };\n\
             pub Fruit = type Fruit { red; pear; };\n\
             pub a: Color = red;\n\
             pub b: Fruit = red;\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.dump.contains("a : Color\na = red\n"), "{}", out.dump);
    assert!(out.dump.contains("b : Fruit\nb = red\n"), "{}", out.dump);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_constructor_with_no_expected_type_is_ambiguous() {
    // `compiler/tests/elab/fail/a_constructor_with_no_expected_type`.
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub Color = type Color { red; green; };\n\
             pub Fruit = type Fruit { red; pear; };\n\
             pub bad = red;\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS2004"]);
    assert_eq!(out.field("types"), vec!["Color", "Fruit"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_constructor_applied_with_no_expected_type_is_ambiguous_too() {
    // `compiler/tests/elab/fail/a_constructor_applied_with_no_expected_type`.
    let out = main("pub bad = some(zero);\n");
    assert_eq!(out.codes(), vec!["LUS2004"]);
    assert_eq!(out.field("types"), vec!["Option"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_constructor_of_another_type_is_a_mismatch() {
    // `compiler/tests/elab/fail/a_constructor_of_another_type`.
    // rule 4 answers LUS2001 and not an unknown name.
    let out = main("pub bad: Nat = add(zero, unit);\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("name"), vec!["unit"]);
    assert_eq!(out.field("types"), vec!["Unit"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_type_with_no_parameters_that_is_called_is_no_function() {
    // `compiler/tests/elab/fail/a_type_with_no_parameters_called`.
    let out = main("pub bad: Type = Unit(Nat);\n");
    assert_eq!(out.codes(), vec!["LUS2010"]);
    assert_eq!(out.field("type"), vec!["Type"]);
}

// ---- visibility ------------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_constructor_that_is_not_pub_is_not_seen_from_another_module() {
    let files = &[
        (
            "lib/prelude.lus",
            "pub Color = type Color { pub red; green; };\n",
        ),
        ("main.lus", "pub x: Color = red;\n"),
    ];
    let out = run(files);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "x : Color\nx = red\n");

    let hidden = run(&[
        (
            "lib/prelude.lus",
            "pub Color = type Color { pub red; green; };\n",
        ),
        ("main.lus", "pub bad: Color = green;\n"),
    ]);
    // A constructor nothing can see is a name that is not in scope, so the
    // error names it and offers what is near.
    assert_eq!(hidden.codes(), vec!["LUS1004"]);
    assert_eq!(hidden.field("name"), vec!["green"]);
}

#[test]
#[ignore = "LATER: E1a"]
fn every_constructor_of_a_type_is_seen_in_its_own_module() {
    let out = run(&[
        (
            "lib/prelude.lus",
            "pub Color = type Color { pub red; green; };\npub g: Color = green;\n",
        ),
        ("main.lus", "pub x: Color = red;\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.prelude.contains("g : Color\ng = green\n"),
        "{}",
        out.prelude
    );
}

// ---- levels ----------------------------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_type_that_holds_a_type_lives_above_it() {
    let out = main("pub Wrap = type Wrap { wrap(T: Type); };\npub x: Wrap = wrap(Nat);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "Wrap : Type\nWrap = Wrap\nx : Wrap\nx = wrap(Nat)\n"
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_type_that_would_hold_itself_makes_a_cycle_of_levels() {
    // The field asks for a `Type` at some level, and `Wrap` itself lives above
    // that level (`lang.md` 1.4). Holding `Wrap` in it asks for the two to be
    // one, and the graph then has a cycle through a `<`.
    let out = main("pub Wrap = type Wrap { wrap(T: Type); };\npub bad: Wrap = wrap(Wrap);\n");
    assert_eq!(out.codes(), vec!["LUS2006"]);
}

// ---- a `type` that is not the value of a definition ------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_type_in_a_block_is_named_after_its_self_name() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub f = { Shade = type Color { red; }; Shade; };\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    // The definition is `f`, so the type former takes the self name.
    assert_eq!(out.type_of("Color"), Some((0, 0)));
    assert_eq!(out.dump, "f : Type\nf = { Shade: Type = Color; Shade; }\n");
}

#[test]
#[ignore = "LATER: E1a"]
fn a_constructor_of_a_local_type_is_reached_through_its_type() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "pub f = { Color = type Color { red; }; x: Color = red; x; };\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : Color\nf = { Color: Type = Color; { x: Color = red; x; }; }\n"
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_type_under_a_binder_that_it_mentions_is_not_built_yet() {
    // A `TypeConDecl` stands under its own parameters alone, so a field that
    // reaches a binder outside the `type` has nowhere to be kept. It is a
    // limit of this compiler and not of the language (the language reference
    // says nothing
    // about it).
    let out = main(
        "pub f: function (T: Type) -> Type = function (T: Type) -> Type {\n\
         \x20   Holder = type Holder { hold(* value: T); };\n\
         \x20   Holder;\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS9001"]);
    assert_eq!(
        out.field("what"),
        vec!["a `type` that mentions a name bound outside it"]
    );
}

#[test]
#[ignore = "LATER: E1a"]
fn a_type_under_a_binder_that_it_does_not_mention_is_built() {
    let out = main(
        "pub f: function (T: Type) -> Type = function (T: Type) -> Type {\n\
         \x20   Color = type Color { red; };\n\
         \x20   Color;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Color"), Some((0, 0)));
}

// ---- what a definition that failed leaves ----------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn a_type_that_failed_keeps_its_name_and_has_no_constructor() {
    // The definition keeps a type and no body, so what mentions it is still
    // checked (`lang.md` section 8), and its constructors are in no side
    // table: the name of one is an unknown name and never a crash.
    let out = main("pub Bad = type Bad { c: Nat; ok; };\npub x: Bad = ok;\n");
    assert_eq!(out.codes(), vec!["LUS2001", "LUS1004"]);
    assert_eq!(out.dump, "Bad : Type\nx : Bad\n");
    // The type former is in the signature, with no constructor; nothing in the
    // side tables name one, so `ok` is an unknown name and no crash.
    assert_eq!(out.type_of("Bad"), Some((0, 0)));
    assert_eq!(out.not_checked, Vec::new());
}

#[test]
#[ignore = "LATER: E1a"]
fn a_type_that_failed_and_has_no_self_name_leaves_nothing_behind() {
    // With no self name there is no global to declare before the
    // constructors, so a `type` that fails leaves the item with no type at
    // all, and what mentions it is listed as not checked (`lang.md`
    // section 8).
    let out = main("pub Bad = type { c: Nat; };\npub x: Bad = zero;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.dump, "");
    assert_eq!(out.not_checked, vec![("x".to_string(), "Bad".to_string())]);
}

// ---- a type the context was given before the run ---------------------------

#[test]
fn a_constructor_of_a_type_that_was_given_by_hand_is_checked() {
    // `elab_lib` puts an inductive `Nat` behind the `axiom Nat` of its own
    // prelude, which is what this helper built while the parser was a stub. A
    // constructor of it takes the same walk as one of a `type` of the source,
    // since both read the signature and the side tables and nothing else.
    let out = elab_lib::main("pub n: Nat = .zero;\npub m: Nat = .succ(.zero);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "n : Nat\nn = zero\nm : Nat\nm = succ(zero)\n");
}

// ---- the same input twice --------------------------------------------------

#[test]
#[ignore = "LATER: E1a"]
fn the_same_input_gives_the_same_text() {
    let text = "pub x: Option(Nat) = some(zero);\n\
                pub p: Eq(Nat, succ(zero), 1) = refl;\n\
                pub bad: Nat = unit;\n";
    let first = main(text);
    let second = main(text);
    assert_eq!(first.dump, second.dump);
    assert_eq!(first.codes(), second.codes());
    assert_eq!(first.types, second.types);
}

// ---- snapshots -------------------------------------------------------------

/// Where the snapshots of this file live.
fn snapshot_path(name: &str) -> PathBuf {
    lus_testkit::repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots/elab_inductive")
        .join(format!("{name}.txt"))
}

#[test]
#[ignore = "LATER: E1a"]
fn the_dump_of_the_types_of_the_prelude_is_pinned() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    lus_testkit::snapshot(&snapshot_path("types"), &out.prelude);
}

#[test]
#[ignore = "LATER: E1a"]
fn the_dump_of_constructors_is_pinned() {
    let out = main(
        "pub one: Nat = succ(zero);\n\
         pub list: List(Nat) = cons(one, nil);\n\
         pub empty: Vec(Nat, zero) = vnil;\n\
         pub two: Vec(Nat, succ(zero)) = vcons(one, vnil);\n\
         pub proof: Le(zero, succ(zero)) = le_step(le_refl);\n\
         pub same: Eq(Nat, one, 1) = refl;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    lus_testkit::snapshot(&snapshot_path("constructors"), &out.dump);
}

#[test]
#[ignore = "LATER: E1a"]
fn a_constructor_field_that_is_a_function_into_the_type_elaborates() {
    // `Acc` of the prelude: the field of its one constructor is a function
    // whose result is the type itself at another index. Its result gives every
    // parameter back, so the type has no index of its own.
    let out = main(
        "pub Acc = type Acc(T: Type, less: function (small: T, big: T) -> Type, x: T) {\n\
         \x20   pub acc(below: function (y: T, smaller: less(y, x)) -> Acc(T, less, y));\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Acc"), Some((3, 0)));
}

// ---- source-dependent forms -------------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_constructor_in_a_pattern_takes_the_type_of_the_scrutinee() {
    // The rule in `lang.md` 2.6 answers a constructor by name for the type
    // that is matched.
    if !ALL_SOURCE_FORMS_ARE_READ {
        return;
    }
    let out = main(
        "pub f: function (* n: Nat) -> Nat = function (* n: Nat) -> Nat {\n\
         \x20   match n { zero => zero, succ(k) => k, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E1a"]
fn a_type_whose_field_is_a_tuple_elaborates() {
    // Tuple syntax is covered here.
    if !ALL_SOURCE_FORMS_ARE_READ {
        return;
    }
    let out = main("pub Both = type Both { both(* pair: tuple (* a: Nat, * b: Nat)); };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Both"), Some((0, 0)));
}

// ---- classes and roles ------------------------------------------------------

/// A prelude in the grammar of classes on types, with no stand-in behind any
/// name.
const CLASSES: &str = "pub extern Heap: 1 Type;\npub extern Region: 0 Type;\n";

/// The errors and the roles of `main.lus` over [`CLASSES`].
fn with_classes(text: &str) -> (Vec<String>, String) {
    let session = elab_lib::session(&[("lib/prelude.lus", CLASSES), ("main.lus", text)]);
    assert!(session.diagnostics().is_empty(), "phase 1 failed");
    let run = top::elaborate(&session);
    let codes = run
        .diagnostics()
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    let roles = match session.module_by_name("main") {
        Some(module) => lus_elab::roles::print_roles(&run, module),
        None => String::new(),
    };
    (codes, roles)
}

#[test]
fn a_type_is_an_erased_callee_and_a_parameter_a_later_one_names_is_implicit() {
    let (codes, roles) =
        with_classes("Eq = type (T: Type, left: T, right: T) { Refl: Self(left, left) };\n");
    assert!(codes.is_empty(), "{codes:?}");
    assert_eq!(
        roles,
        "Eq(T implicit, left positional, right positional)\nEq.Refl()\n"
    );
}

#[test]
fn the_constructors_of_a_type_of_class_zero_are_positional() {
    let (codes, roles) = with_classes(
        "Nat = type { Zero, Succ(pred: Self) };\n\
         Le = type (m: Nat, n: Nat) {\n    LeRefl: Self(m, m),\n    LeStep(k: Nat, rest: Self(m, k)): Self(m, .Succ(k)),\n};\n",
    );
    assert!(codes.is_empty(), "{codes:?}");
    assert!(roles.contains("Nat.Succ(pred positional)\n"), "{roles}");
    assert!(
        roles.contains("Le.LeStep(k implicit, rest positional)\n"),
        "{roles}"
    );
}

#[test]
fn the_constructors_of_a_runtime_type_name_their_runtime_fields() {
    let (codes, roles) = with_classes(
        "Nat = type { Zero, Succ(pred: Self) };\n\
         Option = type (T: Type) { None, Some(value: T) };\n\
         Pair = type { Pair(h: Heap, n: Nat, g: 0 Heap) };\n",
    );
    assert!(codes.is_empty(), "{codes:?}");
    assert!(roles.contains("Option.Some(value named)\n"), "{roles}");
    assert!(
        roles.contains("Pair.Pair(h named, n implicit, g implicit)\n"),
        "{roles}"
    );
}

#[test]
fn a_mark_before_type_declares_its_class() {
    // `Dec` is structurally `0` and declared `*`; `List` holds runtime
    // fields and is declared `0`, so its constructors are positional.
    let (codes, roles) = with_classes(
        "Dec = * type (P: 0 Type) { Yes(proof: P), No };\n\
         List = 0 type (T: Type) { Nil, Cons(head: T, tail: Self(T)) };\n\
         Fd = 1 type { Fd(raw: Region) };\n",
    );
    assert!(codes.is_empty(), "{codes:?}");
    assert!(roles.contains("Dec.Yes(proof implicit)\n"), "{roles}");
    assert!(
        roles.contains("List.Cons(head positional, tail positional)\n"),
        "{roles}"
    );
    assert!(roles.contains("Fd.Fd(raw implicit)\n"), "{roles}");
}

#[test]
fn a_star_before_a_type_with_a_field_of_class_one_is_an_error() {
    let (codes, _) = with_classes("Bad = * type { Bad(h: Heap) };\n");
    assert_eq!(codes, vec!["LUS2018"]);
    // A field of bare `Type` may be `1` at an instance.
    let (codes, _) = with_classes("Bad = * type (T: Type) { Bad(value: T) };\n");
    assert_eq!(codes, vec!["LUS2018"]);
    let (codes, _) = with_classes("Good = * type (T: * Type) { Good(value: T) };\n");
    assert!(codes.is_empty(), "{codes:?}");
}

#[test]
fn a_default_on_a_runtime_field_is_an_error() {
    let (codes, _) = with_classes(
        "Nat = type { Zero, Succ(pred: Self) };\n\
         Box = type { Box(h: Heap, n: Nat = .Zero) };\n",
    );
    assert!(codes.is_empty(), "{codes:?}");
    let (codes, _) = with_classes("Box = type { Box(h: Heap, n: u64 = 3) };\n");
    assert_eq!(codes, vec!["LUS2022"]);
}

#[test]
fn a_top_level_value_of_class_one_is_an_error() {
    let (codes, _) = with_classes("T = 1 type { A };\nx: T = .A;\n");
    assert_eq!(codes, vec!["LUS2031"]);
    let (codes, _) = with_classes("T = * type { A };\nx: T = .A;\n");
    assert!(codes.is_empty(), "{codes:?}");
}
