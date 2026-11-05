//! Tests of `type` definitions and the constructors they bring (lang.md 2.4).
//!
//! A test of this file writes its own `prelude`, with the types written as the
//! source writes them, and reads back the text of `dump.rs` and the
//! diagnostics. The helper of `elab_lib` builds the session; the run itself is
//! started here, because `elab_lib::files` puts an inductive `Natural` and `Unit`
//! behind the items of those names before the run, which is needed while a
//! prelude that defines them cannot take.
//!
//! The section for source-dependent forms at the end holds tests for forms that
//! need `match`, a tuple, a lambda or a path.

use crate::elab_lib;
use std::path::PathBuf;

use lus_core::ids::TypeConId;
use lus_core::library::Known;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::{dump, top};

/// The prelude most tests of this file read: the types of the library that
/// the library has to build, written as `prelude.lus` writes them.
const PRELUDE: &str = "\
public Unit = free type { public Unit };

public Empty = type { };

public Natural = type {
    public Zero,
    public Successor(predecessor: Self),
};

public Equal = type (T: Type = _, left: T, right: T) {
    public Reflexivity: Self(left, left),
};

public NaturalLessOrEqual = type (m: Natural, n: Natural) {
    public LessOrEqualReflexive: Self(m, m),
    public LessOrEqualStep(k: Natural = _, rest: Self(m, k)): Self(m, .Successor(k)),
};

public Option = type (T: Type) {
    public None,
    public Some(value: T),
};

public List = type (T: Type) {
    public Nil,
    public Prepend(head: T, tail: Self(T)),
};

public ArrayList = type (T: Type, n: Natural) {
    public VNil: Self(T, .Zero),
    public VCons(k: Natural, head: T, tail: Self(T, k)): Self(T, .Successor(k)),
};

public external natural_sum: function (a: Natural, b: Natural) -> Natural;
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
    let prelude = match session.module_by_name("std.prelude") {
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
fn a_type_with_one_constructor_and_no_field_is_a_type_former() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        ("main.lus", "public Unit = type { Unit };\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "Unit : Type\nUnit = Unit\nroles Unit.Unit()\n");
    assert_eq!(out.type_of("Unit"), Some((0, 0)));
}

#[test]
fn a_type_with_no_constructor_is_a_type_former_all_the_same() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        ("main.lus", "public Empty = type { };\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "Empty : Type\nEmpty = Empty\n");
    assert_eq!(out.type_of("Empty"), Some((0, 0)));
}

#[test]
fn a_type_with_a_parameter_is_a_function_into_type() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.prelude.contains(
            "Option : function (T: Type) -> Type\n\
             roles Option(T positional)\n\
             Option = function (T: Type) { Option(T); }\n"
        ),
        "{}",
        out.prelude
    );
    assert_eq!(out.type_of("Option"), Some((1, 0)));
    assert_eq!(out.type_of("List"), Some((1, 0)));
}

// ---- parameters and indices -------------------------------------------------

#[test]
fn eq_keeps_its_type_and_its_left_side_and_makes_the_right_one_an_index() {
    // A parameter stays a parameter while every constructor gives back the
    // variable at that place. `Reflexivity: Self(left, left)` gives back `T` and
    // `left`, and `left` where `right` stands.
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Equal"), Some((2, 1)));
}

#[test]
fn le_keeps_its_first_parameter_only() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("NaturalLessOrEqual"), Some((1, 1)));
}

#[test]
fn a_vector_keeps_its_element_type_and_makes_its_length_an_index() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("ArrayList"), Some((1, 1)));
}

#[test]
fn a_parameter_after_an_index_is_an_index_too() {
    // The rule is a prefix: once a place varies, everything after it is an
    // index, even when every constructor gives that one back (lang.md 2.4).
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public Natural = type { Zero, Successor(predecessor: Self) };\n\
             public Pair = type (n: Natural, T: Type) {\n\
             \x20   One: Self(.Zero, Natural),\n\
             };\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Pair"), Some((0, 2)));
}

#[test]
fn an_index_is_no_name_inside_a_constructor() {
    // The fields of a constructor stand under the parameters of the type and
    // not under its indices, so a name that is an index is no name here. A
    // constructor that wants one binds it as a field, as `LessOrEqualStep` does.
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public Natural = type { Zero, Successor(predecessor: Self) };\n\
             public Pair = type (n: Natural, T: Type) {\n\
             \x20   One(value: T): Self(.Zero, T),\n\
             };\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["T"]);
}

#[test]
fn a_constructor_of_a_type_with_indices_writes_its_result() {
    // With an index, the place it stands at is the constructor's to say, and
    // a constructor with no result type says nothing.
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public Natural = type { Zero, Successor(predecessor: Self) };\n\
             public Odd = type (n: Natural) {\n\
             \x20   One: Self(.Successor(.Zero)),\n\
             \x20   Any,\n\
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
            "public Nothing = type (T: Type, U: Type) { };\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Nothing"), Some((2, 0)));
}

// ---- the written result of a constructor -----------------------------------

#[test]
fn a_result_that_is_not_the_type_is_an_error() {
    let out = main("public Bad = type { C: Natural };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("found"), vec!["Natural"]);
}

#[test]
fn a_result_that_is_not_the_type_leaves_the_parameters_alone() {
    // The constructor that is wrong is the error the writer sees, and not an
    // unknown name in the constructor before it.
    let out = main("public Bad = type (T: Type) { Good(x: T), Wrong: Natural };\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
    assert_eq!(out.field("found"), vec!["Natural"]);
}

#[test]
fn a_result_that_names_the_type_with_no_argument_is_an_error() {
    let out = main("public Bad = type (a: Natural) { C: Self };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a"]);
    assert_eq!(out.field("found"), vec!["0"]);
}

#[test]
fn a_result_with_too_many_arguments_is_an_error() {
    let out = main("public Bad = type (a: Natural) { C: Self(a, a) };\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["a"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
fn the_name_of_a_definition_is_not_the_type_inside_it() {
    // A definition is not recursive, and inside a `type` only `Self` names
    // the type being defined (lang.md 2.2).
    let out = main("public Bad = type { C: Bad };\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

// ---- constructors in expressions -------------------------------------------

#[test]
fn a_constructor_with_no_field_is_written_bare() {
    let out = main("public x: Natural = .Zero;\npublic y: Unit = .Unit;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // The dump writes the term as the source wrote it, and a constructor of
    // no field is a term of its own (lang.md 2.4).
    assert_eq!(out.dump, "x : Natural\nx = Zero\ny : Unit\ny = Unit\n");
}

#[test]
fn the_parameters_of_a_constructor_come_from_the_expected_type() {
    // `.None` takes the parameter of `Option` from where it stands
    // (lang.md 2.3).
    let out = main(
        "public x: Option(Natural) = .None;\npublic y: Option(Natural) = .Some(value = .Zero);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "x : Option(Natural)\nx = None(Natural)\ny : Option(Natural)\ny = Some(Natural, Zero)\n"
    );
}

#[test]
fn a_constructor_of_a_type_with_an_index_unifies_the_index() {
    let out = main("public x: ArrayList(Natural, .Zero) = .VNil;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "x : ArrayList(Natural, Zero)\nx = VNil(Natural)\n"
    );
}

#[test]
fn an_index_that_does_not_fit_is_a_mismatch() {
    // `.VNil: Self(T, .Zero)`, so its index cannot be one.
    let out = main("public x: ArrayList(Natural, .Successor(.Zero)) = .VNil;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn a_constructor_takes_its_fields_like_a_call() {
    let out = main("public x: Natural = .Successor(.Successor(.Zero));\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "x : Natural\nx = Successor(Successor(Zero))\n");
}

#[test]
fn too_few_fields_for_a_constructor_is_an_error() {
    let out = main("public bad: Natural = .Successor();\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["predecessor"]);
    assert_eq!(out.field("found"), vec!["0"]);
}

#[test]
fn too_many_fields_for_a_constructor_is_an_error() {
    let out = main("public bad: Natural = .Successor(.Zero, .Zero);\n");
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("found"), vec!["2"]);
}

#[test]
fn an_implicit_field_is_left_out_and_inferred() {
    // `k` of `LessOrEqualStep` is declared `= _`, so a call leaves it out
    // (lang.md 2.3), and the index of the expected type fixes it.
    let out = main(
        "public x: NaturalLessOrEqual(.Zero, .Successor(.Zero)) = .LessOrEqualStep(.LessOrEqualReflexive);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // The implicit field and the parameter of the type come from the expected
    // type as values, so they are written as numbers.
    assert_eq!(
        out.dump,
        "x : NaturalLessOrEqual(Zero, Successor(Zero))\nx = LessOrEqualStep(0, 0, LessOrEqualReflexive(0))\n"
    );
}

#[test]
fn an_implicit_field_given_by_name_is_taken() {
    let out = main(
        "public x: NaturalLessOrEqual(.Zero, .Successor(.Zero)) = .LessOrEqualStep(.LessOrEqualReflexive, k = .Zero);\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // The field that is written by name keeps the term the source wrote.
    assert_eq!(
        out.dump,
        "x : NaturalLessOrEqual(Zero, Successor(Zero))\nx = LessOrEqualStep(0, Zero, LessOrEqualReflexive(0))\n"
    );
}

#[test]
fn a_name_that_is_no_implicit_field_is_an_error() {
    let out = main(
        "public bad: NaturalLessOrEqual(.Zero, .Successor(.Zero)) = .LessOrEqualStep(.LessOrEqualReflexive, j = .Zero);\n",
    );
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("name"), vec!["j"]);
}

// ---- `Reflexivity` and the equality of two numbers --------------------------------

#[test]
fn refl_makes_the_two_sides_of_an_equality_equal() {
    let out = main(
        "public p: Equal(.Successor(.Zero), .Successor(.Zero), T = Natural) = .Reflexivity;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "p : Equal(Natural, Successor(Zero), Successor(Zero))\np = Reflexivity(Natural, 1)\n"
    );
}

#[test]
fn refl_between_two_sides_that_differ_is_a_mismatch() {
    let out = main("public bad: Equal(.Zero, .Successor(.Zero), T = Natural) = .Reflexivity;\n");
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

// ---- the builtins ----------------------------------------------------------

#[test]
fn a_literal_and_the_constructors_of_nat_are_one_value() {
    // `Natural`, `Zero` and `Successor` of the module `prelude` are the builtins
    // (`lang.md` 2.11), so `.Successor(.Zero)` and `1` are the same value and
    // `.Reflexivity` holds between them.
    let out = main("public p: Equal(.Successor(.Zero), 1, T = Natural) = .Reflexivity;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    // `.Reflexivity` needs its two sides to be one value, and they are: the
    // parameter it took from the expected type is the number.
    assert_eq!(
        out.dump,
        "p : Equal(Natural, Successor(Zero), 1)\np = Reflexivity(Natural, 1)\n"
    );
}

#[test]
fn a_literal_against_a_nat_of_another_module_is_no_builtin() {
    // Only the `Natural` of `prelude` counts. This `Natural` is a known type of
    // another kind, so the literal is a mismatch.
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public Natural = type { Zero, Successor(predecessor: Self) };\npublic bad: Natural = 1;\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
fn the_constructors_of_nat_make_closed_numbers() {
    let out = main(
        "public n: Natural = .Successor(.Successor(.Successor(.Zero)));\npublic p: n == 3 = .Reflexivity;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "n : Natural\nn = Successor(Successor(Successor(Zero)))\np : Equal(Natural, n, 3)\np = Reflexivity(Natural, n)\n"
    );
}

// ---- which type a constructor belongs to -----------------------------------

#[test]
fn two_types_may_share_a_constructor_name_and_the_expected_type_chooses() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public Color = type { Red, Green };\n\
             public Fruit = type { Red, Pear };\n\
             public a: Color = .Red;\n\
             public b: Fruit = .Red;\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.dump.contains("a : Color\na = Red\n"), "{}", out.dump);
    assert!(out.dump.contains("b : Fruit\nb = Red\n"), "{}", out.dump);
}

#[test]
fn a_constructor_with_no_expected_type_is_ambiguous() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public Color = type { Red, Green };\n\
             public Fruit = type { Red, Pear };\n\
             public bad = .Red;\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS2025"]);
}

#[test]
fn a_constructor_applied_with_no_expected_type_is_ambiguous_too() {
    let out = main("public bad = .Some(value = .Zero);\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
}

#[test]
fn a_constructor_of_another_type_is_a_mismatch() {
    // `.Unit` is looked up in the type the argument expects, which is `Natural`,
    // and `Natural` has no constructor of that name (`lang.md` 2.6).
    let out = main("public bad: Natural = natural_sum(.Zero, .Unit);\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert_eq!(out.field("name"), vec!["Unit"]);
}

#[test]
fn a_type_with_no_parameters_that_is_called_is_no_function() {
    let out = main("public bad: Type = Unit(Natural);\n");
    assert_eq!(out.codes(), vec!["LUS2010"]);
    assert_eq!(out.field("type"), vec!["Type"]);
}

// ---- visibility ------------------------------------------------------------

#[test]
fn a_constructor_that_is_not_pub_is_not_seen_from_another_module() {
    let files = &[
        (
            "lib/prelude.lus",
            "public Color = type { public Red, Green };\n",
        ),
        ("main.lus", "public x: Color = .Red;\n"),
    ];
    let out = run(files);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.dump, "x : Color\nx = Red\n");

    let hidden = run(&[
        (
            "lib/prelude.lus",
            "public Color = type { public Red, Green };\n",
        ),
        ("main.lus", "public bad: Color = .Green;\n"),
    ]);
    // A constructor the module of its type does not export is LUS1005, which
    // names that module (`lang.md` 2.9).
    assert_eq!(hidden.codes(), vec!["LUS1005"]);
    assert_eq!(hidden.field("name"), vec!["Green"]);
    assert_eq!(hidden.field("module"), vec!["std.prelude"]);
}

#[test]
fn every_constructor_of_a_type_is_seen_in_its_own_module() {
    let out = run(&[
        (
            "lib/prelude.lus",
            "public Color = type { public Red, Green };\npublic g: Color = .Green;\n",
        ),
        ("main.lus", "public x: Color = .Red;\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.prelude.contains("g : Color\ng = Green\n"),
        "{}",
        out.prelude
    );
}

// ---- levels ----------------------------------------------------------------

#[test]
fn a_type_that_holds_a_type_lives_above_it() {
    let out = main("public Wrap = type { Wrap(T: Type) };\npublic x: Wrap = .Wrap(Natural);\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "Wrap : Type\nWrap = Wrap\nx : Wrap\nx = Wrap(Natural)\nroles Wrap.Wrap(T positional)\n"
    );
}

#[test]
fn a_type_that_would_hold_itself_makes_a_cycle_of_levels() {
    // The field asks for a `Type` at some level, and `Wrap` itself lives above
    // that level (`lang.md` 1.4). Holding `Wrap` in it asks for the two to be
    // one, and the graph then has a cycle through a `<`.
    let out = main("public Wrap = type { Wrap(T: Type) };\npublic bad: Wrap = .Wrap(Wrap);\n");
    assert_eq!(out.codes(), vec!["LUS2006"]);
}

// ---- a `type` that is not the value of a definition ------------------------

#[test]
fn a_type_in_a_block_is_named_after_its_binding() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        ("main.lus", "public f = { Shade = type { Red }; Shade };\n"),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Shade"), Some((0, 0)));
    assert_eq!(
        out.dump,
        "f : Type\nf = { Shade: Type = Shade; Shade; }\nroles Shade.Red()\n"
    );
}

#[test]
fn a_constructor_of_a_local_type_is_reached_through_its_type() {
    let out = run(&[
        ("lib/prelude.lus", ""),
        (
            "main.lus",
            "public f = { Color = type { Red }; x: Color = .Red; x };\n",
        ),
    ]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.dump,
        "f : Color\nf = { Color: Type = Color; { x: Color = Red; x; }; }\nroles Color.Red()\n"
    );
}

#[test]
fn a_type_under_a_binder_that_it_mentions_takes_it_as_a_parameter() {
    // `T` is a parameter of the former, before the declared ones, and the
    // binding is the former at the `T` of `f` (`lang.md` 2.4).
    let out = main(
        "public f = function (T: Type) -> Type {\n\
         \x20   Holder = type { Hold(value: T) };\n\
         \x20   Holder\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Holder"), Some((1, 0)));
    assert!(
        out.dump.contains("{ Holder: Type = Holder(T); Holder; }"),
        "{}",
        out.dump
    );
}

#[test]
fn a_type_in_a_block_over_a_name_of_its_scope_names_itself_and_has_parameters() {
    // `Self` is the former applied to the names of the scope, and a declared
    // parameter comes after them (`lang.md` 2.4).
    let out = main(
        "public f = function (T: Type) -> Type {\n\
         \x20   Chain = type { End, Link(value: T, rest: Self) };\n\
         \x20   Pair = type (U: Type) { Both(left: T, right: U) };\n\
         \x20   Pair(Chain)\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Chain"), Some((1, 0)));
    assert_eq!(out.type_of("Pair"), Some((2, 0)));
    assert!(
        out.dump
            .contains("Pair: function (U: Type) -> Type = function (U: Type) { Pair(T, U); }"),
        "{}",
        out.dump
    );
}

#[test]
fn a_type_under_a_binder_that_it_does_not_mention_is_built() {
    let out = main(
        "public f = function (T: Type) -> Type {\n\
         \x20   Color = type { Red };\n\
         \x20   Color\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Color"), Some((0, 0)));
}

// ---- what a definition that failed leaves ----------------------------------

#[test]
fn a_type_that_failed_keeps_its_name_and_has_no_constructor() {
    // The definition keeps a type and no body, so what mentions it is still
    // checked (`lang.md` section 8), and its constructors are in no side
    // table: one of them is an unknown constructor and never a crash.
    let out = main("public Bad = type { C: Natural, Ok };\npublic x: Bad = .Ok;\n");
    assert_eq!(out.codes(), vec!["LUS2001", "LUS2024"]);
    assert_eq!(out.dump, "Bad : Type\nx : Bad\n");
    // The type former is in the signature, with no constructor; nothing in the
    // side tables names one, so `.Ok` is an unknown constructor and no crash.
    assert_eq!(out.type_of("Bad"), Some((0, 0)));
    assert_eq!(out.not_checked, Vec::new());
}

// ---- a type the context was given before the run ---------------------------

// ---- the same input twice --------------------------------------------------

#[test]
fn the_same_input_gives_the_same_text() {
    let text = "public x: Option(Natural) = .Some(value = .Zero);\n\
                public p: Equal(.Successor(.Zero), 1, T = Natural) = .Reflexivity;\n\
                public bad: Natural = .Unit;\n";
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
fn the_dump_of_the_types_of_the_prelude_is_pinned() {
    let out = main("");
    assert_eq!(out.codes(), Vec::<String>::new());
    lus_testkit::snapshot(&snapshot_path("types"), &out.prelude);
}

#[test]
fn the_dump_of_constructors_is_pinned() {
    let out = main(
        "public one: Natural = .Successor(.Zero);\n\
         public list: List(Natural) = .Prepend(head = one, tail = .Nil);\n\
         public empty: ArrayList(Natural, .Zero) = .VNil;\n\
         public two: ArrayList(Natural, .Successor(.Zero)) = .VCons(head = one, tail = .VNil);\n\
         public proof: NaturalLessOrEqual(.Zero, .Successor(.Zero)) = .LessOrEqualStep(.LessOrEqualReflexive);\n\
         public same: one == 1 = .Reflexivity;\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    lus_testkit::snapshot(&snapshot_path("constructors"), &out.dump);
}

#[test]
fn a_constructor_field_that_is_a_function_into_the_type_elaborates() {
    // `Accessible` of the prelude: the field of its one constructor is a function
    // whose result is the type itself at another index. Its result gives every
    // parameter back, so the type has no index of its own.
    let out = main(
        "public Acc = ghost type (T: Type = _, less: function (small: T, big: T) -> ghost Type, x: T) {\n\
         \x20   public Acc(below: function (y: T = _, smaller: less(y, x)) -> Self(less, y)),\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Acc"), Some((3, 0)));
}

// ---- source-dependent forms -------------------------------------------------

#[test]
fn a_constructor_in_a_pattern_takes_the_type_of_the_scrutinee() {
    // The rule in `lang.md` 2.6 answers a constructor by name for the type
    // that is matched.
    let out = main(
        "public f = function (n: Natural) -> Natural {\n\
         \x20   match n { .Zero { .Zero } .Successor(k) { k } }\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_type_whose_field_is_a_tuple_elaborates() {
    let out = main("public Both = type { Both(pair: (a: Natural, b: Natural)) };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.type_of("Both"), Some((0, 0)));
}

// ---- classes and roles ------------------------------------------------------

/// A prelude in the grammar of classes on types, with no stand-in behind any
/// name.
const CLASSES: &str = "public external Heap: linear Type;\npublic external Region: ghost Type;\n";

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
fn a_type_is_an_erased_callee_and_a_parameter_with_a_default_is_implicit() {
    let (codes, roles) = with_classes(
        "Equal = type (T: Type = _, left: T, right: T) { Reflexivity: Self(left, left) };\n",
    );
    assert!(codes.is_empty(), "{codes:?}");
    assert_eq!(
        roles,
        "Equal(T implicit, left positional, right positional)\nEq.Reflexivity()\n"
    );
}

#[test]
fn the_constructors_of_a_type_of_class_zero_are_positional() {
    let (codes, roles) = with_classes(
        "Natural = type { Zero, Successor(predecessor: Self) };\n\
         NaturalLessOrEqual = type (m: Natural, n: Natural) {\n    LessOrEqualReflexive: Self(m, m),\n    LessOrEqualStep(k: Natural = _, rest: Self(m, k)): Self(m, .Successor(k)),\n};\n",
    );
    assert!(codes.is_empty(), "{codes:?}");
    assert!(
        roles.contains("Natural.Successor(predecessor positional)\n"),
        "{roles}"
    );
    assert!(
        roles.contains("NaturalLessOrEqual.LessOrEqualStep(k implicit, rest positional)\n"),
        "{roles}"
    );
}

#[test]
fn the_constructors_of_a_runtime_type_name_their_runtime_fields() {
    let (codes, roles) = with_classes(
        "Natural = type { Zero, Successor(predecessor: Self) };\n\
         Option = type (T: Type) { None, Some(value: T) };\n\
         Pair = type { Pair(h: Heap, n: Natural, g: ghost Heap) };\n",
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
    // `Decision` is structurally `ghost` and declared `free`; `List` holds runtime
    // fields and is declared `ghost`, so its constructors are positional.
    let (codes, roles) = with_classes(
        "Decision = free type (P: ghost Type) { Yes(proof: P), No };\n\
         List = ghost type (T: Type) { Nil, Prepend(head: T, tail: Self(T)) };\n\
         Fd = linear type { Fd(raw: Region) };\n",
    );
    assert!(codes.is_empty(), "{codes:?}");
    assert!(roles.contains("Decision.Yes(proof implicit)\n"), "{roles}");
    assert!(
        roles.contains("List.Prepend(head positional, tail positional)\n"),
        "{roles}"
    );
    assert!(roles.contains("Fd.Fd(raw implicit)\n"), "{roles}");
}

#[test]
fn a_star_before_a_type_with_a_field_of_class_one_is_an_error() {
    let (codes, _) = with_classes("Bad = free type { Bad(h: Heap) };\n");
    assert_eq!(codes, vec!["LUS2018"]);
    // A field of bare `Type` may be `linear` at an instance.
    let (codes, _) = with_classes("Bad = free type (T: Type) { Bad(value: T) };\n");
    assert_eq!(codes, vec!["LUS2018"]);
    let (codes, _) = with_classes("Good = free type (T: free Type) { Good(value: T) };\n");
    assert!(codes.is_empty(), "{codes:?}");
}

#[test]
fn a_default_on_a_runtime_field_is_an_error() {
    let (codes, _) = with_classes(
        "Natural = type { Zero, Successor(predecessor: Self) };\n\
         Box = type { Box(h: Heap, n: Natural = .Zero) };\n",
    );
    assert!(codes.is_empty(), "{codes:?}");
    let (codes, _) = with_classes("Box = type { Box(h: Heap, n: u64 = 3) };\n");
    assert_eq!(codes, vec!["LUS2022"]);
}

#[test]
fn a_top_level_value_of_class_one_is_an_error() {
    let (codes, _) = with_classes("T = linear type { A };\nx: T = .A;\n");
    assert_eq!(codes, vec!["LUS2031"]);
    let (codes, _) = with_classes("T = free type { A };\nx: T = .A;\n");
    assert!(codes.is_empty(), "{codes:?}");
}

#[test]
fn the_builtin_types_and_constructors_are_read_by_the_names_of_the_prelude() {
    // The prelude writes its constructors capitalized, `.Zero` and `.Uninitialized`,
    // and the checker knows them by those names (`lang.md` 2.8, 2.10, 2.11).
    let prelude = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
                   public Unit = free type { public Unit };\n\
                   public Content = ghost type (T: Type) { public Uninitialized, public Initialized(value: T) };\n\
                   public Acc = ghost type (T: Type = _, less: function (small: T, big: T) -> ghost Type, x: T) {\n\
                   \x20   public Acc(below: function (y: T = _, smaller: less(y, x)) -> Self(less, y)),\n\
                   };\n";
    let session = elab_lib::session(&[
        ("lib/prelude.lus", prelude),
        ("main.lus", "x: Natural = .Zero;\n"),
    ]);
    let run = top::elaborate(&session);
    assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
    let known = *run.ctx().cx().signature().builtins();
    for (name, set) in [
        ("zero", known.ctor(Known::PreludeNatCtorZero).is_some()),
        ("successor", known.ctor(Known::PreludeNatCtorSucc).is_some()),
        ("accessible", known.ctor(Known::PreludeAccCtorAcc).is_some()),
        ("content", known.type_con(Known::PreludeContent).is_some()),
        (
            "uninit",
            known.ctor(Known::PreludeContentCtorUninit).is_some(),
        ),
        (
            "before_last",
            known.ctor(Known::PreludeContentCtorInit).is_some(),
        ),
        ("unit", known.type_con(Known::PreludeUnit).is_some()),
    ] {
        assert!(set, "{name}");
    }
}
