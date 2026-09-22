//! Rebinding by path and the record it opens (`lang.md` 2.10).
//!
//! The prelude is written as the source writes it, so that the `type`
//! definitions and the tuple types the tests need are the ones a program
//! would declare. `Vec` is the smallest record with a field that depends on
//! another: `ok` ties `len` to the parameter `n`, so replacing `len` alone
//! makes a whole read fail and replacing both makes the whole come back at
//! another parameter.

mod elab_lib;

use lus_diag::diagnostic::Diagnostic;
use lus_elab::{dump, top};

/// The prelude every test of this file reads.
const PRELUDE: &str = "\
pub Nat = type Nat {
    pub zero;
    pub succ(* pred: Nat);
};

pub Eq = type Eq(T: Type, left: T, right: T) {
    pub refl: Eq(T, left, left);
};

pub Option = type Option(T: Type) {
    pub none;
    pub some(* value: T);
};

pub Bag = type Bag(T: Type) {
    pub bag(* size: Nat);
};

pub Vec = type Vec(T: Type, n: Nat) {
    pub vec(* len: Nat, * items: Bag(T), * ok: Eq(Nat, len, n));
};

pub Box = type Box(T: Type, n: Nat) {
    pub box(* inner: Vec(T, n), * tag: Nat);
};

pub Two = type Two {
    pub one;
    pub two;
};

pub Pair = type Pair(A: Type, B: Type) {
    pub both(* left: A, * right: B);
};

pub Outer = type Outer {
    pub outer(* inner: Pair(Two, Two), * tail: Two);
};

pub Holder = type Holder {
    pub holder(* inner: tuple (* first: Nat, * second: Nat), * tag: Nat);
};

pub axiom four: Nat;
pub axiom five: Nat;
pub axiom four_is_four: Eq(Nat, four, four);
pub axiom a_bag: Bag(Nat);
pub axiom pair: function () -> tuple (* first: Nat, * second: Nat);
pub axiom maybe: function () -> Option(Nat);
";

/// What one run left: the errors and the dump of `main.lus`.
struct Out {
    /// The errors, in the order the run reports them.
    diagnostics: Vec<Diagnostic>,
    /// What `lus dump core` writes for `main.lus`.
    dump: String,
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

    /// The body of the one definition of `main.lus`, without its declared
    /// type, so that a test reads only the term it is about.
    fn body(&self) -> String {
        match self.dump.split_once('\n') {
            Some((_, rest)) => rest.to_string(),
            None => self.dump.clone(),
        }
    }
}

/// `main.lus` with the prelude of this file.
fn main(text: &str) -> Out {
    let session = elab_lib::session(&[("lib/prelude.lus", PRELUDE), ("main.lus", text)]);
    let phase_one: Vec<(String, String)> = session
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    Out {
        diagnostics: run.diagnostics().to_vec(),
        dump,
    }
}

/// A function of one `Vec(Nat, 3)` whose body is the given statements.
fn over_vec(result: &str, body: &str) -> Out {
    let text =
        format!("pub go: function (1 v: Vec(Nat, 3)) -> {result} = function (v) {{\n{body}\n}};\n");
    main(&text)
}

/// A function of one tuple whose body is the given statements.
fn over_tuple(result: &str, body: &str) -> Out {
    let text = format!(
        "pub go: function (1 p: tuple (* first: Nat, * second: Nat)) -> {result} \
         = function (p) {{\n{body}\n}};\n"
    );
    main(&text)
}

/// A function of one `Box(Nat, 3)` whose body is the given statements.
fn over_box(result: &str, body: &str) -> Out {
    let text =
        format!("pub go: function (1 b: Box(Nat, 3)) -> {result} = function (b) {{\n{body}\n}};\n");
    main(&text)
}

// ---- the statement ----------------------------------------------------------

#[test]
fn a_rebind_binds_the_value_and_the_field_reads_it() {
    let out = over_vec("Nat", "    v.len = four;\n    v.len;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (1 v: Vec(Nat, 3)) { { _: Nat = four; _; }; }\n"
    );
}

#[test]
fn a_field_that_was_not_rebound_is_still_the_projection() {
    let out = over_vec("Bag(Nat)", "    v.len = four;\n    v.items;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (1 v: Vec(Nat, 3)) { { _: Nat = four; v.items; }; }\n"
    );
}

#[test]
fn a_second_rebind_of_one_field_hides_the_first() {
    let out = over_vec("Nat", "    v.len = four;\n    v.len = five;\n    v.len;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (1 v: Vec(Nat, 3)) { { _: Nat = four; { _'1: Nat = five; _'1; }; }; }\n"
    );
}

// ---- reading the record whole -----------------------------------------------

#[test]
fn two_fields_that_depend_on_each_other_are_replaced_one_after_the_other() {
    // `ok` ties `len` to the parameter, so the whole comes back at the
    // parameter the new `ok` names (`lang.md` 2.10).
    let out = over_vec(
        "Vec(Nat, four)",
        "    v.len = four;\n    v.ok = four_is_four;\n    v;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (1 v: Vec(Nat, 3)) { { _: Nat = four; \
         { _'1: Eq(Nat, four, four) = four_is_four; \
         vec(Nat, four, _, v.items, _'1); }; }; }\n"
    );
}

#[test]
fn one_field_of_a_pair_that_depends_on_the_other_does_not_fit() {
    let out = over_vec("Vec(Nat, 3)", "    v.len = four;\n    v;");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    assert_eq!(out.field("path"), vec!["v.ok".to_string()]);
}

#[test]
fn a_whole_read_with_nothing_rebound_is_the_variable() {
    let out = over_vec("Vec(Nat, 3)", "    v;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.body(), "go = function (1 v: Vec(Nat, 3)) { v; }\n");
}

// ---- a tuple ----------------------------------------------------------------

#[test]
fn a_tuple_read_whole_in_check_is_the_tuple_of_its_fields_now() {
    let out = over_tuple(
        "tuple (* first: Nat, * second: Nat)",
        "    p.first = four;\n    p;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (1 p: tuple (* first: Nat, * second: Nat)) \
         { { _: Nat = four; (_, p.second); }; }\n"
    );
}

#[test]
fn a_tuple_read_whole_in_infer_takes_its_type_from_nowhere() {
    // A binding with no declared type infers its value, and a tuple has no
    // type of its own (`lang.md` 2.13).
    let out = over_tuple(
        "tuple (* first: Nat, * second: Nat)",
        "    p.first = four;\n    q = p;\n    q;",
    );
    assert_eq!(out.codes(), vec!["LUS2002".to_string()]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used".to_string()]
    );
}

// ---- a path inside a pattern ------------------------------------------------

#[test]
fn a_path_in_a_tuple_pattern_binds_a_variable_and_opens_the_record() {
    let out = over_vec("Nat", "    (a, v.len) = pair();\n    v.len;");
    assert_eq!(out.codes(), Vec::<String>::new());
    // The field is a variable of the branch with no name of the source, and
    // `v.len` after it is that variable.
    assert_eq!(
        out.body(),
        "go = function (1 v: Vec(Nat, 3)) \
         { { _: tuple (* first: Nat, * second: Nat) = pair(); \
         match _ as _'1 return Nat { (a, _'1) => _'1, }; }; }\n"
    );
}

#[test]
fn a_path_in_a_constructor_pattern_binds_a_variable_and_opens_the_record() {
    let out = over_vec("Nat", "    bag(v.len) = a_bag;\n    v.len;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (1 v: Vec(Nat, 3)) { match a_bag as _ return Nat { bag(_) => _, }; }\n"
    );
}

#[test]
fn a_path_that_is_the_whole_pattern_of_a_branch_with_an_else_is_a_catch_all() {
    // A catch-all leaves no constructor for the `else`, which is what a name
    // there gives too (`lang.md` 2.6).
    let path = over_vec(
        "Nat",
        "    v.len = four else {\n        zero => four,\n    };\n    v.len;",
    );
    let name = over_vec(
        "Nat",
        "    x = four else {\n        zero => four,\n    };\n    x;",
    );
    assert_eq!(path.codes(), name.codes());
    assert_eq!(path.codes(), vec!["LUS2003".to_string()]);
}

// ---- what a scope keeps -----------------------------------------------------

#[test]
fn a_rebind_inside_a_branch_is_gone_after_the_match() {
    let out = over_vec(
        "Nat",
        "    n = match four {\n        zero => four,\n        succ(k) => { v.len = k; v.len; },\n    };\n    v.len;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // Outside the branch the field is the projection it always was.
    assert!(out.body().ends_with("v.len; }; }\n"), "{}", out.body());
}

// ---- a nested path ----------------------------------------------------------

#[test]
fn a_nested_rebind_is_read_at_each_depth() {
    let out = over_box("Nat", "    b.inner.len = four;\n    b.inner.len;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (1 b: Box(Nat, 3)) { { _: Nat = four; _; }; }\n"
    );
}

#[test]
fn a_field_beside_a_nested_rebind_is_the_projection_of_the_projection() {
    let out = over_box("Bag(Nat)", "    b.inner.len = four;\n    b.inner.items;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body(),
        "go = function (1 b: Box(Nat, 3)) { { _: Nat = four; b.inner.items; }; }\n"
    );
}

#[test]
fn a_nested_record_read_whole_is_put_together_again() {
    let out = over_box(
        "Vec(Nat, four)",
        "    b.inner.len = four;\n    b.inner.ok = four_is_four;\n    b.inner;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body()
            .contains("vec(Nat, four, _, b.inner.items, _'1);"),
        "{}",
        out.body()
    );
}

#[test]
fn the_record_around_a_nested_rebind_is_put_together_again_too() {
    let out = over_box(
        "Box(Nat, four)",
        "    b.inner.len = four;\n    b.inner.ok = four_is_four;\n    b;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body()
            .contains("box(Nat, four, vec(Nat, four, _, b.inner.items, _'1), b.tag);"),
        "{}",
        out.body()
    );
}

// ---- the errors -------------------------------------------------------------

#[test]
fn a_field_that_does_not_exist_is_no_field() {
    let out = over_vec("Nat", "    v.width = four;\n    v.len;");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["width".to_string()]);
    assert_eq!(
        out.field("fields"),
        vec!["len".to_string(), "items".to_string(), "ok".to_string()]
    );
}

#[test]
fn a_local_that_is_no_record_has_no_field_to_rebind() {
    let out = main(
        "pub go: function (1 n: Nat) -> Nat = function (n) {\n    n.len = four;\n    n;\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("type"), vec!["Nat".to_string()]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn a_type_with_two_constructors_has_no_field_to_rebind() {
    let out = main(
        "pub go: function (1 o: Option(Nat)) -> Option(Nat) = function (o) {\n\
         \x20   o.value = four;\n    o;\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["value".to_string()]);
    assert_eq!(out.field("fields"), Vec::<String>::new());
}

#[test]
fn the_head_of_a_path_has_to_be_a_variable_in_scope() {
    let out = over_vec("Nat", "    w.len = four;\n    v.len;");
    assert_eq!(out.codes(), vec!["LUS1004".to_string()]);
    assert_eq!(out.field("name"), vec!["w".to_string()]);
    assert_eq!(out.field("closest"), vec!["v".to_string()]);
}

#[test]
fn a_path_is_read_only_where_a_binding_takes_one() {
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        (
            "main.lus",
            "pub go: function (1 v: Vec(Nat, 3)) -> Nat = function (v) {\n\
             \x20   match four { v.len => four, };\n};\n",
        ),
    ]);
    let messages: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| diag.message.clone())
        .collect();
    assert_eq!(
        messages,
        vec!["a path rebinds a field, which only a binding does".to_string()]
    );
}

// ---- a scope that opens right after a rebind --------------------------------

/// A function of a `Pair(Two, Two)` and a `Two` whose body is the given
/// statements.
fn over_pair(result: &str, body: &str) -> Out {
    let text = format!(
        "pub go: function (* p: Pair(Two, Two), * t: Two) -> {result} \
         = function (p, t) {{\n{body}\n}};\n"
    );
    main(&text)
}

#[test]
fn a_block_right_after_a_rebind_does_not_take_the_record_with_it() {
    // The record was opened at the depth this block starts at, so it belongs
    // to the scope the block stands in and not to the block.
    let out = over_pair("Two", "    p.left = t;\n    q = { t; };\n    p.left;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().contains("p.left"), "{}", out.body());
}

#[test]
fn a_match_right_after_a_rebind_does_not_take_the_record_with_it() {
    let out = over_pair(
        "Two",
        "    p.left = t;\n    q = match t {\n        one => t,\n        two => t,\n    };\n    p.left;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.body().contains("p.left"), "{}", out.body());
}

#[test]
fn a_whole_read_after_a_match_right_after_a_rebind_still_sees_the_rebind() {
    let out = over_pair(
        "Pair(Two, Two)",
        "    p.left = t;\n    q = match t {\n        one => t,\n        two => t,\n    };\n    p;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("both(Two, Two, _, p.right);"),
        "{}",
        out.body()
    );
}

// ---- a rebind inside a field that was replaced whole ------------------------

/// A function of an `Outer`, a `Pair(Two, Two)` and a `Two`.
fn over_outer(result: &str, body: &str) -> Out {
    let text = format!(
        "pub go: function (* v: Outer, * w: Pair(Two, Two), * t: Two) -> {result} \
         = function (v, w, t) {{\n{body}\n}};\n"
    );
    main(&text)
}

#[test]
fn a_rebind_inside_a_field_that_was_replaced_whole_is_read_at_that_field() {
    let out = over_outer(
        "Two",
        "    v.inner = w;\n    v.inner.left = t;\n    v.inner.left;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(out.body().ends_with("_'1; }; }; }\n"), "{}", out.body());
}

#[test]
fn that_field_read_whole_holds_the_rebind_of_the_field_inside_it() {
    let out = over_outer(
        "Pair(Two, Two)",
        "    v.inner = w;\n    v.inner.left = t;\n    v.inner;",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("both(Two, Two, _'1, _.right);"),
        "{}",
        out.body()
    );
}

#[test]
fn the_record_around_it_holds_the_rebind_of_the_field_inside_it_too() {
    let out = over_outer("Outer", "    v.inner = w;\n    v.inner.left = t;\n    v;");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body()
            .contains("outer(both(Two, Two, _'1, _.right), v.tail);"),
        "{}",
        out.body()
    );
}

// ---- a tuple field read whole through a path --------------------------------

#[test]
fn a_tuple_field_read_whole_in_check_takes_the_type_of_its_place() {
    let out = main(
        "pub go: function (1 h: Holder) -> tuple (* first: Nat, * second: Nat) \
         = function (h) {\n    h.inner.first = four;\n    h.inner;\n};\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.body().contains("(_, h.inner.second);"),
        "{}",
        out.body()
    );
}

#[test]
fn a_tuple_field_read_whole_in_infer_still_takes_its_type_from_nowhere() {
    let out = main(
        "pub go: function (1 h: Holder) -> tuple (* first: Nat, * second: Nat) \
         = function (h) {\n    h.inner.first = four;\n    q = h.inner;\n    q;\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS2002".to_string()]);
    assert_eq!(
        out.field("reason"),
        vec!["a tuple takes its type from where it is used".to_string()]
    );
}

// ---- what an unreachable branch names ---------------------------------------

#[test]
fn an_unreachable_branch_after_a_path_names_the_whole_path() {
    let out = main(
        "pub go: function (* p: Pair(Two, Two), * o: Two) -> Two = function (p, o) {\n\
         \x20   p.right = o else {\n        one => o,\n    };\n    p.right;\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS2003".to_string()]);
    assert_eq!(out.field("covered_by"), vec!["p.right".to_string()]);
}

#[test]
fn a_path_on_a_name_of_a_module_is_still_a_name_and_a_field() {
    // The head of the path is a module, so `prelude.a_bag` is a name and the
    // field is read off it.
    let out = main("pub size: Nat = prelude.a_bag.size;\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.body(), "size = a_bag.size\n");
}

// ---- a path on a pointer or on a permission ---------------------------------

/// The two names of `memory.lus` the checker knows: a record in memory is
/// reached through a pointer and a permission (`lang.md` 2.10).
const MEMORY: &str = "\
pub extern Ptr: function (T: Type) -> Type;
pub axiom CellPerm: function (T: Type) -> Type;
";

/// `main.lus` with the prelude of this file and that `memory` module.
fn with_memory(text: &str) -> Out {
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/memory.lus", MEMORY),
        ("main.lus", text),
    ]);
    let phase_one: Vec<(String, String)> = session
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    Out {
        diagnostics: run.diagnostics().to_vec(),
        dump,
    }
}

#[test]
fn a_read_of_a_field_of_a_pointer_is_not_built_yet() {
    // Reading a field through a pointer needs the layout rules of
    // `lang.md` 3.3, which the checker does not decide yet.
    let out = with_memory(
        "import memory (Ptr);\n\
         pub axiom node: Ptr(Nat);\n\
         pub first: Nat = node.size;\n",
    );
    assert_eq!(out.codes(), vec!["LUS9001".to_string()]);
    assert_eq!(out.field("what"), vec!["a path on a pointer".to_string()]);
}

#[test]
fn a_rebind_of_a_field_of_a_permission_is_not_built_yet() {
    let out = with_memory(
        "import memory (CellPerm);\n\
         pub go: function (1 perm: CellPerm(Nat)) -> Nat = function (perm) {\n\
         \x20   perm.size = four;\n    four;\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS9001".to_string()]);
    assert_eq!(
        out.field("what"),
        vec!["a path on a permission".to_string()]
    );
}
