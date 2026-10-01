//! The spellings of `lang.md` 2.1 that name a lend, a key, a write and an
//! array: each one elaborates where the checker has its rule, and is LUS9001
//! with the name of what it waits for where it is not built. A binding of a
//! name in scope is LUS2032, since a change is a write (`lang.md` 2.7).

mod elab_lib;

use elab_lib::{Out, PRELUDE, files};

/// The prelude of this file: the one every test has, and the record types the
/// writes below need.
const RECORDS: &str = "\
pub extern Nat: 0 Type;
pub extern Unit: * Type;
pub Pair = * type { pub Pair(first: Nat, second: Nat) };
pub Outer = * type { pub Outer(inner: Pair, tail: Nat) };
pub extern four: Nat;
pub extern five: Nat;
";

/// `main.lus` over the prelude of [`RECORDS`].
fn with_records(text: &str) -> Out {
    files(&[("lib/prelude.lus", RECORDS), ("main.lus", text)])
}

/// The code and the `what` of every error of a run.
fn owed(out: &Out) -> Vec<(String, String)> {
    out.diagnostics
        .iter()
        .map(|diag| {
            let what = elab_lib::field(diag, "what").join(",");
            (diag.code.to_string(), what)
        })
        .collect()
}

fn one(code: &str, what: &str) -> Vec<(String, String)> {
    vec![(code.to_string(), what.to_string())]
}

/// The code and the message of every error of a run.
fn messages(out: &Out) -> Vec<(String, String)> {
    out.diagnostics
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect()
}

/// What a lend is refused as where the prelude has no `Place`.
const NO_PLACE: &str = "a lend in a library with no `Place`";

/// The definitions of a dump, without the roles the header of a function
/// writes, so that two spellings of one program compare.
fn defined(out: &Out) -> String {
    out.dump.clone()
}

// ---- Ref and Mut ------------------------------------------------------------

#[test]
fn a_reader_of_a_type_at_the_head_of_a_binder_is_the_lend_ref_writes() {
    // A prelude with no `Place` has no type for the cell a lend names.
    let new = files(&[(
        "main.lus",
        "pub f = function (x: Ref Nat) -> Nat { .zero };\n",
    )]);
    assert_eq!(owed(&new), one("LUS9001", NO_PLACE));
}

#[test]
fn a_writer_of_a_type_is_the_lend_mut_writes_with_its_result() {
    let new = files(&[(
        "main.lus",
        "pub f = function (x: Mut Nat -> Nat) -> Nat { .zero };\n",
    )]);
    assert_eq!(owed(&new), one("LUS9001", NO_PLACE));
    let plain = files(&[(
        "main.lus",
        "pub f = function (x: Mut Nat) -> Nat { .zero };\n",
    )]);
    assert_eq!(owed(&plain), one("LUS9001", NO_PLACE));
}

#[test]
fn a_mark_on_a_lend_is_read_before_the_lend() {
    for (written, code) in [
        ("1 Mut Nat", "LUS2018"),
        ("* Ref Nat", "LUS2018"),
        ("0 Ref Nat", "LUS9001"),
    ] {
        let out = files(&[(
            "main.lus",
            &format!("pub f = function (x: {written}) -> Nat {{ .zero }};\n"),
        )]);
        assert_eq!(out.codes(), vec![code.to_string()], "{written}");
    }
}

#[test]
fn a_lend_whose_operand_is_a_cell_needs_a_prelude_with_places() {
    let cell = NO_PLACE;
    for binder in [
        // A value: its type is not a sort.
        "p: Pair, q: Ref p.first",
        "p: Pair, q: Mut p.first",
        // A path with a step that reaches a cell.
        "p: Pair, q: Ref p.deref",
        "p: Pair, q: Mut p.deref -> Pair",
        "p: Pair, q: Ref p.first[0]",
    ] {
        let out = with_records(&format!(
            "pub f = function ({binder}) -> Nat {{ .zero }};\n"
        ));
        assert_eq!(owed(&out), one("LUS9001", cell), "{binder}");
    }
}

#[test]
fn a_lend_of_a_type_a_parameter_names_is_the_lend_of_a_type() {
    let out = with_records("pub f = function (T: Type, x: Ref T) -> Nat { .zero };\n");
    assert_eq!(owed(&out), one("LUS9001", NO_PLACE));
}

#[test]
fn a_reader_of_static_data_needs_a_prelude_with_places() {
    let out = with_records("pub f = function (x: Ref Const Nat) -> Nat { .zero };\n");
    assert_eq!(owed(&out), one("LUS9001", NO_PLACE));
}

// ---- Const ------------------------------------------------------------------

#[test]
fn a_constant_at_the_head_of_a_binder_is_a_key() {
    let new = with_records("pub f = function (n: Const Nat, m: Nat) -> Nat { n };\n");
    assert_eq!(owed(&new), Vec::new());
}

#[test]
fn a_constant_in_a_tuple_field_is_a_key_too() {
    let new = with_records("pub f = function (p: (n: Const Nat, m: Nat)) -> Nat { p.m };\n");
    assert_eq!(owed(&new), Vec::new());
}

#[test]
fn a_mark_on_a_key_is_an_error() {
    let new = with_records("pub f = function (n: 0 Const Nat) -> Nat { .zero };\n");
    assert_eq!(owed(&new).len(), 1);
}

#[test]
fn a_constant_result_marks_the_function_and_the_declaration_elaborates() {
    let out = with_records(
        "pub extern token: function () -> Const Nat;\n\
         pub extern close: function (n: Const Nat) -> Const Unit;\n",
    );
    assert_eq!(owed(&out), Vec::new());
    // The type of what it gives is the type under the `Const`.
    let plain = with_records("pub extern token: function () -> Nat;\n");
    let marked = with_records("pub extern token: function () -> Const Nat;\n");
    assert_eq!(defined(&plain), defined(&marked));
}

#[test]
fn a_definition_with_a_constant_result_is_marked_too() {
    let out = with_records(
        "pub make = function (n: Const Nat) -> Const Nat { n };\n\
         pub user = function () -> Nat { make(four) };\n",
    );
    assert_eq!(
        owed(&out),
        one("LUS9001", "a function with a `const` result")
    );
}

#[test]
fn a_call_of_a_function_with_a_constant_result_is_not_built_yet() {
    let out = with_records(
        "pub extern token: function () -> Const Nat;\n\
         pub f = function () -> Nat { token() };\n",
    );
    assert_eq!(
        owed(&out),
        one("LUS9001", "a function with a `const` result")
    );
}

#[test]
fn a_function_with_a_plain_result_is_called_as_before() {
    let out = with_records(
        "pub extern token: function () -> Nat;\n\
         pub f = function () -> Nat { token() };\n",
    );
    assert_eq!(owed(&out), Vec::new());
}

#[test]
fn a_constant_of_a_lend_or_away_from_a_binder_is_not_built_yet() {
    // The type of a computed value stands at the head of a binder's type or
    // of a result and nowhere else (`lang.md` 2.15), in both spellings.
    for text in [
        "pub Fixed = Const Nat;\n",
        "pub Fixed = const Nat;\n",
        "pub f = function (x: Const Const Nat) -> Nat { .zero };\n",
        "pub f = function (x: const Const Nat) -> Nat { .zero };\n",
    ] {
        assert_eq!(owed(&with_records(text)), one("LUS2018", ""), "{text}");
    }
    let of_a_lend = "`const` before the type of a lend";
    for text in [
        "pub f = function (x: Const Ref Nat) -> Nat { .zero };\n",
        "pub f = function (x: Const Mut Nat) -> Nat { .zero };\n",
        "pub f = function (x: const Ref Nat) -> Nat { .zero };\n",
    ] {
        assert_eq!(
            owed(&with_records(text)),
            one("LUS9001", of_a_lend),
            "{text}"
        );
    }
    let not_computed =
        "a binding of type `const T` whose value is neither written `const e` nor a value form";
    for text in [
        "pub f = function (x: Nat) -> Nat { y: Const Nat = x; y };\n",
        "pub f = function (x: Nat) -> Nat { y: const Nat = x; y };\n",
    ] {
        assert_eq!(
            owed(&with_records(text)),
            one("LUS9001", not_computed),
            "{text}"
        );
    }
}

// ---- .deref -----------------------------------------------------------------

#[test]
fn a_deref_is_read_where_val_is_and_no_type_has_the_field() {
    let new = with_records("pub f = function (p: Pair) -> Nat { p.deref };\n");
    let old = with_records("pub f = function (p: Pair) -> Nat { p.val };\n");
    assert_eq!(new.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(old.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(new.field("name"), vec!["deref".to_string()]);
    assert_eq!(new.field("type"), old.field("type"));
    // The error points at the step.
    let span = new.only().loc.span;
    let text = "pub f = function (p: Pair) -> Nat { p.deref };\n";
    assert_eq!(&text[span.start as usize..span.end as usize], "deref");
}

#[test]
fn a_deref_under_a_field_is_read_as_a_step_of_the_path() {
    let out = with_records("pub f = function (p: Pair) -> Nat { p.deref.first };\n");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(out.field("name"), vec!["deref".to_string()]);
}

// ---- mut path = e; ----------------------------------------------------------

#[test]
fn a_write_to_a_local_is_the_rebinding_of_its_name() {
    let new = with_records("pub f = function (n: Nat) -> Nat { mut n = four; n };\n");
    let old = with_records("pub f = function (n: Nat) -> Nat { n = four; n };\n");
    assert_eq!(owed(&new), Vec::new());
    assert_eq!(
        messages(&old),
        vec![(
            "LUS2032".to_string(),
            "`n` already exists: write `mut n = e`".to_string()
        )]
    );
}

#[test]
fn a_write_reads_the_name_it_replaces_in_its_value() {
    let new =
        with_records("pub f = function (n: u64, m: u64) -> u64 { mut n = m; mut n = n; n };\n");
    let old = with_records("pub f = function (n: u64, m: u64) -> u64 { n = m; n = n; n };\n");
    assert_eq!(owed(&new), Vec::new());
    assert_eq!(
        messages(&old),
        vec![(
            "LUS2032".to_string(),
            "`n` already exists: write `mut n = e`".to_string()
        )]
    );
}

#[test]
fn a_write_to_a_local_is_scoped_to_its_block() {
    let new = with_records("pub f = function (n: Nat) -> Nat { { mut n = four; n }; n };\n");
    let old = with_records("pub f = function (n: Nat) -> Nat { { n = four; n }; n };\n");
    assert_eq!(owed(&new), Vec::new());
    assert_eq!(
        messages(&old),
        vec![(
            "LUS2032".to_string(),
            "`n` already exists: write `mut n = e`".to_string()
        )]
    );
}

#[test]
fn a_write_of_a_record_local_is_the_rebinding_of_its_name() {
    let new = with_records(
        "pub f = function (p: Pair) -> Pair { mut p = Pair.Pair(first = four, second = five); p };\n",
    );
    let old = with_records(
        "pub f = function (p: Pair) -> Pair { p = Pair.Pair(first = four, second = five); p };\n",
    );
    assert_eq!(owed(&new), Vec::new());
    assert_eq!(
        messages(&old),
        vec![(
            "LUS2032".to_string(),
            "`p` already exists: write `mut p = e`".to_string()
        )]
    );
}

/// The prelude and the machine an operator needs, written as the library
/// writes them, with the bound on a sum weakened to one that always holds:
/// what is read here is where the binding goes.
const OPERATOR_PRELUDE: &str = "\
pub Nat = type { pub Zero, pub Succ(pred: Self) };
pub Unit = * type { pub Unit };
pub Empty = type { };
pub Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };
pub Le = type (m: Nat, n: Nat) { pub Same: Self(m, m) };
pub Lt = function (m: Nat, n: Nat) -> Type { Le(m, n) };
pub Dec = * type (P: 0 Type) { pub Yes(proof: P), pub No(refutation: Not(P)) };
pub extern add: function (a: Nat, b: Nat) -> Nat;
pub extern sub: function (a: Nat, b: Nat) -> Nat;
pub extern half: function (n: Nat) -> Nat;
";

/// The externs of the operators, with the shapes `machine.lus` gives them.
const OPERATOR_MACHINE: &str = "\
pub extern u64: * Type;
pub extern nat: function (x: u64) -> Nat;
pub extern lt_u64: function (a: u64, b: u64) -> Dec(Lt(nat(a), nat(b)));
pub extern eq_u64: function (a: u64, b: u64) -> Dec(Eq(a, b));
pub extern add_u64: function (a: u64, b: u64, no_overflow: Le(nat(a), add(nat(a), nat(b))))
    -> (sum: u64, eq: Eq(nat(sum), add(nat(a), nat(b))));
pub extern sub_u64: function (a: u64, b: u64, no_underflow: Le(nat(b), nat(a)))
    -> (diff: u64, eq: Eq(nat(diff), sub(nat(a), nat(b))));
pub extern half_u64: function (x: u64) -> (h: u64, eq: Eq(nat(h), half(nat(x))));
";

/// One file over the prelude and the machine of an operator.
fn with_operators(text: &str) -> Out {
    elab_lib::as_written(&[
        ("lib/prelude.lus", OPERATOR_PRELUDE),
        ("lib/machine.lus", OPERATOR_MACHINE),
        ("main.lus", text),
    ])
}

#[test]
fn a_write_of_an_operator_binds_the_name_and_a_binding_of_it_is_refused() {
    let text = |spelling: &str| {
        format!("pub f = function (a: u64, b: u64) -> u64 {{ {spelling}b = a + b; b }};\n")
    };
    let new = with_operators(&text("mut "));
    let old = with_operators(&text(""));
    assert_eq!(owed(&new), Vec::new());
    assert!(new.dump.contains("(b'1, eq)"), "{}", new.dump);
    assert_eq!(
        messages(&old),
        vec![(
            "LUS2032".to_string(),
            "`b` already exists: write `mut b = e`".to_string()
        )]
    );
}

#[test]
fn a_write_of_an_operator_to_a_name_that_is_not_there_is_an_unknown_name() {
    let out = with_operators("pub f = function (a: u64) -> u64 { mut z = a + a; z };\n");
    assert_eq!(out.codes(), vec!["LUS1004".to_string()]);
}

#[test]
fn a_write_to_a_field_opens_the_record() {
    let new = with_records("pub f = function (p: Pair) -> Nat { mut p.first = four; p.first };\n");
    assert_eq!(owed(&new), Vec::new());
}

#[test]
fn a_write_to_a_field_of_a_field_is_read_at_each_depth() {
    let new = with_records(
        "pub f = function (o: Outer) -> Outer {\n\
         mut o.inner.first = four;\n\
         mut o.tail = five;\n\
         o\n\
         };\n",
    );
    assert_eq!(owed(&new), Vec::new());
}

#[test]
fn a_write_to_a_field_that_is_no_field_says_so() {
    let new = with_records("pub f = function (p: Pair) -> Nat { mut p.third = four; four };\n");
    assert_eq!(new.codes(), vec!["LUS2011".to_string()]);
}

#[test]
fn a_write_through_a_deref_of_a_record_has_no_cell_to_write() {
    let new = with_records("pub f = function (p: Pair) -> Nat { mut p.deref = four; four };\n");
    assert_eq!(new.codes(), vec!["LUS2011".to_string()]);
    assert_eq!(new.field("name"), vec!["deref".to_string()]);
}

#[test]
fn a_write_through_an_index_of_what_is_no_array_is_refused() {
    let new = with_records("pub f = function (p: Pair) -> Nat { mut p.first[0] = four; four };\n");
    assert_eq!(new.codes(), vec!["LUS2011".to_string()]);
}

#[test]
fn a_write_to_a_name_that_is_not_in_scope_is_an_unknown_name() {
    let out = with_records("pub f = function () -> Nat { mut z = four; z };\n");
    assert_eq!(out.codes().len(), 1);
    assert_ne!(out.codes(), vec!["LUS9001".to_string()]);
}

#[test]
fn a_write_to_a_name_that_is_not_a_local_is_not_built_yet() {
    let out = with_records("pub f = function () -> Nat { mut four = five; four };\n");
    assert_eq!(owed(&out), one("LUS9001", "a write to what is not a local"));
}

// ---- Array ------------------------------------------------------------------

/// The prelude of this file, declaring the former of arrays as the library
/// does.
fn with_array(text: &str) -> Out {
    let prelude = format!("{PRELUDE}pub extern Array: function (T: 1 Type, n: Nat) -> 1 Type;\n");
    files(&[("lib/prelude.lus", &prelude), ("main.lus", text)])
}

#[test]
fn an_array_type_is_the_term_of_an_array() {
    let out = with_array("pub f = function (a: Array(u64, .zero)) -> Array(u64, .zero) { a };\n");
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(
        out.dump.contains("Array(u64, zero)"),
        "the dump does not hold an array term:\n{}",
        out.dump
    );
}

#[test]
fn two_array_types_of_one_element_and_one_length_are_one_type() {
    let out = with_array(
        "pub g = function (a: Array(u64, .zero)) -> u64 { 0 };\n\
         pub f = function (a: Array(u64, .zero)) -> u64 { g(a) };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn two_array_types_of_lengths_that_differ_are_two_types() {
    let out = with_array(
        "pub g = function (a: Array(u64, .succ(.zero))) -> u64 { 0 };\n\
         pub f = function (a: Array(u64, .zero)) -> u64 { g(a) };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}

#[test]
fn an_array_type_takes_a_type_and_a_number() {
    let out = with_array("pub f = function (a: Array(u64, u64)) -> u64 { 0 };\n");
    assert_eq!(out.codes().len(), 1);
}

#[test]
fn a_prelude_that_declares_no_array_leaves_the_name_unknown() {
    let out = files(&[(
        "main.lus",
        "pub f = function (a: Array(u64, .zero)) -> u64 { 0 };\n",
    )]);
    assert_eq!(out.codes().len(), 1);
}

#[test]
fn an_array_declared_outside_the_prelude_is_no_array_term() {
    let out = files(&[(
        "main.lus",
        "pub extern Array: function (T: 1 Type, n: Nat) -> 1 Type;\n\
         pub f = function (a: Array(u64, .zero)) -> u64 { 0 };\n",
    )]);
    assert_eq!(out.codes(), Vec::<String>::new());
    assert!(!out.dump.contains("[u64;"), "{}", out.dump);
}

// ---- a tuple type of one field ----------------------------------------------

#[test]
fn a_tuple_type_of_one_field_is_a_tuple_type() {
    let one_field = with_records("pub f = function (p: (x: u64)) -> u64 { p.x };\n");
    assert_eq!(owed(&one_field), Vec::new());
    let two_fields = with_records("pub f = function (p: (x: u64, y: u64)) -> u64 { p.x };\n");
    assert_eq!(owed(&two_fields), Vec::new());
    assert!(one_field.dump.contains("(x: u64)"), "{}", one_field.dump);
}

#[test]
fn a_tuple_value_of_one_field_is_by_name() {
    let out = with_records("pub f = function (n: u64) -> (x: u64) { (x = n) };\n");
    assert_eq!(owed(&out), Vec::new());
}

#[test]
fn a_pattern_of_one_field_takes_the_field_apart() {
    let out = with_records("pub f = function (p: (x: u64)) -> u64 { (x = y) = p; y };\n");
    assert_eq!(owed(&out), Vec::new());
}

#[test]
fn a_tuple_type_of_one_field_is_a_type_of_its_own() {
    let out = with_records("pub f = function (p: (x: u64)) -> u64 { p };\n");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}

#[test]
fn a_tuple_type_of_one_field_may_be_erased() {
    let out = with_records("pub f = function (p: 0 (x: Nat)) -> Nat { p.x };\n");
    assert_eq!(owed(&out), Vec::new());
}

// ---- no shadowing, writes in branches ----------------------------------------

#[test]
fn a_name_of_a_pattern_already_in_scope_is_refused() {
    let out = with_records(
        "pub f = function (p: Pair, first: Nat) -> Nat { .Pair(first, second) = p; second };\n",
    );
    assert_eq!(
        messages(&out),
        vec![(
            "LUS2032".to_string(),
            "`first` already exists: write `mut first = e`".to_string()
        )]
    );
}

#[test]
fn a_write_in_a_branch_that_nothing_reads_after_is_read() {
    let out = with_records(
        "pub f = function (n: Nat, q: Pair) -> Nat {\n\
         k = n;\n\
         r = match q { .Pair(first = a, second = b) { mut k = a; k } };\n\
         r\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_write_in_a_block_of_a_branch_that_the_block_reads_after_leaves_the_match() {
    let out = with_records(
        "pub f = function (n: Nat, q: Pair) -> Nat {\n\
         k = n;\n\
         r = match q { .Pair(first = a, second = b) { j = { mut k = a; b }; j } };\n\
         k\n\
         };\n",
    );
    assert_eq!(owed(&out), Vec::new());
}

#[test]
fn a_write_to_a_local_of_the_branch_is_read() {
    let out = with_records(
        "pub f = function (q: Pair) -> Nat {\n\
         k = match q { .Pair(first = a, second = b) { j = a; mut j = b; j } };\n\
         k\n\
         };\n",
    );
    assert_eq!(owed(&out), Vec::new());
}

// ---- a tuple of one field -----------------------------------------------------

#[test]
fn a_tuple_of_one_erased_field_is_written_by_name() {
    let out = with_records(
        "pub f = function (n: Nat) -> (x: Nat) { (x = n) };\n\
         pub g = function (p: (x: Nat)) -> Nat { (x = m) = p; m };\n\
         pub h = function (n: Nat) -> Nat { t: (x: Nat) = (x = n); t.x };\n",
    );
    assert_eq!(owed(&out), Vec::new());
}
