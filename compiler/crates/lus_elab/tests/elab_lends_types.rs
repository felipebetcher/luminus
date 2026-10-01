//! Lends as values and as types, their cells and their twins (`lang.md` 2.10
//! and 4.6), against the real prelude and machine of `std/`, a `memory` that
//! declares the pointer as the library does, and an `effects` with the host
//! and the strings.

mod elab_lib;

use elab_lib::Out;

/// The prelude of the library.
const PRELUDE: &str = include_str!("../../../../std/prelude.lus");

/// The machine module of the library.
const MACHINE: &str = include_str!("../../../../std/machine.lus");

/// `memory` as far as a cell needs it: the regions and the pointer.
const MEMORY: &str = "\
pub extern Region: 0 Type;
pub extern heap: Region;
pub extern static: Region;
pub extern stack: Region;
pub extern Ptr: function (T: 1 Type, id: Region = heap) -> 1 Type;
";

/// `effects` as far as a lend needs it: the host, a token, and the strings.
const EFFECTS: &str = "\
pub extern Host: 1 Type;
pub extern Str: * Type;
pub extern puts: function (host: Ref Host, text: Ref Str);
";

/// The records and the externs the tests use.
const HEADER: &str = "\
(Ptr, static) = std.memory;
(Host, Str, puts) = std.effects;

pub Node = type { pub Node(item: u64, next: u64) };
pub extern Token: 1 Type;
";

/// `main.lus` over the library's prelude and machine and those modules.
fn run(text: &str) -> Out {
    let main = format!("{HEADER}\n{text}");
    lus_testkit::with_big_stack(move || {
        elab_lib::as_written(&[
            ("lib/prelude.lus", PRELUDE),
            ("lib/machine.lus", MACHINE),
            ("lib/memory.lus", MEMORY),
            ("lib/effects.lus", EFFECTS),
            ("main.lus", &main),
        ])
    })
}

/// The code and the message of every error of a run: of the elaborator,
/// and of the passes over the core it made.
fn messages(out: &Out) -> Vec<(String, String)> {
    out.diagnostics
        .iter()
        .chain(out.passes.iter())
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect()
}

/// The codes of every error of a run.
fn codes(out: &Out) -> Vec<String> {
    messages(out).into_iter().map(|(code, _)| code).collect()
}

/// Asserts that a run has no error.
fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(messages(&out), Vec::new(), "{text}");
}

/// Asserts that a run has exactly one error, of that code, and gives its
/// message.
fn refused(text: &str, code: &str) -> String {
    let out = run(text);
    let found = messages(&out);
    assert_eq!(codes(&out), vec![code.to_string()], "{text}\n{found:?}");
    found
        .into_iter()
        .next()
        .map(|(_, message)| message)
        .unwrap_or_default()
}

// ---- a twin rebound, read by the pass over closed computations ---------------

#[test]
fn a_comparison_of_a_cell_written_before_it_is_matched() {
    accepted(
        "pub f = function (q: Ptr(u64), one: u64) -> (q: Ptr(u64), r: u64) {
    mut q.deref = 3;
    c = q.deref == 3;
    r: u64 = match c {
        .Yes(proof = e) { one }
        .No(refutation = r) { one }
    };
    (q, r)
};
",
    );
}

#[test]
fn a_comparison_of_a_cell_matched_where_no_value_is_asked_is_an_error() {
    refused(
        "pub f = function (q: Ptr(u64), one: u64) -> (q: Ptr(u64), r: u64) {
    mut q.deref = 3;
    c = q.deref == 3;
    r: u64 = match c {
        .Yes(proof = e) { one }
        .No(refutation = r) { one }
    };
    (q, one)
};
",
        "LUS2020",
    );
}

// ---- a result that states what a pointer points to --------------------------

#[test]
fn a_result_states_the_content_of_its_pointer() {
    accepted(
        "pub f = function (p: Ptr(Node), v: Node) -> (p: Ptr(Node), w: Eq(p.deref, .Init(v))) {
    mut p.deref = v;
    (p, w = .Refl)
};
",
    );
}

#[test]
fn a_result_that_states_another_content_is_an_error() {
    refused(
        "pub f = function (p: Ptr(u64), v: u64) -> (p: Ptr(u64), w: Eq(p.deref, .Init(3))) {
    mut p.deref = v;
    (p, w = .Refl)
};
",
        "LUS2001",
    );
}

#[test]
fn a_pattern_on_a_result_binds_the_twin_of_its_pointer() {
    accepted(
        "pub extern g: function (v: u64) -> (p: Ptr(u64), w: Eq(p.deref, .Init(v)));
pub extern h: function (p: Ptr(u64)) -> u64;
pub f = function (v: u64) -> u64 {
    (p, w = w) = g(v);
    now: Eq(p.deref, .Init(v)) = w;
    x = p.deref;
    h(p)
};
",
    );
}

#[test]
fn a_pattern_on_a_result_knows_no_other_content() {
    refused(
        "pub extern g: function (v: u64) -> (p: Ptr(u64), w: Eq(p.deref, .Init(v)));
pub f = function (v: u64) -> Ptr(u64) {
    (p, w = w) = g(v);
    bad: Eq(p.deref, .Init(3)) = w;
    p
};
",
        "LUS2001",
    );
}

// ---- a stated content passed to a callee ---------------------------------------

#[test]
fn a_stated_content_is_passed_to_a_callee() {
    accepted(
        "pub set = function (p: Ptr(Node), v: Node, full: Eq(p.deref, .Init(v))) -> Ptr(Node) { p };
pub f = function (p: Ptr(Node), v: Node, full: Eq(p.deref, .Init(v))) -> Ptr(Node) {
    set(p, v, full = full)
};
",
    );
}

#[test]
fn a_stated_content_of_another_cell_is_an_error() {
    refused(
        "pub set = function (p: Ptr(u64), v: u64, full: Eq(p.deref, .Init(v))) -> Ptr(u64) { p };
pub f = function (p: Ptr(u64), q: Ptr(u64), v: u64, full: Eq(q.deref, .Init(v))) -> (p: Ptr(u64), q: Ptr(u64)) {
    (p = set(p, v, full = full), q)
};
",
        "LUS2001",
    );
}

// ---- lends as values -------------------------------------------------------------

#[test]
fn a_lend_of_a_local_reads_it() {
    accepted(
        "pub f = function (x: u64) -> u64 {
    r = ref x;
    r.deref
};
",
    );
}

#[test]
fn a_lend_of_a_lend_is_a_lend_of_the_variable_that_holds_it() {
    accepted(
        "pub f = function (x: u64) -> u64 {
    r = ref x;
    rr = ref r;
    rr.deref.deref
};
",
    );
}

#[test]
fn a_lend_of_a_literal_needs_an_owner() {
    let message = refused(
        "pub f = function (x: u64) -> u64 {
    r = ref 3;
    x
};
",
        "LUS4015",
    );
    assert!(message.contains("needs an owner"), "{message}");
}

#[test]
fn a_lend_of_a_call_needs_an_owner() {
    refused(
        "pub g = function (x: u64) -> u64 { x };
pub f = function (x: u64) -> u64 {
    r = ref g(x);
    x
};
",
        "LUS4015",
    );
}

#[test]
fn a_lend_of_a_ghost_needs_an_owner() {
    refused(
        "pub f = function (x: 0 u64, y: u64) -> u64 {
    r = ref x;
    y
};
",
        "LUS4015",
    );
}

#[test]
fn a_writer_of_a_reader_is_an_error() {
    let message = refused(
        "pub f = function (r: Ref u64) -> u64 {
    w = mut r.deref;
    0
};
",
        "LUS4015",
    );
    assert!(message.contains("`r` is a reader"), "{message}");
}

#[test]
fn a_writer_of_a_local_is_a_lend_of_its_cell() {
    accepted(
        "pub f = function (x: u64) -> u64 {
    w = mut x;
    0
};
",
    );
}

// ---- lend types --------------------------------------------------------------------

#[test]
fn a_reader_parameter_takes_a_lend_of_any_cell_of_its_content() {
    accepted(
        "pub get = function (v: Ref Node) -> u64 { v.item };
pub f = function (n: Node) -> u64 {
    get(v = ref n)
};
",
    );
}

#[test]
fn a_reader_passed_on_bare_is_copied() {
    accepted(
        "pub get = function (v: Ref Node) -> u64 { v.item };
pub f = function (r: Ref Node) -> u64 {
    a = get(v = r);
    b = get(v = r);
    a
};
",
    );
}

#[test]
fn a_reader_held_in_a_local_is_passed_on() {
    accepted(
        "pub get = function (v: Ref Node) -> u64 { v.item };
pub f = function (n: Node) -> u64 {
    r = ref n;
    get(v = r)
};
",
    );
}

#[test]
fn a_reader_of_another_content_is_an_error() {
    refused(
        "pub get = function (v: Ref Node) -> u64 { v.item };
pub f = function (n: u64) -> u64 {
    get(v = ref n)
};
",
        "LUS2001",
    );
}

#[test]
fn a_binding_of_a_lend_type_takes_the_cell_of_its_value() {
    accepted(
        "pub f = function (x: u64) -> u64 {
    r: Ref u64 = ref x;
    r.deref
};
",
    );
}

#[test]
fn a_lend_type_that_names_a_cell_is_that_cell() {
    accepted(
        "pub f = function (x: u64) -> u64 {
    r: Ref x = ref x;
    r.deref
};
",
    );
}

#[test]
fn a_lend_of_another_cell_than_the_type_names_is_an_error() {
    refused(
        "pub f = function (x: u64, y: u64) -> u64 {
    r: Ref y = ref x;
    r.deref
};
",
        "LUS2001",
    );
}

#[test]
fn a_result_that_lends_names_its_cell() {
    let message = refused(
        "pub f = function (x: u64) -> Ref u64 { f(x) };\n",
        "LUS4017",
    );
    assert!(message.contains("names its cell"), "{message}");
}

#[test]
fn a_ghost_reader_alone_has_no_cell() {
    let message = refused(
        "pub f = function (src: 0 Ref u64, x: u64) -> u64 {
    r: Ref src = ref x;
    x
};
",
        "LUS4015",
    );
    assert!(message.contains("write `src.deref`"), "{message}");
}

#[test]
fn a_writer_of_a_constant_is_an_error() {
    refused(
        "pub extern f: function (n: Mut Const u64) -> u64;\n",
        "LUS4015",
    );
}

// ---- steps through a lend ------------------------------------------------------

#[test]
fn a_field_step_goes_through_a_lend() {
    accepted("pub f = function (v: Ref Node) -> u64 { v.item };\n");
}

#[test]
fn a_deref_before_a_field_step_through_a_lend_is_an_error() {
    let message = refused(
        "pub f = function (v: Ref Node) -> u64 { v.deref.item };\n",
        "LUS2011",
    );
    assert!(message.contains("write `v.item`"), "{message}");
}

#[test]
fn a_step_through_a_pointer_the_lend_holds_reads_the_pointee() {
    accepted(
        "pub f = function (p: Ptr(u64)) -> Ptr(u64) {
    r = ref p.deref;
    x = r.deref;
    p
};
",
    );
}

// ---- writers ----------------------------------------------------------------------

#[test]
fn a_writer_parameter_writes_its_cell() {
    accepted("pub set = function (v: Mut u64) { mut v.deref = 3; };\n");
}

#[test]
fn a_writer_parameter_is_full_on_entry() {
    accepted(
        "pub twice = function (v: Mut u64) -> u64 {
    x = v.deref;
    mut v.deref = 3;
    x
};
",
    );
}

#[test]
fn a_writer_of_a_token_is_passed_to_a_call() {
    accepted(
        "pub extern use_token: function (t: Mut Token);
pub f = function (t: Mut Token) {
    use_token(t);
};
",
    );
}

#[test]
fn a_call_leaves_in_a_local_what_the_writer_wrote() {
    accepted(
        "pub set = function (v: Mut u64) -> Eq(v.deref, .Init(3)) {
    mut v.deref = 3;
    .Refl
};
pub f = function (x: u64) -> u64 {
    set(v = mut x);
    x
};
",
    );
}

#[test]
fn a_result_that_names_a_writer_states_what_it_leaves() {
    accepted("pub extern set: function (v: Mut u64) -> Eq(v.deref, .Init(3));\n");
}

#[test]
fn a_result_that_states_another_content_than_the_writer_leaves_is_an_error() {
    refused(
        "pub set = function (v: Mut u64) -> Eq(v.deref, .Init(3)) {
    mut v.deref = 4;
    .Refl
};
",
        "LUS2001",
    );
}

#[test]
fn a_writer_that_changes_its_type_leaves_what_it_promised() {
    accepted(
        "pub Box = type (n: Nat) { pub Box(v: u64) };
pub put = function (n: Nat, b: Mut Box(n) -> Box(.Succ(n))) {
    mut b.deref = .Box(v = 3);
};
pub f = function (x: Box(0)) -> Box(2) {
    b = x;
    put(mut b);
    put(mut b);
    b
};
",
    );
}

#[test]
fn a_writer_that_leaves_another_type_is_an_error() {
    let message = refused(
        "pub Box = type (n: Nat) { pub Box(v: u64) };
pub keep = function (n: Nat, b: Mut Box(n) -> Box(.Succ(n))) { };
",
        "LUS4011",
    );
    assert!(message.contains("`b` leaves with"), "{message}");
}

#[test]
fn a_writer_whose_content_is_moved_out_is_an_error() {
    let message = refused(
        "pub take = function (b: Mut Token) -> Token { b.deref };\n",
        "LUS4011",
    );
    assert!(message.contains("`b`'s cell is not known"), "{message}");
}

#[test]
fn a_writing_call_inside_an_expression_runs_before_its_statement() {
    accepted(
        "pub bump = function (v: Mut u64) -> (old: u64) {
    old = v.deref;
    mut v.deref = 3;
    (old = old)
};
pub f = function (x: u64) -> u64 {
    y: Option((old: u64)) = .Some(value = bump(v = mut x));
    x
};
",
    );
}

#[test]
fn a_writer_passed_on_bare_leaves_what_the_callee_left() {
    accepted(
        "pub set = function (v: Mut u64) -> Eq(v.deref, .Init(3)) {
    mut v.deref = 3;
    .Refl
};
pub g = function (w: Mut u64) -> Eq(w.deref, .Init(3)) {
    set(v = w)
};
",
    );
}

#[test]
fn a_writer_of_a_token_is_passed_to_an_instance_of_a_generic_type() {
    // Every lend has a twin, a token's too, so an extern over a token fits
    // the field over any state (`lang.md` 4.6).
    accepted(
        "pub Alloc = * type { pub Alloc(State: Type, touch: function (state: Mut State)) };
pub extern touch_token: function (state: Mut Token);
pub one: Alloc = .Alloc(touch = touch_token);
",
    );
}

#[test]
fn a_generic_writer_keeps_its_facts() {
    accepted(
        "pub put = function (T: * Type, x: Mut T, v: T) -> Eq(x.deref, .Init(v)) {
    mut x.deref = v;
    .Refl
};
",
    );
}

#[test]
fn a_generic_writer_that_writes_nothing_states_no_new_content() {
    refused(
        "pub put = function (T: * Type, x: Mut T, v: T) -> Eq(x.deref, .Init(v)) { .Refl };\n",
        "LUS2001",
    );
}

// ---- strings and the host --------------------------------------------------------

#[test]
fn a_string_literal_is_a_reader_of_static_data() {
    accepted("pub greeting: Ref Const Str = \"hello\";\n");
}

#[test]
fn a_string_literal_is_passed_to_puts_with_the_host() {
    accepted(
        "main = function (host: Ref Host) {
    puts(host, text = \"hello\");
    puts(host, text = \"world\");
};
",
    );
}

#[test]
fn a_string_literal_is_no_machine_integer() {
    refused("pub bad: u64 = \"hello\";\n", "LUS2001");
}

#[test]
fn a_frozen_reader_of_other_content_is_accepted_here() {
    // It has no emitter: the backend refuses it (`lang.md` 5).
    accepted(
        "pub seven_of = function (x: u64) -> u64 { x };\npub seven: Ref Const u64 = ref const seven_of(x = 7);\n",
    );
}

// ---- a binder given a local names that local's cell ---------------------------

#[test]
fn a_constructor_field_states_the_content_of_the_local_given() {
    accepted(
        "Holds = 0 type (p: Ptr(u64), v: u64) {
    Is(is: Eq(p.deref, .Init(v))): Self(p, v),
};
f = function (p: Ptr(u64), v: u64) -> (p: Ptr(u64), h: 0 Holds(p, v)) {
    mut p.deref = v;
    (p, h = .Is(_))
};
",
    );
}

#[test]
fn a_constructor_field_does_not_state_another_content() {
    refused(
        "Holds = 0 type (p: Ptr(u64), v: u64) {
    Is(is: Eq(p.deref, .Init(v))): Self(p, v),
};
f = function (p: Ptr(u64), v: u64) -> (p: Ptr(u64), h: 0 Holds(p, v)) {
    mut p.deref = 3;
    (p, h = .Is(_))
};
",
        "LUS3002",
    );
}

// ---- messages ----------------------------------------------------------------------

#[test]
fn a_twin_is_written_as_its_cell() {
    let message = refused(
        "pub f = function (p: Ptr(u64)) -> Eq(p.deref, .Init(3)) { .Refl };\n",
        "LUS2001",
    );
    assert!(message.contains("p.deref"), "{message}");
    assert!(!message.contains("`_"), "{message}");
}

// ---- the content discipline and lends in the elaborator ----------------------

/// The records, the pointers and the externs of the content discipline.
const CONTENTS: &str = "\
stack = std.memory.stack;
pub Held = 1 type { pub Held(item: u64) };
pub Two = 1 type { pub Two(len: u64, buf: Ptr(u64)) };
pub Pair = 1 type { pub Pair(count: u64, held: Held) };
pub Sized = 1 type { pub Sized(len: u64, buf: Ptr(Array(u64, nat(len)))) };
pub Fact = 1 type { pub Fact(n: u64, at: Ptr(Array(u64, 4)), ok: Eq(at.deref, [1, 2, 3, 4])) };
pub extern consume: function (h: Held) -> u64;
pub extern make: function (n: u64) -> Held;
pub extern bump: function (h: Held) -> Held;
pub extern free_pair: function (ptr: Ptr(Pair), empty: Eq(ptr.deref, .Uninit));
pub extern free_u64: function (ptr: Ptr(u64), empty: Eq(ptr.deref, .Uninit));
pub extern alloca: function (count: u64) -> Ptr(Array(u64, nat(count)), stack);
";

/// The errors the elaborator alone reports, before the passes over the core.
fn elaborated(text: &str) -> Vec<(String, String)> {
    let out = run(&format!("{CONTENTS}\n{text}"));
    out.diagnostics
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect()
}

/// A run with the records of the content discipline in scope.
fn with_contents(text: &str) -> Out {
    run(&format!("{CONTENTS}\n{text}"))
}

/// The one error the elaborator reports, of that code, and its message.
fn one_error(text: &str, code: &str) -> String {
    let found = elaborated(text);
    assert_eq!(found.len(), 1, "{found:?}");
    let (found_code, message) = found.into_iter().next().unwrap_or_default();
    assert_eq!(found_code, code, "{message}");
    message
}

#[test]
fn a_pattern_on_a_writer_moves_out_the_fields_it_names() {
    let text = "pub f = function (b: Mut Two) {
    .Two(len, buf) = b;
    mut buf.deref = 3;
    mut b.deref = .Two(len, buf);
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
fn a_pattern_on_a_writer_that_leaves_an_owned_field_in_the_cell_reads_none() {
    let text = "pub f = function (b: Mut Two) -> u64 {
    .Two(len) = b;
    len
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
fn a_pattern_on_a_reader_copies_its_copyable_fields() {
    let out = with_contents(
        "pub f = function (r: Ref Node) -> u64 {
    .Node(item, next) = r;
    item
};
",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_pattern_on_a_reader_lends_its_owned_fields() {
    let text = "pub f = function (r: Ref Two) -> u64 {
    .Two(len, buf) = r;
    x = buf.deref;
    len
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
fn a_match_ref_takes_apart_the_record_in_a_cell() {
    let text = "pub f = function (p: Ptr(Node)) -> Ptr(Node) {
    n = match ref p.deref { .Node(item) { item } };
    p
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
fn a_match_mut_moves_out_of_the_cell() {
    let text = "pub f = function (p: Ptr(Pair)) -> u64 {
    match mut p.deref { .Pair(held) { consume(h = held) } }
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
fn a_match_mut_through_a_reader_is_an_error() {
    one_error(
        "pub f = function (r: Ref Pair) -> u64 {
    match mut r.deref { .Pair(held) { consume(h = held) } }
};
",
        "LUS4015",
    );
}

#[test]
fn a_field_moved_out_twice_is_an_error() {
    let message = one_error(
        "pub f = function (p: Ptr(Pair)) -> u64 {
    h = p.held;
    i = p.held;
    x = consume(h);
    consume(h = i)
};
",
        "LUS4005",
    );
    assert!(message.contains("`p.held` is uninit"), "{message}");
}

#[test]
fn a_record_whose_owned_field_was_moved_out_is_forgotten_before_free() {
    let text = "pub f = function (p: Ptr(Pair)) -> u64 {
    h = p.held;
    free_pair(ptr = p);
    consume(h)
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
fn a_record_whose_owned_field_was_not_moved_out_is_not_forgotten() {
    let out = with_contents(
        "pub f = function (p: Ptr(Pair)) {
    free_pair(ptr = p);
};
",
    );
    assert!(
        codes(&out).contains(&"LUS3002".to_string()),
        "{:?}",
        messages(&out)
    );
}

#[test]
fn a_copyable_cell_is_forgotten_where_a_fact_asks_it_empty() {
    let out = with_contents(
        "pub f = function (p: Ptr(u64)) {
    mut p.deref = 7;
    free_u64(ptr = p);
};
",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_record_written_back_whole_lets_its_copyable_fields_go_first() {
    let text = "pub f = function (p: Ptr(Pair)) -> Ptr(Pair) {
    h = p.held;
    c = p.count;
    mut p.deref = .Pair(count = c, held = bump(h));
    p
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
fn a_write_to_a_field_a_later_field_mentions_is_an_error() {
    let message = one_error(
        "pub f = function (b: Ptr(Sized)) -> Ptr(Sized) {
    mut b.len = 3;
    b
};
",
        "LUS4007",
    );
    assert!(
        message.contains("`buf` depends on `len`: take `b` apart"),
        "{message}"
    );
}

#[test]
fn a_write_under_a_field_a_later_field_states_is_an_error() {
    let message = one_error(
        "pub f = function (q: Ptr(Fact)) -> Ptr(Fact) {
    mut q.at[0] = 9;
    q
};
",
        "LUS4007",
    );
    assert!(message.contains("`ok` depends on `at`"), "{message}");
}

#[test]
fn a_write_to_a_field_no_later_field_mentions_is_fine() {
    let text = "pub f = function (q: Ptr(Fact)) -> Ptr(Fact) {
    mut q.n = 9;
    q
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
fn a_stack_allocation_in_a_loop_body_is_an_error() {
    one_error(
        "pub f = function (k: u64) -> u64 {
    loop (i: u64 = 0) {
        .Yes(proof = ok) = i < k else { .No { i } };
        p = alloca(count = 4);
        self(i = i + 1)
    }
};
",
        "LUS4014",
    );
}

#[test]
fn a_writer_that_promises_another_layout_is_an_error() {
    let message = one_error(
        "pub f = function (w: Mut u64 -> Array(u64, 2)) {
    mut w.deref = [1, 2];
};
",
        "LUS4016",
    );
    assert!(
        message.contains("`Array(u64, 2)` does not fit the cell of `u64`"),
        "{message}"
    );
}

#[test]
fn a_local_written_with_a_value_of_another_layout_is_an_error() {
    one_error(
        "pub f = function (x: u64) -> Array(u64, 2) {
    y: Array(u64, 2) = [1, 2];
    mut x = y;
    x
};
",
        "LUS4016",
    );
}

#[test]
fn two_writers_of_cells_of_one_array_neither_equal_nor_apart_are_an_error() {
    let message = one_error(
        "pub swap = function (a: Mut u64, b: Mut u64) {
    x = a.deref;
    y = b.deref;
    mut a.deref = y;
    mut b.deref = x;
};
pub f = function (p: Ptr(Array(u64, 4)), i: u64, j: u64, small: Lt(nat(i), 4), smaller: Lt(nat(j), 4)) -> Ptr(Array(u64, 4)) {
    swap(a = mut p[i], b = mut p[j]);
    p
};
",
        "LUS4008",
    );
    assert!(message.contains("`p[j]` may be `p[i]`"), "{message}");
}

#[test]
fn a_loop_turn_that_moves_a_cell_in_a_nested_block_reads_it_empty_the_next_turn() {
    let out = with_contents(
        "pub f = function (p: Ptr(Held), k: u64) -> Ptr(Held) {
    loop (i: u64 = 0) {
        .Yes(proof = ok) = i < k else { .No { } };
        {
            a = p.deref;
            x = consume(h = a);
        };
        self(i = i + 1)
    };
    p
};
",
    );
    assert!(
        codes(&out).contains(&"LUS4005".to_string()),
        "{:?}",
        messages(&out)
    );
}

#[test]
fn a_loop_turn_that_moves_a_cell_in_a_branch_reads_it_empty_the_next_turn() {
    let out = with_contents(
        "pub f = function (p: Ptr(Held), k: u64) -> Ptr(Held) {
    loop (i: u64 = 0) {
        .Yes(proof = ok) = i < k else { .No { } };
        match i < 3 {
            .Yes(proof = small) { a = p.deref; x = consume(h = a); }
            .No(refutation = big) { }
        };
        self(i = i + 1)
    };
    p
};
",
    );
    assert!(
        codes(&out).contains(&"LUS4005".to_string()),
        "{:?}",
        messages(&out)
    );
}

#[test]
fn a_move_in_a_block_nested_in_a_block_reaches_the_block_after() {
    one_error(
        "pub f = function (p: Ptr(Held)) -> Ptr(Held) {
    { { a = p.deref; x = consume(h = a); }; };
    b = p.deref;
    y = consume(h = b);
    p
};
",
        "LUS4005",
    );
}

#[test]
fn a_cell_read_and_written_back_each_turn_is_carried_as_its_value() {
    let text = "pub f = function (p: Ptr(Held), k: u64) -> Ptr(Held) {
    loop (i: u64 = 0) {
        .Yes(proof = ok) = i < k else { .No { } };
        x = p.deref;
        mut p.deref = bump(h = x);
        self(i = i + 1)
    };
    y = p.deref;
    mut p.deref = bump(h = y);
    p
};
";
    assert_eq!(elaborated(text), Vec::new());
}

#[test]
#[ignore = "waits for the core's discipline of a cell carried through a loop as its value (lang.md 2.14)"]
fn a_cell_read_and_written_back_each_turn_is_accepted_by_the_core() {
    let out = with_contents(
        "pub f = function (p: Ptr(Held), k: u64) -> Ptr(Held) {
    loop (i: u64 = 0) {
        .Yes(proof = ok) = i < k else { .No { } };
        x = p.deref;
        mut p.deref = bump(h = x);
        self(i = i + 1)
    };
    p
};
",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
#[ignore = "waits for the core's discipline of a field moved out of a record in memory (lang.md 2.10)"]
fn a_pattern_on_a_writer_is_accepted_by_the_core() {
    let out = with_contents(
        "pub f = function (b: Mut Two) {
    .Two(len, buf) = b;
    mut buf.deref = 3;
    mut b.deref = .Two(len, buf);
};
",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_definition_that_may_not_end_names_its_runtime_binders() {
    let text = "pub stop = function (host: Ref Host, status: u64) -> Empty {
    loop () unbounded { self() }
};
pub f = function (host: Ref Host, k: u64) -> u64 {
    .Yes(proof = ok) = k < 3 else { .No { match stop(host, status = 1) { } } };
    k
};
";
    assert_eq!(elaborated(text), Vec::new());
}
