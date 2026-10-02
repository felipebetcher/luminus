//! Cells, paths, twins and writes (`lang.md` 2.10) against the real prelude
//! and machine of `std/`, and a `memory` that declares the pointer as the
//! library does.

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
pub extern Ptr: function (T: 1 Type, id: Region = heap) -> 1 Type;
";

/// The records the tests put in cells.
const RECORDS: &str = "\
pub Node = type { pub Node(item: u64, next: u64) };
pub Held = 1 type { pub Held(item: u64) };
";

/// `main.lus` over the library's prelude and machine and that `memory`.
fn with_memory(text: &str) -> Out {
    let main = format!("(Ptr, static) = std.memory;\n\n{RECORDS}\n{text}");
    lus_testkit::with_big_stack(move || {
        elab_lib::as_written(&[
            ("lib/prelude.lus", PRELUDE),
            ("lib/machine.lus", MACHINE),
            ("lib/memory.lus", MEMORY),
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

/// The dumped definition of that name.
fn defined(out: &Out, name: &str) -> String {
    let head = format!("{name} = ");
    out.dump
        .lines()
        .filter(|line| line.starts_with(&head))
        .collect::<Vec<&str>>()
        .join("\n")
}

// ---- places from paths --------------------------------------------------------

#[test]
fn a_read_of_a_pointee_is_a_read_of_its_cell() {
    let out = with_memory("pub f = function (p: Ptr(u64, static)) -> u64 { p.deref };\n");
    assert_eq!(messages(&out), Vec::new());
    // The read is of the cell `p` points to, and the printer writes it so.
    let body = defined(&out, "f");
    assert!(body.ends_with("{ p.deref; }"), "{body}");
}

#[test]
fn a_field_step_goes_through_the_pointer() {
    let out = with_memory("pub f = function (p: Ptr(Node, static)) -> u64 { p.item };\n");
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_field_step_goes_through_a_pointer_to_a_pointer() {
    let out =
        with_memory("pub f = function (pp: Ptr(Ptr(Node, static), static)) -> u64 { pp.item };\n");
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_deref_before_a_field_says_to_write_the_field() {
    let out = with_memory("pub f = function (p: Ptr(Node, static)) -> u64 { p.deref.item };\n");
    assert_eq!(
        messages(&out),
        vec![(
            "LUS2011".to_string(),
            "write `p.item`: the step goes through the pointer".to_string()
        )]
    );
}

#[test]
fn a_deref_of_what_is_no_pointer_points_to_nothing() {
    let out = with_memory("pub f = function (n: u64) -> u64 { n.deref };\n");
    assert_eq!(out.codes(), vec!["LUS2011".to_string()]);
    assert!(
        out.messages()
            .iter()
            .any(|message| message.contains("`n` points to nothing")),
        "{:?}",
        out.messages()
    );
}

// ---- twins ------------------------------------------------------------------

#[test]
fn a_pointee_is_full_on_entry_when_no_fact_states_it() {
    // The hidden value inside the full twin is what an erased read of the
    // cell is, so the fact holds by reflexivity.
    let out = with_memory(
        "pub f = function (p: Ptr(u64), n: 0 u64, same: Eq(p.deref, .Init(n))) -> Ptr(u64) {\n\
         m = p.deref;\n\
         p\n\
         };\n\
         pub g = function (p: Ptr(u64)) -> Ptr(u64) { m = p.deref; p };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_fact_about_a_pointee_reads_its_twin() {
    let out = with_memory(
        "pub f = function (p: Ptr(u64), n: 0 u64, full: Eq(p.deref, .Init(n))) -> Eq(p.deref, .Init(n)) { full };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_call_hands_its_twin_over() {
    let out = with_memory(
        "pub get = function (p: Ptr(u64)) -> Ptr(u64) { m = p.deref; p };\n\
         pub f = function (p: Ptr(u64)) -> Ptr(u64) { get(p) };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_static_pointee_has_no_twin() {
    let out = with_memory("pub f = function (p: Ptr(u64, static)) -> u64 { p.deref };\n");
    assert_eq!(messages(&out), Vec::new());
    assert!(!out.dump.contains("Content"), "{}", out.dump);
}

// ---- reads and writes of a cell -----------------------------------------------

#[test]
fn a_write_to_a_pointee_is_a_write_and_the_twin_is_full_after_it() {
    let out = with_memory(
        "pub f = function (p: Ptr(u64), n: u64) -> Ptr(u64) {\n\
         mut p.deref = n;\n\
         known: Eq(p.deref, .Init(n)) = .Refl;\n\
         p\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_write_to_a_field_of_a_record_in_memory_rebinds_the_whole_record() {
    let out = with_memory(
        "pub f = function (p: Ptr(Node), n: u64) -> Ptr(Node) {\n\
         mut p.item = n;\n\
         known: Eq(p.item, n) = .Refl;\n\
         p\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_read_of_a_linear_pointee_empties_its_twin() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (p: Ptr(Held)) -> (p: Ptr(Held), gone: Eq(p.deref, .Uninit)) {\n\
         held = p.deref;\n\
         gone: Eq(p.deref, .Uninit) = .Refl;\n\
         n = consume(h = held);\n\
         (p, gone = gone)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_write_of_the_wrong_type_is_refused() {
    let out = with_memory("pub f = function (p: Ptr(u64), n: Node) { mut p.deref = n; };\n");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}

// ---- literals and contents ----------------------------------------------------

#[test]
fn a_list_literal_is_typed_by_its_place() {
    let out = with_memory(
        "pub f = function () -> List(u64) { [1, 2] };\n\
         pub g = function () -> List(u64) { [] };\n\
         pub h = function () -> List(u64) { [7; 3] };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_list_literal_with_no_type_cannot_be_inferred() {
    let out = with_memory("pub f = function () -> u64 { xs = [1, 2]; 0 };\n");
    assert_eq!(out.codes(), vec!["LUS2002".to_string()]);
}

#[test]
fn an_array_literal_of_the_length_of_its_array_is_one() {
    let out = with_memory(
        "pub f = function () -> Array(u64, 2) { [1, 2] };\n\
         pub g = function () -> Array(u64, 2) { [7; 2] };\n\
         pub h = function () -> u64 { buf: Array(u64, 2) = [1, 2]; 0 };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn an_array_literal_of_another_length_is_refused() {
    let out = with_memory("pub f = function () -> Array(u64, 2) { [1, 2, 3] };\n");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    let out = with_memory("pub f = function () -> Array(u64, 2) { [7; 3] };\n");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}

// ---- local arrays and the bounds of their indices ----------------------------

#[test]
fn a_local_array_is_full_of_its_literal() {
    let out = with_memory(
        "pub f = function () -> u64 {\n\
         buf: Array(u64, 2) = [1, 2];\n\
         known: Eq(buf[1], .Init(2)) = .Refl;\n\
         buf[0]\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_write_to_a_cell_of_a_local_array_rebinds_its_twin() {
    let out = with_memory(
        "pub f = function (n: u64) -> u64 {\n\
         buf: Array(u64, 2) = [1, 2];\n\
         mut buf[0] = n;\n\
         known: Eq(buf[0], .Init(n)) = .Refl;\n\
         buf[0]\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn the_bound_of_an_index_is_in_scope_where_the_index_runs() {
    // The core refuses an index that runs with no `Lt(nat(i), n)` in scope,
    // so the proof the index owes stands in front of each statement.
    let out = with_memory(
        "pub f = function (i: u64, small: Lt(nat(i), 2), n: u64) -> u64 {\n\
         buf: Array(u64, 2) = [1, 2];\n\
         mut buf[i] = n;\n\
         got = buf[i];\n\
         mut buf[1] = got;\n\
         buf[1]\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    let dump = defined(&out, "f");
    // `i` is paid by `small`; the closed index `1` gets its own proof.
    let bound = dump.find("Lt(1, 2) = _").unwrap_or(usize::MAX);
    let write = dump.find("buf[1] = got").unwrap_or(0);
    assert!(bound < write, "{dump}");
}

#[test]
fn an_index_of_what_is_no_array_is_refused() {
    let out = with_memory("pub f = function (n: u64) -> u64 { n[0] };\n");
    assert_eq!(out.codes().len(), 1, "{:?}", messages(&out));
}

#[test]
fn a_value_where_a_content_is_asked_is_its_init() {
    let out = with_memory(
        "pub f = function (p: Ptr(u64), is: Eq(p.deref, 7)) -> Ptr(u64) { p };\n\
         pub g = function (p: Ptr(Node), n: 0 u64, is: Eq(p.deref, .Node(item = n, next = 2))) -> Ptr(Node) { p };\n\
         pub h = function (p: Ptr(u64), n: 0 u64, is: Eq(p.deref, n)) -> Ptr(u64) { p };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_value_of_another_type_where_a_content_is_asked_is_refused() {
    let out = with_memory(
        "pub f = function (p: Ptr(u64), n: 0 Node, is: Eq(p.deref, n)) -> Ptr(u64) { p };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}

#[test]
fn uninit_stands_only_where_a_content_is_asked() {
    let out = with_memory(
        "pub f = function (p: Ptr(u64), empty: Eq(p.deref, .Uninit)) -> (p: Ptr(u64), still: Eq(p.deref, .Uninit)) { (p, still = empty) };\n\
         pub g = function (a: 0 Array(u64, 3), empty: Eq(a, [.Uninit; 3])) {};\n",
    );
    assert_eq!(messages(&out), Vec::new());
    let out = with_memory("pub f = function () -> u64 { .Uninit };\n");
    assert_eq!(out.codes(), vec!["LUS2024".to_string()]);
}

#[test]
fn a_list_where_a_list_of_contents_is_asked_is_its_contents() {
    let out = with_memory(
        "pub f = function (xs: 0 List(u64), two: Eq(length(xs), 2), a: 0 Array(u64, 2), is: Eq(a, xs)) {};\n\
         pub g = function (a: 0 Array(u64, 2), is: Eq(a, [1, 2])) {};\n",
    );
    assert_eq!(messages(&out), Vec::new());
    // The items are as many as the cells, or they are no content of the array.
    let out =
        with_memory("pub f = function (xs: 0 List(u64), a: 0 Array(u64, 2), is: Eq(a, xs)) {};\n");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    let out = with_memory("pub g = function (a: 0 Array(u64, 2), is: Eq(a, [1, 2, 3])) {};\n");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    let out =
        with_memory("pub f = function (xs: 0 List(Node), a: 0 Array(u64, 2), is: Eq(a, xs)) {};\n");
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}

#[test]
fn a_ghost_array_is_its_content() {
    let out = with_memory(
        "pub extern array_len: 0 function (T: Type, n: Nat, a: 0 Array(T, n)) -> Eq(length(a), n);\n\
         pub f = function (b: 0 Array(u64, 2)) -> Eq(length(b), 2) { array_len(b) };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    // An array that is no ghost is no list.
    let out = with_memory(
        "pub extern array_len: 0 function (T: Type, n: Nat, a: Array(T, n)) -> Eq(length(a), n);\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}

/// A list stands for an erased `Array(T, n)` only when it has `n` items
/// (`lang.md` 2.10): `array_len` of a shorter list would prove a false
/// equation.
#[test]
fn a_list_of_another_length_is_no_content_of_the_array() {
    const LEN: &str = "pub extern array_len: 0 function (T: Type, n: Nat, a: 0 Array(T, n)) -> Eq(length(a), n);\n";
    let out = with_memory(&format!(
        "{LEN}\
         pub worse = 0 function () -> Eq(length(.Nil, T = Content(u64)), 5) {{ array_len(.Nil, T = u64, n = 5) }};\n\
         pub absurd = 0 function () -> Eq(Nat.Zero, 5) {{ worse() }};\n",
    ));
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    // The list written out, the count of a repeat, and a length a proof in
    // scope gives.
    let out = with_memory(&format!(
        "{LEN}\
         pub two = 0 function () -> Eq(length(.Cons(.Uninit, .Cons(.Uninit, .Nil)), T = Content(u64)), 2) {{ array_len(.Cons(.Uninit, .Cons(.Uninit, .Nil)), T = u64, n = 2) }};\n\
         pub many = 0 function (k: Nat) -> Eq(length([.Uninit; k], T = Content(u64)), k) {{ array_len([.Uninit; k], T = u64, n = k) }};\n\
         pub known = 0 function (xs: List(Content(u64)), k: Nat, is: Eq(length(xs), k)) -> Eq(length(xs), k) {{ array_len(xs, T = u64, n = k) }};\n",
    ));
    assert_eq!(messages(&out), Vec::new());
    // The length is read through what builds the list, and the arithmetic
    // of 3.1 decides it from the facts in scope.
    let out = with_memory(&format!(
        "{LEN}\
         pub both = 0 function (xs: List(Content(u64)), ys: List(Content(u64)), i: Nat, j: Nat, a: Eq(length(xs), i), b: Eq(length(ys), j)) -> Eq(length(append(xs, ys)), add(j, i)) {{ array_len(append(xs, ys), T = u64, n = add(j, i)) }};\n\
         pub longer = 0 function (k: Nat, a: 0 Array(u64, k)) -> Eq(length(append(a, [.Uninit; 2])), add(2, k)) {{ array_len(append(a, [.Uninit; 2]), T = u64, n = add(2, k)) }};\n\
         pub dropped = 0 function (k: Nat, a: 0 Array(u64, add(k, 3))) -> Eq(length(drop(3, a)), k) {{ array_len(drop(3, a), T = u64, n = k) }};\n\
         pub taken = 0 function (k: Nat, a: 0 Array(u64, add(k, 3))) -> Eq(length(take(2, a)), 2) {{ array_len(take(2, a), T = u64, n = 2) }};\n\
         pub written = 0 function (k: Nat, a: 0 Array(u64, k), i: Nat) -> Eq(length(update(a, i, .Uninit)), k) {{ array_len(update(a, i, .Uninit), T = u64, n = k) }};\n\
         pub full = 0 function (xs: List(u64)) -> Eq(length(contents(xs)), length(xs)) {{ array_len(contents(xs), T = u64, n = length(xs)) }};\n",
    ));
    assert_eq!(messages(&out), Vec::new());
    // `take` truncates: five of an array of `k` are not known to be five.
    let out = with_memory(&format!(
        "{LEN}\
         pub short = 0 function (k: Nat, a: 0 Array(u64, k)) -> Eq(length(take(5, a)), 5) {{ array_len(take(5, a), T = u64, n = 5) }};\n",
    ));
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
    let out = with_memory(&format!(
        "{LEN}\
         pub unknown = 0 function (xs: List(Content(u64)), k: Nat) -> Eq(length(xs), k) {{ array_len(xs, T = u64, n = k) }};\n",
    ));
    assert_eq!(out.codes(), vec!["LUS2001".to_string()]);
}

// ---- twins across blocks, branches and calls ----------------------------------

/// The codes of a run, the elaborator's and its passes'.
fn codes_of(out: &Out) -> Vec<String> {
    messages(out).into_iter().map(|(code, _)| code).collect()
}

#[test]
fn a_move_inside_a_block_empties_the_twin_after_it() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (q: Ptr(Held)) -> (q: Ptr(Held), n: u64, gone: Eq(q.deref, .Uninit)) {\n\
         a = { y = q.deref; y };\n\
         gone: Eq(q.deref, .Uninit) = .Refl;\n\
         n = consume(h = a);\n\
         (q, n, gone = gone)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_fact_from_before_a_move_inside_a_block_is_refused() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (q: Ptr(Held), n: 0 Held, is: Eq(q.deref, .Init(n))) -> Ptr(Held) {\n\
         a = { y = q.deref; y };\n\
         wrong: Eq(q.deref, .Init(n)) = .Refl;\n\
         m = consume(h = a);\n\
         q\n\
         };\n",
    );
    assert_eq!(codes_of(&out), vec!["LUS2001".to_string()]);
}

#[test]
fn a_write_inside_a_block_is_the_twin_after_it() {
    let out = with_memory(
        "pub f = function (q: Ptr(u64), is: Eq(q.deref, .Init(3))) -> Ptr(u64) {\n\
         a: u64 = { mut q.deref = 5; 0 };\n\
         now: Eq(q.deref, .Init(5)) = .Refl;\n\
         q\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    let wrong = with_memory(
        "pub f = function (q: Ptr(u64), is: Eq(q.deref, .Init(3))) -> Ptr(u64) {\n\
         a: u64 = { mut q.deref = 5; 0 };\n\
         wrong: Eq(q.deref, .Init(3)) = .Refl;\n\
         q\n\
         };\n",
    );
    assert_eq!(codes_of(&wrong), vec!["LUS2001".to_string()]);
}

/// A `match` over `c` whose `None` branch moves the content of `q` out, with
/// `after` behind it.
fn moved_in_a_branch(after: &str) -> Out {
    with_memory(&format!(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (q: Ptr(Held), c: Option(u64)) -> (q: Ptr(Held), held: 0 Content(Held), is: Eq(q.deref, held)) {{\n\
         a = match c {{\n\
         .None {{ consume(h = q.deref) }}\n\
         .Some(value = v) {{ v }}\n\
         }};\n\
         {after}\n\
         (q, held = q.deref, is = .Refl)\n\
         }};\n"
    ))
}

#[test]
#[ignore = "waits for the twin a `match` leaves to convert with itself where the pointer is given back (lang.md 2.10)"]
fn a_move_in_a_branch_leaves_the_match_in_its_tuple() {
    assert_eq!(messages(&moved_in_a_branch("")), Vec::new());
}

#[test]
fn a_move_in_a_branch_leaves_neither_content() {
    // After the `match`, the twin is what each branch left: neither one.
    let out = moved_in_a_branch("z: Eq(q.deref, .Uninit) = .Refl;");
    assert_eq!(codes_of(&out), vec!["LUS2001".to_string()]);
}

#[test]
fn a_move_in_every_branch_leaves_the_one_content_they_agree_on() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (q: Ptr(Held), c: Option(u64)) -> (q: Ptr(Held), z: Eq(q.deref, .Uninit)) {\n\
         a = match c {\n\
         .None { consume(h = q.deref) }\n\
         .Some(value = v) { consume(h = q.deref) }\n\
         };\n\
         z: Eq(q.deref, .Uninit) = .Refl;\n\
         (q, z = z)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_move_in_a_branch_inside_a_block_reaches_the_outer_block() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (q: Ptr(Held), c: Option(u64)) -> Ptr(Held) {\n\
         a = {\n\
         b = match c {\n\
         .None { consume(h = q.deref) }\n\
         .Some(value = v) { v }\n\
         };\n\
         b\n\
         };\n\
         z: Eq(q.deref, .Uninit) = .Refl;\n\
         q\n\
         };\n",
    );
    assert_eq!(codes_of(&out), vec!["LUS2001".to_string()]);
}

#[test]
fn the_branches_read_what_the_scrutinee_left() {
    let out = with_memory(
        "pub f = function (q: Ptr(Held)) -> (q: Ptr(Held), i: u64, gone: Eq(q.deref, .Uninit)) {\n\
         a = match q.deref {\n\
         .Held(item = i) {\n\
         gone: Eq(q.deref, .Uninit) = .Refl;\n\
         i\n\
         }\n\
         };\n\
         (q, i = a, gone = .Refl)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    let wrong = with_memory(
        "pub f = function (q: Ptr(Held), n: 0 Held, is: Eq(q.deref, .Init(n))) -> Ptr(Held) {\n\
         a = match q.deref {\n\
         .Held(item = i) {\n\
         wrong: Eq(q.deref, .Init(n)) = .Refl;\n\
         i\n\
         }\n\
         };\n\
         q\n\
         };\n",
    );
    assert_eq!(codes_of(&wrong), vec!["LUS2001".to_string()]);
}

#[test]
fn a_cell_read_as_an_argument_is_a_rigid_term() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (q: Ptr(Held)) -> (q: Ptr(Held), n: u64, gone: Eq(q.deref, .Uninit)) {\n\
         n = consume(h = q.deref);\n\
         (q, n, gone = .Refl)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn an_equation_about_a_read_after_a_write_is_stated() {
    let out = with_memory(
        "pub f = function (pp: Ptr(Ptr(Node))) -> (pp: Ptr(Ptr(Node)), n: u64) {\n\
         mut pp.item = 3;\n\
         now: Eq(pp.item, 3) = .Refl;\n\
         n = pp.next;\n\
         (pp, n)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    let stale = with_memory(
        "pub f = function (pp: Ptr(Ptr(Node)), other: Ptr(Node)) -> (pp: Ptr(Ptr(Node)), old: Ptr(Node)) {\n\
         old = pp.deref;\n\
         mut pp.deref = other;\n\
         stale: Eq(pp.item, 3) = .Refl;\n\
         (pp, old)\n\
         };\n",
    );
    assert_eq!(codes_of(&stale), vec!["LUS2001".to_string()]);
}

#[test]
fn a_field_write_into_an_uninit_record_is_refused() {
    let out = with_memory(
        "pub f = function (p: Ptr(Node), empty: Eq(p.deref, .Uninit)) -> (p: Ptr(Node), n: u64) {\n\
         mut p.item = 3;\n\
         n = p.next;\n\
         (p, n)\n\
         };\n",
    );
    let found = messages(&out);
    assert_eq!(found.len(), 1, "{found:?}");
    assert_eq!(found[0].0, "LUS4005");
    assert!(found[0].1.contains("write the record whole"), "{found:?}");
}

#[test]
fn a_field_write_into_a_full_record_keeps_the_other_fields() {
    let out = with_memory(
        "pub f = function (p: Ptr(Node)) -> (p: Ptr(Node), n: u64) {\n\
         mut p.item = 3;\n\
         n = p.next;\n\
         (p, n)\n\
         };\n\
         pub g = function (p: Ptr(Node), v: 0 Node, full: Eq(p.deref, .Init(v))) -> (p: Ptr(Node), n: u64) {\n\
         mut p.item = 3;\n\
         n = p.next;\n\
         now: Eq(p.item, 3) = .Refl;\n\
         (p, n)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_pointer_to_an_array_is_a_parameter() {
    let out =
        with_memory("pub f = function (p: Ptr(Array(u64, 4))) -> Ptr(Array(u64, 4)) { p };\n");
    assert_eq!(messages(&out), Vec::new());
}

// ---- a lambda body ------------------------------------------------------------

#[test]
fn a_change_of_a_cell_in_a_lambda_body_stays_in_it() {
    let out = with_memory(
        "pub extern later: function (k: function () -> u64) -> u64;\n\
         pub f = function () -> u64 {\n\
         buf: Array(u64, 2) = [1, 2];\n\
         n = later(k = function () { own: Array(u64, 1) = [3]; mut own[0] = 5; 7 });\n\
         buf[0]\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    let read_after = with_memory(
        "pub extern later: function (k: function () -> u64) -> u64;\n\
         pub f = function () -> u64 {\n\
         buf: Array(u64, 2) = [1, 2];\n\
         n = later(k = function () { mut buf[0] = 5; 7 });\n\
         buf[0]\n\
         };\n",
    );
    // A lambda captures no runtime variable (`lang.md` 2.5): `buf` there is
    // a usage error, and the body changes no cell from outside it.
    assert_eq!(codes_of(&read_after), vec!["LUS4004".to_string()]);
}

#[test]
fn a_move_in_a_lambda_body_is_no_twin_after_the_lambda() {
    // A lambda captures no runtime variable and no lend (`lang.md` 2.5):
    // `q` there is a usage error, and nothing the body does reaches the
    // cell after the lambda.
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub extern later: function (k: function () -> u64) -> u64;\n\
         pub f = function (q: Ptr(Held)) -> Ptr(Held) {\n\
         n = later(k = function () { consume(h = q.deref) });\n\
         m = consume(h = q.deref);\n\
         q\n\
         };\n",
    );
    assert_eq!(codes_of(&out), vec!["LUS4004".to_string()]);
}

// ---- the bound of any index -----------------------------------------------------

#[test]
fn an_index_that_is_a_path_is_bound_before_its_statement() {
    // The index runs once, in front of the statement, and its bound stands
    // there with it, where the core asks for it.
    let out = with_memory(
        "pub f = function (r: Node, small: Lt(nat(r.item), 2)) -> u64 {\n\
         buf: Array(u64, 2) = [1, 2];\n\
         got = buf[r.item];\n\
         got\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    let dump = defined(&out, "f");
    let hidden = dump.find("_: u64 = r.item").unwrap_or(usize::MAX);
    let read = dump.find("got: u64 = buf[").unwrap_or(0);
    assert!(hidden < read, "{dump}");
}

#[test]
fn an_index_that_is_a_path_with_no_bound_is_refused() {
    let out = with_memory(
        "pub f = function (r: Node) -> u64 {\n\
         buf: Array(u64, 2) = [1, 2];\n\
         got = buf[r.item];\n\
         got\n\
         };\n",
    );
    assert_ne!(messages(&out), Vec::new());
}

// ---- twins under an index -------------------------------------------------------

/// A function that writes the pointees of two cells of an array of
/// pointers, and states what the first holds after the second write.
fn two_pointees(apart: &str) -> String {
    format!(
        "pub f = function (p: Array(Ptr(u64), 2), i: u64, j: u64,\n\
         si: Lt(nat(i), 2), sj: Lt(nat(j), 2){apart}) -> Array(Ptr(u64), 2) {{\n\
         mut p[i].deref = 5;\n\
         mut p[j].deref = 6;\n\
         kept: Eq(p[i].deref, .Init(5)) = .Refl;\n\
         p\n\
         }};\n"
    )
}

#[test]
fn a_twin_under_an_index_decided_apart_stands_beside_the_other() {
    let out = with_memory(&two_pointees(", apart: Not(Eq(nat(i), nat(j)))"));
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_twin_under_an_index_not_decided_apart_ends_the_other() {
    // `i` and `j` may be one cell, so the write through `p[j]` leaves
    // nothing known of `p[i]`: the array's twin is bound again first.
    let out = with_memory(&two_pointees(""));
    assert_eq!(codes_of(&out), vec!["LUS2001".to_string()]);
}

// ---- a change inside an expression ------------------------------------------

/// A statement whose first argument is a block that writes `q.deref` and
/// whose second reads it with `check`.
fn later_argument(check: &str) -> Out {
    with_memory(&format!(
        "pub extern take2: function (a: u64, b: u64) -> u64;\n\
         pub f = function (q: Ptr(u64)) -> (q: Ptr(u64), r: u64) {{\n\
         mut q.deref = 3;\n\
         r = take2(a = {{ mut q.deref = 5; 0 }}, b = {{ {check} 1 }});\n\
         (q, r)\n\
         }};\n"
    ))
}

#[test]
fn a_change_in_a_block_inside_a_call_is_read_later_in_the_statement() {
    // The block runs before the later argument, which reads what it left
    // (`lang.md` 2.7).
    let right = later_argument("now: Eq(q.deref, .Init(5)) = .Refl;");
    assert_eq!(messages(&right), Vec::new());
    let wrong = later_argument("old: Eq(q.deref, .Init(3)) = .Refl;");
    assert_eq!(codes(&wrong), vec!["LUS2001"]);
}

#[test]
fn a_part_written_before_a_block_reads_what_was_there_before_it() {
    let out = |check: &str| {
        with_memory(&format!(
            "pub extern take2: function (a: u64, b: u64) -> u64;\n\
             pub f = function (q: Ptr(u64)) -> (q: Ptr(u64), r: u64) {{\n\
             mut q.deref = 3;\n\
             r = take2(a = q.deref, b = {{ mut q.deref = 5; 0 }});\n\
             {check}\n\
             (q, r)\n\
             }};\n"
        ))
    };
    assert_eq!(
        messages(&out("z: Eq(r, take2(a = 3, b = 0)) = .Refl;")),
        Vec::new()
    );
    assert_eq!(
        codes(&out("z: Eq(r, take2(a = 5, b = 0)) = .Refl;")),
        vec!["LUS2001"]
    );
}

#[test]
fn a_change_in_a_block_inside_a_call_is_read_after_the_statement() {
    let out = with_memory(
        "pub extern take2: function (a: u64, b: u64) -> u64;\n\
         pub f = function (q: Ptr(u64)) -> (q: Ptr(u64), r: u64) {\n\
         mut q.deref = 3;\n\
         r = take2(a = { mut q.deref = 5; 0 }, b = 1);\n\
         now: Eq(q.deref, .Init(5)) = .Refl;\n\
         (q, r)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_local_written_in_a_block_inside_a_call_is_read_later_in_the_statement() {
    let out = |check: &str| {
        with_memory(&format!(
            "pub extern take2: function (a: u64, b: u64) -> u64;\n\
             pub f = function (i: u64, nine: u64) -> u64 {{\n\
             old = i;\n\
             a = take2(a = {{ mut i = nine; 0 }}, b = i);\n\
             {check}\n\
             a\n\
             }};\n"
        ))
    };
    assert_eq!(
        messages(&out("z: Eq(a, take2(a = 0, b = nine)) = .Refl;")),
        Vec::new()
    );
    assert_eq!(
        codes(&out("z: Eq(a, take2(a = 0, b = old)) = .Refl;")),
        vec!["LUS2001"]
    );
}

// ---- a write to an outer local in a block -----------------------------------

#[test]
fn a_write_to_an_outer_local_in_a_block_reaches_the_statement_after_it() {
    let out = with_memory(
        "pub f = function (i: u64, nine: u64) -> u64 {\n\
         a: u64 = { mut i = nine; 0 };\n\
         z: Eq(i, nine) = .Refl;\n\
         i\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_bound_of_an_outer_local_does_not_hold_after_a_block_writes_it() {
    // `ok` bounds the old `i`; after the block `i` is `nine`, which nothing
    // bounds.
    let out = with_memory(
        "pub f = function (buf: Array(u64, 4), i: u64, nine: u64, ok: Lt(nat(i), 4)) -> u64 {\n\
         a: u64 = { mut i = nine; 0 };\n\
         buf[i]\n\
         };\n",
    );
    assert_eq!(codes_of(&out), vec!["LUS3001".to_string()]);
}

#[test]
fn a_value_of_the_block_written_to_an_outer_local_is_read_after_it() {
    // The value is a read of a cell inside the block: the block hands it
    // out in its tuple, so it runs once and is read after the block.
    let out = with_memory(
        "pub f = function (q: Ptr(u64), i: u64) -> (q: Ptr(u64), i: u64) {\n\
         a: u64 = { y = q.deref; mut i = y; 0 };\n\
         (q, i)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_fact_of_a_value_written_inside_a_block_reaches_after_it() {
    let out = with_memory(
        "pub f = function (i: u64, nine: u64) -> u64 {\n\
         a: u64 = { mut i = nine; 0 };\n\
         same: Eq(i, nine) = .Refl;\n\
         i\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn an_outer_local_written_inside_a_block_is_not_what_it_was() {
    let out = with_memory(
        "pub f = function (i: u64, nine: u64, before: Eq(i, 0)) -> u64 {\n\
         a: u64 = { mut i = nine; 0 };\n\
         wrong: Eq(i, 0) = before;\n\
         i\n\
         };\n",
    );
    assert_eq!(codes_of(&out), vec!["LUS2001".to_string()]);
}

#[test]
fn an_operator_written_to_an_outer_local_in_a_block_runs_once() {
    // `i + 1` is bound inside the block; after it, `i` is the field of the
    // block's tuple, and the equation of the operator ends with the block.
    let out = with_memory(
        "pub f = function (i: u64, small: Lt(nat(i), 100)) -> u64 {\n\
         { mut i = i + 1; };\n\
         mut i = { x = i; x };\n\
         i\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    let out = with_memory(
        "pub f = function (i: u64, small: Lt(nat(i), 100)) -> u64 {\n\
         { mut i = i + 1; };\n\
         i + 1\n\
         };\n",
    );
    assert_eq!(codes_of(&out), vec!["LUS3001".to_string()]);
}

#[test]
fn a_block_as_the_last_expression_hands_its_change_out() {
    let out = with_memory(
        "pub f = function (i: u64, nine: u64) -> u64 {\n\
         a: u64 = { b: u64 = 1; { mut i = nine; b } };\n\
         same: Eq(i, nine) = .Refl;\n\
         i\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

// ---- a twin that names a local of its block ---------------------------------

#[test]
fn a_twin_that_names_a_local_of_the_body_ends_with_the_function() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (p: Ptr(Held)) -> Ptr(Held) {\n\
         y = p.deref;\n\
         z = consume(h = y);\n\
         mut p.deref = .Held(item = z);\n\
         p\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_twin_that_names_a_local_of_a_block_is_read_after_it() {
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (p: Ptr(Held)) -> (p: Ptr(Held), n: u64, gone: Eq(p.deref, .Uninit)) {\n\
         a: u64 = { y = p.deref; z = consume(h = y); mut p.deref = .Held(item = z); 0 };\n\
         n = consume(h = p.deref);\n\
         (p, n, gone = .Refl)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
    // A cell a block moved out of is empty after it.
    let out = with_memory(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (p: Ptr(Held)) -> (p: Ptr(Held), n: u64, w: Eq(p.deref, .Uninit)) {\n\
         a: u64 = { y = p.deref; consume(h = y) };\n\
         w: Eq(p.deref, .Uninit) = .Refl;\n\
         (p, n = a, w = w)\n\
         };\n",
    );
    assert_eq!(messages(&out), Vec::new());
}

// ---- what a loop body changes from outside it ---------------------------------

/// A loop over `i` below `k` whose body is `body` before `self`, with
/// `before` in front of it and `after` behind it.
fn looped(params: &str, result: &str, before: &str, body: &str, after: &str) -> Out {
    with_memory(&format!(
        "pub extern take2: function (a: u64, b: u64) -> u64;\n\
         pub f = function ({params}) -> {result} {{\n\
         {before}\n\
         loop (i: u64 = 0) {{\n\
         .Yes(proof = ok) = i < k else {{ .No {{ }} }};\n\
         {body}\n\
         self(i = i + 1)\n\
         }};\n\
         {after}\n\
         }};\n"
    ))
}

/// The codes of the errors of a run.
fn codes(out: &Out) -> Vec<String> {
    messages(out).into_iter().map(|(code, _)| code).collect()
}

#[test]
fn a_loop_body_sees_an_outer_local_it_writes_with_no_fact() {
    let out = looped(
        "k: u64, s: u64",
        "u64",
        "x: u64 = 0;",
        "z: Eq(x, 0) = .Refl;\nmut x = s;",
        "x",
    );
    assert_eq!(codes(&out), vec!["LUS2001"]);
}

#[test]
fn a_local_a_loop_writes_is_what_the_loop_left_after_it() {
    let out = looped(
        "k: u64",
        "u64",
        "x: u64 = 0;",
        "mut x = i;",
        "take2(a = x, b = x)",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_local_a_loop_writes_has_no_fact_after_it() {
    let out = looped(
        "k: u64, s: u64",
        "u64",
        "x: u64 = 0;",
        "mut x = s;",
        "z: Eq(x, 0) = .Refl;\nx",
    );
    assert_eq!(codes(&out), vec!["LUS2001"]);
}

#[test]
fn a_loop_body_sees_a_twin_it_changes_with_no_fact() {
    let out = looped(
        "q: Ptr(u64), k: u64",
        "Ptr(u64)",
        "mut q.deref = 3;",
        "z: Eq(q.deref, .Init(3)) = .Refl;\nmut q.deref = 5;",
        "q",
    );
    assert_eq!(codes(&out), vec!["LUS2001"]);
}

#[test]
fn a_twin_a_loop_changes_has_no_fact_after_it_until_a_write() {
    let out = looped(
        "q: Ptr(u64), k: u64",
        "Ptr(u64)",
        "mut q.deref = 3;",
        "mut q.deref = 5;",
        "z: Eq(q.deref, .Init(5)) = .Refl;\nq",
    );
    assert_eq!(codes(&out), vec!["LUS2001"]);
    let out = looped(
        "q: Ptr(u64), k: u64",
        "Ptr(u64)",
        "mut q.deref = 3;",
        "mut q.deref = 5;",
        "mut q.deref = 6;\nz: Eq(q.deref, .Init(6)) = .Refl;\nq",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_loop_body_that_writes_in_a_branch_carries_the_local() {
    let body = |branch: &str| {
        with_memory(&format!(
            "pub f = function (k: u64, s: u64, ne: Not(Eq(0, s))) -> u64 {{\n\
             x: u64 = 0;\n\
             loop (i: u64 = 0) {{\n\
             .Yes(proof = ok) = i < k else {{ .No {{ x }} }};\n\
             match x == s {{\n\
             .Yes(proof = e) {{ {branch} }}\n\
             .No(refutation = r) {{ mut x = s; self(i = i + 1) }}\n\
             }}\n\
             }}\n\
             }};\n"
        ))
    };
    assert_eq!(codes(&body("match ne(e) { }")), vec!["LUS2001"]);
    assert_eq!(messages(&body("self(i = i + 1)")), Vec::new());
}

#[test]
fn a_loop_inside_an_expression_leaves_what_it_changes_after_it() {
    let inside = |after: &str| {
        with_memory(&format!(
            "pub extern take2: function (a: u64, b: u64) -> u64;\n\
             pub f = function (k: u64) -> u64 {{\n\
             x: u64 = 0;\n\
             y = take2(a = loop (i: u64 = 0) {{\n\
             .Yes(proof = ok) = i < k else {{ .No {{ i }} }};\n\
             mut x = i;\n\
             self(i = i + 1)\n\
             }}, b = 1);\n\
             {after}\n\
             }};\n"
        ))
    };
    assert_eq!(messages(&inside("y")), Vec::new());
    // The loop is bound in front of its statement, and what it left is
    // read after it, with no fact from its turns (`lang.md` 2.14).
    assert_eq!(messages(&inside("x")), Vec::new());
    assert_eq!(codes(&inside("z: Eq(x, 0) = .Refl;\ny")), vec!["LUS2001"]);
}

#[test]
fn a_loop_body_sees_a_record_whose_field_it_writes_with_no_fact() {
    let out = looped(
        "k: u64, s: u64",
        "u64",
        "r: Node = .Node(item = 0, next = 0);",
        "z: Eq(r.item, 0) = .Refl;\nmut r.item = s;",
        "r.item",
    );
    assert_eq!(codes(&out), vec!["LUS2001"]);
}

#[test]
fn a_record_whose_field_a_loop_writes_is_what_the_loop_left_after_it() {
    let out = looped(
        "k: u64",
        "u64",
        "r: Node = .Node(item = 0, next = 0);",
        "mut r.item = i;",
        "take2(a = r.item, b = r.next)",
    );
    assert_eq!(messages(&out), Vec::new());
    let out = looped(
        "k: u64, s: u64",
        "u64",
        "r: Node = .Node(item = 0, next = 0);",
        "mut r.item = s;",
        "z: Eq(r.item, s) = .Refl;\nr.item",
    );
    assert_eq!(codes(&out), vec!["LUS2001"]);
}

/// An inner loop in tail position of an outer one that writes `x` and jumps
/// to the outer one, with `check` at the head of the outer body.
fn jumps_out(check: &str) -> Out {
    with_memory(&format!(
        "pub f = function (k: u64) -> u64 {{\n\
         x: u64 = 0;\n\
         loop outer (i: u64 = 0) {{\n\
         .Yes(proof = ok) = i < k else {{ .No {{ x }} }};\n\
         {check}\n\
         loop (j: u64 = 0) {{\n\
         .Yes(proof = ok2) = j < k else {{ .No {{ outer(i = i + 1) }} }};\n\
         mut x = j;\n\
         self(j = j + 1)\n\
         }}\n\
         }}\n\
         }};\n"
    ))
}

#[test]
fn an_inner_loop_that_jumps_out_leaves_its_states_to_the_outer_one() {
    assert_eq!(messages(&jumps_out("")), Vec::new());
    assert_eq!(codes(&jumps_out("z: Eq(x, 0) = .Refl;")), vec!["LUS2001"]);
}

// ---- what the branches of a `match` change from outside it -------------------

/// A `match` on `k == 0` whose branches are `yes` and `no`, with `after`
/// behind it.
fn branched(params: &str, result: &str, before: &str, (yes, no): (&str, &str), after: &str) -> Out {
    with_memory(&format!(
        "pub extern take2: function (a: u64, b: u64) -> u64;\n\
         pub f = function ({params}) -> {result} {{\n\
         {before}\n\
         match k == 0 {{\n\
         .Yes {{ {yes} }}\n\
         .No {{ {no} }}\n\
         }};\n\
         {after}\n\
         }};\n"
    ))
}

#[test]
fn a_local_a_branch_writes_is_what_each_branch_left_after_the_match() {
    let out = branched(
        "k: u64, s: u64",
        "u64",
        "x: u64 = 0;",
        ("mut x = s;", ""),
        "take2(a = x, b = x)",
    );
    assert_eq!(messages(&out), Vec::new());
    let out = branched(
        "k: u64, s: u64",
        "u64",
        "x: u64 = 0;",
        ("mut x = s;", ""),
        "z: Eq(x, 0) = .Refl;\nx",
    );
    assert_eq!(codes(&out), vec!["LUS2001"]);
}

#[test]
fn a_nested_block_in_a_branch_leaves_its_change_to_the_match() {
    let out = branched(
        "k: u64, s: u64",
        "u64",
        "x: u64 = 0;",
        ("{ mut x = take2(a = s, b = s); }", "mut x = k;"),
        "x",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_record_whose_fields_the_branches_write_is_what_they_left() {
    let out = branched(
        "k: u64",
        "u64",
        "r: Node = .Node(item = 0, next = 0);",
        ("mut r.item = k;", "mut r.next = k;"),
        "take2(a = r.item, b = r.next)",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_twin_a_branch_changes_is_the_match_of_what_each_left() {
    let with = |yes: &str| {
        branched(
            "q: Ptr(u64), k: u64",
            "Ptr(u64)",
            "mut q.deref = 3;",
            (yes, ""),
            "z: Eq(q.deref, .Init(3)) = .Refl;\nq",
        )
    };
    assert_eq!(codes(&with("mut q.deref = 5;")), vec!["LUS2001"]);
    // Every branch leaves the same content, which holds after the `match`.
    assert_eq!(messages(&with("mut q.deref = 3;")), Vec::new());
}

// ---- how full a record cell is --------------------------------------------------

/// A function over a pointer to a pointer whose facts are `facts`, which
/// writes the field `item` of the record at the end.
fn two_deep(facts: &str) -> Out {
    with_memory(&format!(
        "pub f = function (pp: Ptr(Ptr(Node)){facts}) -> Ptr(Ptr(Node)) {{\n\
         mut pp.item = 3;\n\
         pp\n\
         }};\n"
    ))
}

#[test]
fn a_stated_content_behind_two_pointers_has_a_twin() {
    // No fact: the record two pointers down is a parameter's, full on entry.
    assert_eq!(messages(&two_deep("")), Vec::new());
    // A stated `.Init` makes the twin of that cell, which is full.
    assert_eq!(
        messages(&two_deep(", v: Node, full: Eq(pp.deref.deref, .Init(v))")),
        Vec::new()
    );
    // A stated `.Uninit` is no full record.
    assert_eq!(
        codes(&two_deep(", empty: Eq(pp.deref.deref, .Uninit)")),
        vec!["LUS4005"]
    );
}

#[test]
fn a_pointer_written_over_leaves_its_pointee_not_decided_full() {
    let out = with_memory(
        "pub f = function (pp: Ptr(Ptr(Node)), q: Ptr(Node), empty: Eq(q.deref, .Uninit)) -> (pp: Ptr(Ptr(Node)), q: Ptr(Node)) {\n\
         old = pp.deref;\n\
         mut pp.deref = q;\n\
         mut pp.item = 3;\n\
         (pp, q = old)\n\
         };\n",
    );
    let found = messages(&out);
    assert_eq!(codes(&out), vec!["LUS4005"]);
    assert!(found[0].1.contains("not decided full"), "{found:?}");
}

#[test]
fn a_record_behind_a_field_of_a_pointee_is_full_unless_stated() {
    let with = |facts: &str| {
        with_memory(&format!(
            "pub Pair = type {{ pub Pair(k: u64, q: Ptr(Node)) }};\n\
             pub f = function (p: Ptr(Pair){facts}) -> Ptr(Pair) {{\n\
             mut p.q.item = 3;\n\
             p\n\
             }};\n"
        ))
    };
    assert_eq!(messages(&with("")), Vec::new());
    assert_eq!(
        codes(&with(", empty: Eq(p.q.deref, .Uninit)")),
        vec!["LUS4005"]
    );
}

#[test]
fn a_field_of_class_one_moved_out_of_a_cell_is_not_built() {
    let with = |body: &str| {
        with_memory(&format!(
            "pub Both = 1 type {{ pub Both(len: u64, buf: Held) }};\n\
             pub extern consume: function (h: Held) -> u64;\n\
             pub f = function (p: Ptr(Both)) -> (p: Ptr(Both), n: u64) {{\n\
             {body}\n\
             }};\n"
        ))
    };
    let out = with("y = p.buf;\nn = consume(h = y);\n(p, n)");
    let found = messages(&out);
    assert_eq!(codes(&out), vec!["LUS9001"]);
    assert!(
        found[0].1.contains("a field moved out of a cell"),
        "{found:?}"
    );
    // A field of class `*` is read, not moved.
    assert_eq!(messages(&with("n = p.len;\n(p, n)")), Vec::new());
}

/// A function over a pointer to an array of two records, with `params`
/// after it, whose body is `body`.
fn array_of_records(params: &str, body: &str) -> Out {
    with_memory(&format!(
        "pub f = function (a: Ptr(Array(Node, 2)){params}) -> Ptr(Array(Node, 2)) {{\n\
         {body}\n\
         a\n\
         }};\n"
    ))
}

#[test]
fn a_field_write_into_an_array_of_records_reads_the_cell_s_twin() {
    let i = ", i: u64, ok: Lt(nat(i), 2)";
    // A parameter's array is full on entry.
    assert_eq!(
        messages(&array_of_records(i, "mut a[i].item = 3;")),
        Vec::new()
    );
    assert_eq!(
        messages(&array_of_records(
            "",
            "mut a[0].item = 3;\nmut a[0].next = 4;\nmut a[1].next = 4;"
        )),
        Vec::new()
    );
    // A cell written whole is full.
    assert_eq!(
        messages(&array_of_records(
            &format!("{i}, v: Node"),
            "mut a[i] = v;\nmut a[i].item = 3;"
        )),
        Vec::new()
    );
    // A stated `.Uninit` array is full at no cell.
    let out = array_of_records(", empty: Eq(a.deref, [.Uninit; 2])", "mut a[0].item = 3;");
    assert_eq!(codes(&out), vec!["LUS4005"]);
    // After a write at `i`, the cell at `j` may be that one: not decided.
    let out = array_of_records(
        &format!("{i}, j: u64, okj: Lt(nat(j), 2)"),
        "mut a[i].item = 3;\nmut a[j].next = 4;",
    );
    assert_eq!(codes(&out), vec!["LUS4005"]);
}

// ---- a write checks its value against the target --------------------------------

#[test]
fn a_write_of_a_literal_takes_the_type_of_its_target() {
    let with = |body: &str| {
        with_memory(&format!(
            "pub f = function (k: u64) -> u64 {{\n\
             {body}\n\
             }};\n"
        ))
    };
    assert_eq!(messages(&with("x: u64 = 0;\nmut x = 1;\nx")), Vec::new());
    assert_eq!(
        messages(&with(
            "r: Node = .Node(item = 0, next = 0);\nmut r.item = 5;\nr.item"
        )),
        Vec::new()
    );
    assert_eq!(
        codes(&with("x: u64 = 0;\nmut x = .Refl;\nx")),
        vec!["LUS2024"]
    );
}

// ---- a `1` local in a loop that jumps out ------------------------------------

/// An outer loop with the state `h: Held` and an inner loop that jumps to
/// it, handing `h` on; `inner` is written in the inner body.
fn jumps_with_one(inner: &str) -> Out {
    with_memory(&format!(
        "pub extern consume: function (h: Held) -> u64;\n\
         pub f = function (k: u64, h: Held) -> u64 {{\n\
         x: u64 = 0;\n\
         loop outer (h, i: u64 = 0) {{\n\
         .Yes(proof = ok) = i < k else {{ .No {{ consume(h) }} }};\n\
         loop (j: u64 = 0) {{\n\
         .Yes(proof = ok2) = j < k else {{ .No {{ outer(h, i = i + 1) }} }};\n\
         {inner}\n\
         self(j = j + 1)\n\
         }}\n\
         }}\n\
         }};\n"
    ))
}

#[test]
fn a_one_local_used_in_an_inner_loop_that_jumps_out_is_used_once_a_turn() {
    assert_eq!(messages(&jumps_with_one("")), Vec::new());
    assert_eq!(messages(&jumps_with_one("mut x = j;")), Vec::new());
    // Consumed on a turn that goes on, it is used twice.
    assert_eq!(codes(&jumps_with_one("n = consume(h);")), vec!["LUS4001"]);
}

#[test]
fn a_value_beside_what_a_block_leaves_runs_once() {
    let with = |value: &str| {
        with_memory(&format!(
            "pub extern consume: function (h: Held) -> u64;\n\
             pub f = function (k: u64, h: Held) -> u64 {{\n\
             x: u64 = 0;\n\
             y: u64 = {value};\n\
             x\n\
             }};\n"
        ))
    };
    assert_eq!(messages(&with("{ mut x = 1; consume(h) }")), Vec::new());
    assert_eq!(
        messages(&with(
            "match k == 0 { .Yes { mut x = 1; consume(h) } .No { consume(h) } }"
        )),
        Vec::new()
    );
    assert_eq!(codes(&with("{ mut x = 1; 0 }")), vec!["LUS4001"]);
}

// ---- a block, a `match` or a loop deeper in an expression --------------------

#[test]
fn a_match_inside_a_call_leaves_its_changes_to_the_later_arguments() {
    let with = |check: &str| {
        with_memory(&format!(
            "pub extern take2: function (a: u64, b: u64) -> u64;\n\
             pub f = function (k: u64) -> u64 {{\n\
             x: u64 = 1;\n\
             r = take2(a = match k == 0 {{ .Yes {{ mut x = 7; 0 }} .No {{ 1 }} }}, b = x);\n\
             {check}\n\
             r\n\
             }};\n"
        ))
    };
    assert_eq!(messages(&with("")), Vec::new());
    assert_eq!(codes(&with("z: Eq(x, 1) = .Refl;")), vec!["LUS2001"]);
}

// ---- a fact about a loop state's pointee --------------------------------------

#[test]
fn a_fact_about_the_pointee_of_a_loop_state_is_a_mismatch() {
    let out = with_memory(
        "pub f = function (q: Ptr(u64), k: u64) -> Ptr(u64) {\n\
         mut q.deref = 3;\n\
         loop (i: u64 = 0, q) {\n\
         .Yes(proof = ok) = i < k else { .No { q } };\n\
         z: Eq(q.deref, .Init(3)) = .Refl;\n\
         mut q.deref = 5;\n\
         self(i = i + 1, q)\n\
         }\n\
         };\n",
    );
    assert_eq!(codes(&out), vec!["LUS2001"]);
}

// ---- a pointer stored away ------------------------------------------------------

#[test]
fn a_pointer_to_an_empty_cell_stored_in_a_constructor_is_refused() {
    let program = |fields: &str, given: &str| {
        with_memory(&format!(
            "pub extern consume: function (h: Held) -> u64;\n\
             pub Box = 1 type {{ pub Box({fields}) }};\n\
             pub f = function (p: Ptr(Held)) -> (b: Box, n: u64) {{\n\
             x = p.deref;\n\
             n = consume(h = x);\n\
             b: Box = .Box({given});\n\
             (b, n)\n\
             }};\n"
        ))
    };
    let out = program("ptr: Ptr(Held)", "ptr = p");
    assert_eq!(codes_of(&out), vec!["LUS4005".to_string()]);
    // A later field that states the content behind the pointer.
    let out = program(
        "ptr: Ptr(Held), empty: Eq(ptr.deref, .Uninit)",
        "ptr = p, empty = .Refl",
    );
    assert_eq!(messages(&out), Vec::new());
}

#[test]
fn a_pointer_to_an_empty_cell_written_into_a_cell_is_refused() {
    let program = |before: &str| {
        with_memory(&format!(
            "pub extern consume: function (h: Held) -> u64;\n\
             pub f = function (p: Ptr(Held), q: Ptr(Ptr(Held)), gone: Eq(q.deref, .Uninit)) -> Ptr(Ptr(Held)) {{\n\
             {before}\n\
             mut q.deref = p;\n\
             q\n\
             }};\n"
        ))
    };
    let out = program("x = p.deref; n = consume(h = x);");
    assert_eq!(codes_of(&out), vec!["LUS4005".to_string()]);
    let out = program("");
    assert_eq!(messages(&out), Vec::new());
}
