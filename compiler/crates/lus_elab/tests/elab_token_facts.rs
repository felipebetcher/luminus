//! What the checker states of the tokens in scope (`lang.md` 4.6), from
//! source, beside the library, so that the calls are the ones of the real
//! `memory`: a goal that holds by a fact of `placed`, and the same goal
//! with no token in scope, which is refused with its counterexample.

use lus_core::ids::GlobalId;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, top};

/// The disk with one file that is not on it, beside the library.
struct WithSource {
    path: String,
    text: String,
}

impl Files for WithSource {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.path {
            return Ok(self.text.clone());
        }
        DiskFiles.read(path)
    }

    fn identity(&self, path: &str) -> Option<String> {
        if path == self.path {
            return Some(self.path.clone());
        }
        DiskFiles.identity(path)
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let mut found = DiskFiles.list(dir)?;
        if let Some(name) = self.path.strip_prefix(&format!("{dir}/")) {
            found.push(name.to_string());
            found.sort();
        }
        Some(found)
    }
}

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Ref, Access) = std.memory;
";

/// What a run of one source left: each error of the elaborator and of the
/// passes over the core, as its code and its text, and the dump of the core.
struct Left {
    errors: Vec<(String, String)>,
    dump: String,
}

/// Elaborates `text` beside the library and runs the passes over its core.
fn run(text: &str) -> Left {
    let text = format!("{NAMES}{text}");
    lus_testkit::with_big_stack(move || {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_source_of_the_token_facts.lus");
        let files = WithSource {
            path: path.clone(),
            text,
        };
        let mut session = load(
            &files,
            &[("std".to_string(), library)],
            std::slice::from_ref(&path),
        );
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        let module = session
            .modules()
            .iter()
            .find(|module| session.sources.path(module.file) == path)
            .map(|module| module.id);
        let mut errors: Vec<(String, String)> = run
            .diagnostics()
            .iter()
            .chain(passes.iter())
            .filter(|diag| session.module_of_file(diag.loc.file) == module)
            .map(|diag| {
                (
                    diag.code.to_string(),
                    lus_diag::text::render_text(diag, &session.sources),
                )
            })
            .collect();
        // A program with no error goes through the kernel, which checks
        // each of its definitions again.
        if errors.is_empty() {
            let own: Vec<GlobalId> = run
                .declared()
                .iter()
                .filter(|declared| Some(declared.module) == module)
                .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
                .collect();
            let ctx = run.ctx();
            let cx = ctx.cx();
            let is_some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
            // Each definition named `main` is the `main` of its program
            // (`lang.md` 4.2).
            let mains: Vec<GlobalId> = run
                .definitions()
                .iter()
                .filter(|defined| ctx.text_of(defined.name) == "main")
                .map(|defined| defined.global)
                .collect();
            if let Err(refusals) = lus_kernel::check_program(
                cx.store(),
                cx.signature(),
                run.check_info(),
                &own,
                &is_some_value,
                &mains,
            ) {
                errors.extend(
                    refusals
                        .iter()
                        .map(|refusal| ("kernel".to_string(), format!("{:?}", refusal.why))),
                );
            }
        }
        let dump = match module {
            Some(module) => lus_elab::dump::print_module(&mut run, module),
            None => String::new(),
        };
        Left { errors, dump }
    })
}

/// A function that holds the access to a cell of `T` at `at`, and states
/// `goal` with a hole.
fn with_the_access(ty: &str, goal: &str) -> String {
    format!(
        "pub probe = function ({ty}at: Ref(T), x: 0 T, access: Access(at, x, part = _))\n\
         \x20   -> (fact: {goal}, access) {{\n\
         \x20   fact: {goal} = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// The same goal where the access is only mentioned: a binder held at `0`
/// is no token in scope, and gives no fact.
fn with_no_token(ty: &str, goal: &str) -> String {
    format!(
        "pub probe = function ({ty}at: Ref(T), x: 0 T, access: 0 Access(at, x, part = _))\n\
         \x20   -> (fact: {goal}) {{\n\
         \x20   fact: {goal} = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// The type of the cell: `u64`, written as a definition so that both
/// programs name it `T`.
const AT_U64: &str = "";
const U64: &str = "T = u64;\n";

/// A type parameter.
const ANY: &str = "T: Type, ";

/// The goal holds with the access in scope, and is LUS3001 with a
/// counterexample with none.
fn holds_by_the_token(before: &str, ty: &str, goal: &str) {
    let held = run(&format!("{before}{}", with_the_access(ty, goal)));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert!(held.dump.contains("placed("), "{}", held.dump);
    let bare = run(&format!("{before}{}", with_no_token(ty, goal)));
    let codes: Vec<&str> = bare.errors.iter().map(|(code, _)| code.as_str()).collect();
    assert_eq!(codes, ["LUS3001"], "{:?}", bare.errors);
    let text = &bare
        .errors
        .first()
        .map(|(_, text)| text.clone())
        .unwrap_or_default();
    assert!(text.contains("counterexample"), "{text}");
    assert!(!bare.dump.contains("placed("), "{}", bare.dump);
}

/// The address of an access to a `u64` is a multiple of eight, so its low
/// bit is zero (`lang.md` 2.10): `align(u64)` is read as the number it is.
#[test]
fn the_low_bit_of_the_address_of_a_u64_is_zero() {
    holds_by_the_token(U64, AT_U64, "Eq(rem(nat(memory.address(at)), 2), 0)");
}

/// The address of an access is aligned for its type, whatever the type is.
#[test]
fn the_address_of_an_access_is_aligned_for_its_type() {
    holds_by_the_token("", ANY, "memory.Aligned(T, at)");
}

/// The address of an access is not null.
#[test]
fn the_address_of_an_access_is_not_null() {
    holds_by_the_token("", ANY, "Lt(0, nat(memory.address(at)))");
}

/// The cell of an access ends below `2^64` (`lang.md` 4.6): with the eight
/// bytes of a `u64`, eight more than the number of its address is the
/// number of an address.
#[test]
fn the_cell_of_an_access_is_inside_the_numbers_of_addresses() {
    holds_by_the_token(
        U64,
        AT_U64,
        "Lt(add(nat(memory.address(at)), 8), 18446744073709551616)",
    );
}

/// The same for any type, with its size as it is written.
#[test]
fn the_cell_of_an_access_of_any_type_is_inside() {
    holds_by_the_token(
        "",
        ANY,
        "Lt(add(nat(memory.address(at)), memory.size(T)), 18446744073709551616)",
    );
}

/// The cell of a `u64` is at a multiple of eight and ends below `2^64`, so
/// it ends eight below `2^64` or more: a cell of `u64` one byte further
/// still ends below `2^64`, which is what a tag in the low bit owes
/// `with_address` (`lang.md` 2.10).
#[test]
fn a_cell_one_byte_into_an_aligned_cell_ends_inside() {
    holds_by_the_token(
        U64,
        AT_U64,
        "Lt(add(add(nat(memory.address(at)), 1), memory.size(T)), 18446744073709551616)",
    );
}

/// The call takes the access and gives it back: the function still gives
/// its access, and `placed` is called once for one address.
#[test]
fn the_access_is_given_back_and_the_fact_is_stated_once() {
    let out = run(&format!(
        "{U64}pub probe = function (at: Ref(T), x: 0 T, access: Access(at, x))\n\
         \x20   -> (value: T, after: 0 T, access: Access(at, after)) {{\n\
         \x20   first: Lt(0, nat(memory.address(at))) = _;\n\
         \x20   mut at.deref = 7;\n\
         \x20   second: Eq(rem(nat(memory.address(at)), 4), 0) = _;\n\
         \x20   (value = at.deref)\n\
         }};\n"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert_eq!(out.dump.matches("= placed(").count(), 1, "{}", out.dump);
}

/// A goal that speaks of no address and of no layout holds as it does with
/// no token in scope: the call that states the facts is written, and the
/// goal is decided from the bound of its own number.
#[test]
fn a_goal_of_other_numbers_holds_beside_the_facts_of_a_token() {
    let out = run(&format!(
        "{U64}pub probe = function (at: Ref(T), x: 0 T, access: Access(at, x, part = _), n: u64)\n\
         \x20   -> (access) {{\n\
         \x20   fact: Le(nat(n), 18446744073709551615) = _;\n\
         }};\n"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(out.dump.contains("placed("), "{}", out.dump);
}

/// One function that states `goal` with a hole, under these binders.
fn stating(binders: &str, goal: &str) -> String {
    format!(
        "pub probe = function ({binders})\n\
         \x20   -> (fact: {goal}) {{\n\
         \x20   fact: {goal} = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// The same with the access among the binders, which the function gives
/// back.
fn stating_with(binders: &str, access: &str, goal: &str) -> String {
    format!(
        "pub probe = function ({binders}, {access})\n\
         \x20   -> (fact: {goal}, access) {{\n\
         \x20   fact: {goal} = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// The codes a run left.
fn codes(left: &Left) -> Vec<&str> {
    left.errors.iter().map(|(code, _)| code.as_str()).collect()
}

/// The part of an access to a cell that has a size is at most 1
/// (`bounded`), and nothing says so of a part that no token is held at.
#[test]
fn the_part_of_an_access_is_at_most_one() {
    let binders = "at: Ref(u64), x: 0 u64, p: memory.Part";
    let goal = "memory.PartLe(p, 1)";
    let held = run(&stating_with(
        binders,
        "access: Access(at, x, part = p)",
        goal,
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= bounded(").count(), 1, "{}", held.dump);
    let bare = run(&stating(
        &format!("{binders}, access: 0 Access(at, x, part = p)"),
        goal,
    ));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
    assert!(
        bare.errors
            .iter()
            .any(|(_, text)| text.contains("counterexample")),
        "{:?}",
        bare.errors
    );
}

/// `bounded` is of a cell that is not empty: at a type that nothing says
/// has a size the fact is not stated, and with `Lt(0, size(T))` in scope it
/// is.
#[test]
fn the_part_is_bounded_only_where_the_cell_has_a_size() {
    let goal = "memory.PartLe(p, 1)";
    let access = "access: Access(at, x, part = p)";
    let any = "T: Type, at: Ref(T), x: 0 T, p: memory.Part";
    let unsized_cell = run(&stating_with(any, access, goal));
    assert_eq!(
        codes(&unsized_cell),
        ["LUS3001"],
        "{:?}",
        unsized_cell.errors
    );
    assert!(
        !unsized_cell.dump.contains("bounded("),
        "{}",
        unsized_cell.dump
    );
    let sized = run(&stating_with(
        &format!("{any}, sized: Lt(0, memory.size(T))"),
        access,
        goal,
    ));
    assert_eq!(sized.errors, Vec::new(), "{}", sized.dump);
    assert!(sized.dump.contains("bounded("), "{}", sized.dump);
}

/// A whole access states no `bounded`: 1 is at most 1 with no fact.
#[test]
fn a_whole_access_states_no_bound() {
    let out = run(&stating_with(
        "at: Ref(u64), x: 0 u64",
        "access: Access(at, x)",
        "memory.PartLe(1, 1)",
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(!out.dump.contains("bounded("), "{}", out.dump);
}

/// An access to a cell that is frozen is below 1 (`below_frozen`), and
/// with no `Frozen` in scope nothing says so.
#[test]
fn an_access_beside_the_frozen_of_its_cell_is_below_one() {
    let binders = "at: Ref(u64), x: 0 u64, y: 0 u64, p: memory.Part";
    let access = "access: Access(at, x, part = p)";
    let goal = "memory.PartLt(p, 1)";
    let held = run(&stating_with(
        &format!("{binders}, pinned: memory.Frozen(at, y)"),
        access,
        goal,
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(
        held.dump.matches("= below_frozen(").count(),
        1,
        "{}",
        held.dump
    );
    let bare = run(&stating_with(binders, access, goal));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
    assert!(
        bare.errors
            .iter()
            .any(|(_, text)| text.contains("counterexample")),
        "{:?}",
        bare.errors
    );
}

/// The access holds what the `Frozen` says: the two contents are one.
#[test]
fn an_access_holds_what_the_frozen_of_its_cell_says() {
    let binders = "at: Ref(u64), x: 0 u64, y: 0 u64, p: memory.Part";
    let access = "access: Access(at, x, part = p)";
    let goal = "Eq(.Init(x), .Init(y), T = Content(u64))";
    let held = run(&stating_with(
        &format!("{binders}, pinned: memory.Frozen(at, y)"),
        access,
        goal,
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    let bare = run(&stating_with(binders, access, goal));
    assert_eq!(bare.errors.len(), 1, "{:?}", bare.errors);
}

/// A function that gives a new address with its access, and one that asks
/// that the address it is given is not null.
const SOURCE_AND_SINK: &str = "\
pub source = function (at: Ref(u64), x: 0 u64, access: Access(at, x))
    -> (to: Ref(u64), y: 0 u64, access: Access(to, y)) {
    (to = at, y = x, access = access)
};
pub sink = function (to: Ref(u64), y: 0 u64, low: Lt(0, nat(memory.address(at = to))),
                     access: Access(to, y)) -> u64 {
    pinned = memory.freeze(at = to);
    0
};
";

/// A token that a call inside an expression gives has its facts right
/// after the binding the checker writes for the call (`lang.md` 4.6): the
/// statement the call stands in reads them.
#[test]
fn a_token_that_arrives_inside_an_expression_has_its_facts_there() {
    let held = run(&format!(
        "{SOURCE_AND_SINK}\
         pub probe = function (at: Ref(u64), x: 0 u64, access: Access(at, x)) -> u64 {{\n\
         \x20   sink(to = source(at).to)\n\
         }};\n"
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(
        held.dump.matches("= placed(u64, source(at).to").count(),
        1,
        "{}",
        held.dump
    );
}

/// The same address with no token given beside it: nothing says that it is
/// not null.
#[test]
fn an_address_that_arrives_with_no_token_has_no_fact() {
    let bare = run(
        "pub source = function (at: Ref(u64)) -> (to: Ref(u64)) { (to = at) };\n\
         pub sink = function (to: Ref(u64), low: Lt(0, nat(memory.address(at = to)))) -> u64 { 0 };\n\
         pub probe = function (at: Ref(u64)) -> u64 {\n\
         \x20   sink(to = source(at).to)\n\
         };\n",
    );
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
}

/// The `Frozen` of the cell is found where it is a field of a record in
/// scope, as the search finds it (`lang.md` 4.6).
#[test]
fn the_frozen_of_a_cell_is_found_in_a_field_of_a_record() {
    let binders = "at: Ref(u64), x: 0 u64, y: 0 u64, p: memory.Part";
    let held = run(&stating_with(
        &format!("{binders}, kept: (pinned: memory.Frozen(at, y), count: u64)"),
        "access: Access(at, x, part = p)",
        "memory.PartLt(p, 1)",
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(
        held.dump.matches("= below_frozen(").count(),
        1,
        "{}",
        held.dump
    );
}

/// The move from a cell to its bytes reads the `Aligned` that was stated
/// of the access where it came into scope: `placed` is called once for the
/// address of the cell.
#[test]
fn the_move_to_the_bytes_reads_the_fact_that_was_stated() {
    let out = run("bytes = std.bytes;\n\
         pub keep = function (at: Ref(Array(Byte, 8)), cells: 0 Array(Byte, 8),\n\
         \x20                    access: Access(at, cells)) -> u64 {\n\
         \x20   pinned = memory.freeze(at);\n\
         \x20   0\n\
         };\n\
         pub over = function (word: Ref(u64), v: 0 u64, access: Access(word, v)) -> u64 {\n\
         \x20   keep(at = bytes.bytes_of(at = word))\n\
         };\n");
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(out.dump.contains("= as_bytes("), "{}", out.dump);
    assert_eq!(
        out.dump.matches("= placed(u64, word").count(),
        1,
        "{}",
        out.dump
    );
}

/// Two accesses to cells of `u64` beside a goal that names both addresses,
/// with the parts each access is held at.
fn two_cells(left: &str, right: &str, goal: &str) -> String {
    format!(
        "pub probe = function (p: Ref(u64), q: Ref(u64), x: 0 u64, y: 0 u64,\n\
         \x20                    left: {left}, right: {right})\n\
         \x20   -> (fact: {goal}, left, right) {{\n\
         \x20   fact: {goal} = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// Two whole accesses are at two addresses (`apart`): a goal that names
/// both is decided by the fact, in either order.
#[test]
fn two_whole_accesses_are_at_two_addresses() {
    for goal in ["Not(Eq(p, q))", "Not(Eq(q, p))"] {
        let held = run(&two_cells("Access(p, x)", "Access(q, y)", goal));
        assert_eq!(held.errors, Vec::new(), "{}", held.dump);
        assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
    }
}

/// A binder a call leaves out is a hole as `_` is: its goal names both
/// addresses, and the fact of the pair decides it (`lang.md` 4.6).
#[test]
fn a_binder_left_out_that_names_two_addresses_reads_their_pair() {
    let text = "pub extern differ: function (a: Ref(u64), b: Ref(u64), apart: Not(Eq(a, b))) -> u64;\n\
                pub probe = function (p: Ref(u64), q: Ref(u64), x: 0 u64, y: 0 u64,\n\
                \x20                    left: Access(p, x), right: Access(q, y))\n\
                \x20   -> (got: u64, left, right) {\n\
                \x20   r = differ(a = p, b = q);\n\
                \x20   (got = r)\n\
                };\n";
    let held = run(text);
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
}

/// Two accesses given back at the exit, beside a fact of the result that
/// names both addresses, with the parts each access is held at.
fn given_back(left: &str, right: &str, goal: &str) -> String {
    format!(
        "pub probe = function (p: Ref(u64), q: Ref(u64), r: Ref(u64), x: 0 u64, y: 0 u64,\n\
         \x20                    left: {left}, right: {right})\n\
         \x20   -> (left, right, fact: {goal}) {{\n\
         }};\n"
    )
}

/// A fact of the result that the body leaves out is a hole at the exit, and
/// the exit gives back the two tokens it names: the pair is stated in front
/// of the exit, before the result takes them (`lang.md` 4.6).
#[test]
fn a_result_that_gives_two_tokens_back_reads_their_pair() {
    for goal in ["Not(Eq(p, q))", "Not(Eq(q, p))"] {
        let held = run(&given_back("Access(p, x)", "Access(q, y)", goal));
        assert_eq!(held.errors, Vec::new(), "{}", held.dump);
        assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
    }
}

/// A call that takes two tokens and asks a fact that names both: the pair
/// is stated in front of the call, which takes the tokens it gives back.
#[test]
fn a_call_that_takes_two_tokens_reads_their_pair_first() {
    let text = "pub extern differ: function (a: Ref(u64), b: Ref(u64), x: 0 u64, y: 0 u64,\n\
                \x20                           left: Access(a, x), right: Access(b, y),\n\
                \x20                           apart: Not(Eq(a, b))) -> (left, right);\n\
                pub probe = function (p: Ref(u64), q: Ref(u64), x: 0 u64, y: 0 u64,\n\
                \x20                    left: Access(p, x), right: Access(q, y))\n\
                \x20   -> (left, right) {\n\
                \x20   differ(a = p, b = q);\n\
                };\n";
    let held = run(text);
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
}

/// Two halves of one cell sum to 1, not above: nothing says the addresses
/// differ. A goal that names one address of the two reads no pair.
#[test]
fn a_result_reads_no_pair_where_it_is_not_decided_or_not_named() {
    for (left, right, goal) in [
        ("Access(p, x, 1/2)", "Access(q, y, 1/2)", "Not(Eq(p, q))"),
        ("Access(p, x)", "Access(q, y)", "Not(Eq(p, r))"),
    ] {
        let bare = run(&given_back(left, right, goal));
        assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
        assert!(!bare.dump.contains("= apart("), "{}", bare.dump);
    }
}

/// With the second access only mentioned, or with two halves, whose parts
/// do not sum above 1, nothing says that the addresses differ.
#[test]
fn two_addresses_are_not_apart_without_two_parts_above_one() {
    let goal = "Not(Eq(p, q))";
    for (left, right) in [
        ("Access(p, x)", "0 Access(q, y)"),
        ("Access(p, x, 1/2)", "Access(q, y, 1/2)"),
    ] {
        let bare = run(&two_cells(left, right, goal));
        assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
        assert!(!bare.dump.contains("= apart("), "{}", bare.dump);
    }
}

/// A goal that names neither address states no pair.
#[test]
fn a_goal_that_names_no_address_states_no_pair() {
    let out = run(&two_cells("Access(p, x)", "Access(q, y)", "Le(0, 1)"));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(!out.dump.contains("= apart("), "{}", out.dump);
}

/// Two accesses to cells of `u64` beside `more` binders, and a hole of
/// `goal` (`lang.md` 4.6).
fn two_cells_beside(more: &str, goal: &str) -> String {
    format!(
        "pub probe = function (p: Ref(u64), q: Ref(u64), x: 0 u64, y: 0 u64, {more},\n\
         \x20                    left: Access(p, x), right: Access(q, y))\n\
         \x20   -> (fact: {goal}, left, right) {{\n\
         \x20   fact: {goal} = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// A problem reads a hypothesis through a chain of variables: the goal
/// names `r`, `Eq(r, s)` ties `r` to `s`, and `Eq(s, q)` ties `s` to `q`, so
/// the goal names `q` and reads the pair of `p` and `q` (`lang.md` 4.6).
#[test]
fn a_hypothesis_is_read_through_a_second_hypothesis() {
    let held = run(&two_cells_beside(
        "r: Ref(u64), s: Ref(u64), tied: Eq(r, s), via: Eq(s, q)",
        "Not(Eq(p, r))",
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
}

/// A goal that mentions no variable reads no hypothesis, though one in
/// scope names both addresses: it states no pair (`lang.md` 4.6).
#[test]
fn a_goal_that_mentions_no_variable_reads_no_hypothesis() {
    let out = run(&two_cells_beside(
        "order: Le(nat(memory.address(at = p)), nat(memory.address(at = q)))",
        "Le(0, 1)",
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(!out.dump.contains("= apart("), "{}", out.dump);
}

/// Two accesses at one address hold one content (`agree`), and with the
/// second only mentioned nothing says so.
#[test]
fn two_accesses_at_one_address_hold_one_content() {
    let goal = "Eq(.Init(x), .Init(y), T = Content(u64))";
    let held = run(&two_cells("Access(p, x, 1/2)", "Access(p, y, 1/2)", goal));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= agree(u64").count(), 1, "{}", held.dump);
    let bare = run(&two_cells("Access(p, x, 1/2)", "0 Access(p, y, 1/2)", goal));
    assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
}

/// Two cells and a third address `r` that a hypothesis ties to `q`, with
/// what the function does written as its body.
fn tied(right: &str, more: &str, result: &str, body: &str) -> String {
    format!(
        "pub peek = function (at: Ref(u64), held: 0 u64, access: Access(at, held))\n\
         \x20   -> (count: u64, access) {{\n\
         \x20   (count = at.deref)\n\
         }};\n\
         pub keep = function (at: Ref(u64), alloc: memory.Alloc(at)) -> u64 {{\n\
         \x20   memory.leak(at);\n\
         \x20   0\n\
         }};\n\
         pub probe = function (p: Ref(u64), q: Ref(u64), r: Ref(u64), x: 0 u64, y: 0 u64,\n\
         \x20                    tied: Eq(r, q), left: Access(p, x), right: {right}{more})\n\
         \x20   -> ({result}) {{\n\
         {body}\
         }};\n"
    )
}

/// The closure reads a hypothesis that two values differ (`lang.md` 3.2):
/// from `Not(Eq(p, q))`, which `apart` gives, and `Eq(r, q)`, the address
/// `p` is not `r`. With the second access only mentioned nothing says so.
#[test]
fn an_address_tied_to_a_second_token_is_apart_from_the_first() {
    let goal = "fact: Not(Eq(p, r))";
    let body = "    fact: Not(Eq(p, r)) = _;\n    (fact)\n";
    let held = run(&tied(
        "Access(q, y)",
        "",
        &format!("{goal}, left, right"),
        body,
    ));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
    let bare = run(&tied("0 Access(q, y)", "", &format!("{goal}, left"), body));
    assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
}

/// A hypothesis that two values differ, whose two sides the closure makes
/// equal, is a contradiction: it decides an equality goal in scope.
#[test]
fn two_whole_accesses_at_one_address_are_a_contradiction() {
    let program = |right: &str, back: &str| {
        format!(
            "pub probe = function (p: Ref(u64), q: Ref(u64), x: 0 u64, y: 0 u64, a: u64, b: u64,\n\
             \x20                    same: Eq(p, q), left: Access(p, x), right: {right})\n\
             \x20   -> (fact: Eq(a, b), left{back}) {{\n\
             \x20   fact: Eq(a, b) = _;\n\
             \x20   (fact)\n\
             }};\n"
        )
    };
    let held = run(&program("Access(q, y)", ", right"));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(held.dump.matches("= apart(u64").count(), 1, "{}", held.dump);
    let bare = run(&program("0 Access(q, y)", ""));
    assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
}

/// A read at `r` is answered by the access at the address `r` is tied to:
/// the same-address rule of 3.2 answers it, with the first access apart or
/// not.
#[test]
fn a_request_at_a_tied_address_is_answered_by_the_token_there() {
    let out = run(&tied(
        "Access(q, y)",
        "",
        "count: u64, left, right",
        "    (count) = peek(at = r);\n    (count)\n",
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
}

/// A request for the `Alloc` at `r` compares `r` with the address `p` of
/// the one `Alloc` in scope. With two whole accesses the pair is stated and
/// the comparison is decided apart: there is no `Alloc` at `r` (LUS4018).
/// With the second access only mentioned it is not decided (LUS4008).
#[test]
fn a_request_at_a_tied_address_is_decided_apart_from_a_first_token() {
    let body = "    count = keep(at = r);\n    (count)\n";
    let held = run(&tied(
        "Access(q, y)",
        ", mine: memory.Alloc(p)",
        "count: u64, left, right, mine",
        body,
    ));
    assert_eq!(codes(&held), ["LUS4018"], "{:?}", held.errors);
    let bare = run(&tied(
        "0 Access(q, y)",
        ", mine: memory.Alloc(p)",
        "count: u64, left, mine",
        body,
    ));
    assert_eq!(codes(&bare), ["LUS4008"], "{:?}", bare.errors);
}

/// `.Init` is injective (`lang.md` 3.2): two accesses at one address hold
/// one value, at the type of the cell.
#[test]
fn two_accesses_at_one_address_hold_one_value() {
    let goal = "Eq(x, y)";
    let held = run(&two_cells("Access(p, x, 1/2)", "Access(p, y, 1/2)", goal));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    let bare = run(&two_cells("Access(p, x, 1/2)", "0 Access(p, y, 1/2)", goal));
    assert_eq!(codes(&bare), ["LUS3002"], "{:?}", bare.errors);
}

/// The goal `Empty` is decided by the same contradiction, so a goal of 3.1
/// holds beside it once the program states `Empty`.
#[test]
fn the_contradiction_of_two_whole_accesses_proves_empty() {
    let out = run(
        "pub probe = function (p: Ref(u64), q: Ref(u64), x: 0 u64, y: 0 u64, a: u64,\n\
         \x20                    same: Eq(p, q), left: Access(p, x), right: Access(q, y))\n\
         \x20   -> (fact: Lt(nat(a), 1), left, right) {\n\
         \x20   none: Empty = _;\n\
         \x20   fact: Lt(nat(a), 1) = _;\n\
         \x20   (fact)\n\
         };\n",
    );
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
}

/// A hypothesis of function type from an order to an order is a guarded
/// fact of 3.1: with its guard in scope the goal holds, and without the
/// hypothesis it does not.
#[test]
fn a_hypothesis_of_function_type_is_read_as_a_guarded_fact() {
    let program = |rule: &str| {
        format!(
            "pub probe = function (a: Nat, b: Nat, c: Nat, {rule}below: Lt(a, b))\n\
             \x20   -> Le(c, b) {{\n\
             \x20   _\n\
             }};\n"
        )
    };
    let held = run(&program("rule: function (g: Lt(a, b)) -> Le(c, a), "));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    let bare = run(&program(""));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
}

/// Two ranges of one array, with what the function is given of the second.
fn two_ranges(right: &str, back: &str) -> String {
    format!(
        "pub probe = function (n: Nat, at: Ref(Array(u64, n)), i: Nat, m: Nat, j: Nat, k: Nat,\n\
         \x20                    x: 0 Array(u64, m), y: 0 Array(u64, k),\n\
         \x20                    some: Lt(0, m), more: Lt(0, k), meet: Lt(j, add(i, m)),\n\
         \x20                    left: Access(memory.at_offset(at, i, count = m), x),\n\
         \x20                    right: {right})\n\
         \x20   -> (fact: Le(add(j, k), i), left{back}) {{\n\
         \x20   fact: Le(add(j, k), i) = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// Two whole accesses to two ranges of one array do not meet
/// (`apart_ranges`): where the second starts before the first ends, it ends
/// at or before its start. With the second access only mentioned, or held
/// at a half beside a half, nothing says so.
#[test]
fn two_ranges_of_one_array_do_not_meet() {
    let second = "memory.at_offset(at, j, count = k)";
    let held = run(&two_ranges(&format!("Access({second}, y)"), ", right"));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert_eq!(
        held.dump.matches("= apart_ranges(").count(),
        1,
        "{}",
        held.dump
    );
    let bare = run(&two_ranges(&format!("0 Access({second}, y)"), ""));
    assert_eq!(codes(&bare), ["LUS3001"], "{:?}", bare.errors);
    assert!(!bare.dump.contains("= apart_ranges("), "{}", bare.dump);
}
