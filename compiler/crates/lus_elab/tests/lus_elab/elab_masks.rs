//! The two rules of masks (`lang.md` 4.8), from source. A `Mask` and an
//! `Opened` are never stored: LUS4025 stands at a field of a `type`, and at
//! a hole of `NoMask` that fails, which is how the state given to `spawn`,
//! the content of an invariant and the kept part of a `Trade` are held. The
//! `Mask` of the first thread at `.Top` is in scope in `main` from its first
//! statement, with no name, and `main` may leave it (`lang.md` 4.2).

use crate::elab_lib;
use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: the numbers, a type with one value, the lists and `NoMask`.
const PRELUDE: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Unit = ghost type { public Unit };\n\
     public List = ghost type (T: Type) { public Nil, public Prepend(head: T, tail: Self(T)) };\n\
     public external NoMask: function (S: Type) -> ghost Type;\n";

/// The machine: `u64`.
const MACHINE: &str = crate::machine!();

/// The `Host`, over what the program did, which `main` takes with nothing
/// done and gives back.
const EFFECTS: &str = "(List) = std.prelude;\n\
     public Event = ghost type { public Event };\n\
     public external Host: function (done: List(Event)) -> tracked Type;\n";

/// The threads, the masks and `create`, as the library declares them, and
/// `lower`, which does to a `Mask` what `open` does. The content of `create`
/// is a family over the name of the invariant, and so is the fact that it
/// mentions no mask.
const INVARIANT: &str = "public external ThreadId: ghost Type;\n\
     public external first: ThreadId;\n\
     public external Name: ghost Type;\n\
     public Kind = ghost type { public Atomic, public Local(thread: ThreadId) };\n\
     public external Token: tracked Type;\n\
     public Bound = ghost type { public Top, public At(level: Natural) };\n\
     public external Mask: function (thread: ThreadId, bound: Bound) -> tracked Type;\n\
     public external Opened: function (name: Name, kind: Kind, thread: ThreadId, bound: Bound)\n\
     \x20   -> tracked Type;\n\
     public external lower: tracked function (thread: ThreadId, mask: Mask(thread, .Top))\n\
     \x20   -> (mask: Mask(thread, .At(.Zero)));\n\
     public external create: tracked function (\n\
     \x20   P: function (name: Name) -> tracked Type,\n\
     \x20   plain: function (name: Name) -> NoMask(P(name)),\n\
     \x20   token: Token,\n\
     ) -> (token: Token);\n";

/// `spawn`, which keeps a state.
const THREADS: &str = "(u64) = std.machine;\n\
     public external spawn: function (S: Type, state: S, plain: NoMask(S)) -> u64;\n";

/// `Trade`, and `make`, which keeps a part of the tokens in scope.
const TRADE: &str = "(Natural) = std.prelude;\n\
     (Token) = std.invariant;\n\
     public external Trade: function (Give: tracked Type, Get: tracked Type, bound: Natural = .Zero)\n\
     \x20   -> tracked Type;\n\
     public external make: tracked function (Kept: tracked Type, plain: NoMask(Kept), token: Token)\n\
     \x20   -> (token: Token);\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Natural, Unit, NoMask) = std.prelude;\n\
     (u64) = std.machine;\n\
     (Host) = std.effects;\n\
     (ThreadId, first, Name, Kind, Token, Bound, Mask, Opened, lower, create) = std.invariant;\n\
     (spawn) = std.threads;\n\
     trade = std.trade;\n";

/// The codes of the errors of one file over the library, and their text.
fn run(text: &str) -> (Vec<String>, String) {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/effects.lus", EFFECTS),
        ("lib/invariant.lus", INVARIANT),
        ("lib/threads.lus", THREADS),
        ("lib/trade.lus", TRADE),
        ("main.lus", &main),
    ]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    let codes = diagnostics
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    let text = diagnostics
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect::<Vec<String>>()
        .join("\n");
    (codes, text)
}

/// One run that has to pass.
fn accepted(text: &str) {
    let (codes, shown) = run(text);
    assert_eq!(codes, Vec::<String>::new(), "{shown}");
}

/// One run that gives one error of this code, and its text.
fn refused(code: &str, text: &str) -> String {
    let (codes, shown) = run(text);
    assert_eq!(codes, vec![code.to_string()], "{shown}");
    shown
}

/// One run that gives LUS4025 once, and its text.
fn stored(text: &str) -> String {
    refused("LUS4025", text)
}

// ---- a field of a `type` ----------------------------------------------------

#[test]
fn a_mask_in_a_field_is_refused() {
    let shown = stored(
        "Keeper = tracked type (thread: ThreadId, bound: Bound) {\n\
         \x20   public Keeper(mask: Mask(thread, bound)),\n\
         };\n",
    );
    assert!(shown.contains("Mask(thread, bound)"), "{shown}");
    assert!(shown.contains("a field of a `type`"), "{shown}");
}

#[test]
fn a_mask_at_the_top_in_a_field_is_refused() {
    let shown = stored("Keeper = tracked type { public Keeper(root: Mask(first, .Top)) };\n");
    assert!(shown.contains("Mask(first, Top)"), "{shown}");
}

#[test]
fn an_opened_in_a_field_is_refused() {
    let shown = stored(
        "Keeper = tracked type (name: Name, thread: ThreadId) {\n\
         \x20   public Keeper(open: Opened(name, .Atomic, thread, .At(.Zero))),\n\
         };\n",
    );
    assert!(
        shown.contains("Opened(name, Atomic, thread, At(0))"),
        "{shown}"
    );
}

#[test]
fn a_mask_under_a_tuple_in_a_field_is_refused_with_its_path() {
    let shown = stored(
        "Keeper = tracked type (thread: ThreadId) {\n\
         \x20   public Keeper(both: (token: Token, mask: Mask(thread, .At(.Zero)))),\n\
         };\n",
    );
    assert!(shown.contains("Mask(thread, At(0))"), "{shown}");
    assert!(shown.contains("path: mask"), "{shown}");
}

#[test]
fn a_mask_as_a_parameter_of_a_former_in_a_field_is_refused() {
    let shown = stored(
        "Box = tracked type (T: tracked Type) { public Box(value: T) };\n\
         Keeper = tracked type (thread: ThreadId) {\n\
         \x20   public Keeper(inner: Box(Mask(thread, .At(.Zero)))),\n\
         };\n",
    );
    assert!(shown.contains("Box(Mask(thread, At(0)))"), "{shown}");
    assert!(shown.contains("path: value"), "{shown}");
}

#[test]
fn a_function_over_a_mask_in_a_field_is_accepted() {
    // The binders and the result of a function are where a mask stands.
    accepted(
        "Step = ghost type (thread: ThreadId) {\n\
         \x20   public Step(step: tracked function (mask: Mask(thread, .At(.Zero))) -> (mask)),\n\
         };\n",
    );
}

// ---- the accepted counterparts ----------------------------------------------

#[test]
fn a_mask_is_a_binder_and_a_result() {
    accepted(
        "pass = tracked function (thread: ThreadId, bound: Bound, mask: Mask(thread, bound))\n\
         \x20   -> (mask) {\n\
         };\n",
    );
}

#[test]
fn a_mask_at_the_top_is_a_binder_and_a_result() {
    accepted(
        "turn = tracked function (thread: ThreadId, root: Mask(thread, .Top))\n\
         \x20   -> (root: Mask(thread, .Top)) {\n\
         };\n",
    );
}

// ---- the state given to `spawn` ---------------------------------------------

#[test]
fn a_state_with_a_mask_at_the_top_is_refused_at_spawn() {
    let shown = stored(
        "start = function (state: (root: Mask(first, .Top))) -> u64 {\n\
         \x20   spawn(state)\n\
         };\n",
    );
    assert!(shown.contains("Mask(first, Top)"), "{shown}");
}

#[test]
fn a_state_with_no_mask_is_accepted_at_spawn() {
    accepted(
        "start = function (state: (count: u64, token: Token)) -> u64 {\n\
         \x20   spawn(state)\n\
         };\n",
    );
}

// ---- the content of an invariant --------------------------------------------

#[test]
fn a_content_with_an_opened_is_refused_at_create() {
    let shown = stored(
        "share = tracked function (thread: ThreadId, token: Token) -> (token: Token) {\n\
         \x20   create(P = function (name) { (open: Opened(name, .Atomic, thread, .At(.Zero))) });\n\
         };\n",
    );
    assert!(
        shown.contains("Opened(name, Atomic, thread, At(0))"),
        "{shown}"
    );
}

#[test]
fn a_content_with_a_mask_is_refused_at_create() {
    let shown = stored(
        "share = tracked function (thread: ThreadId, token: Token) -> (token: Token) {\n\
         \x20   create(P = function (name) { Mask(thread, .At(.Zero)) });\n\
         };\n",
    );
    assert!(shown.contains("Mask(thread, At(0))"), "{shown}");
}

#[test]
fn a_content_with_no_mask_is_accepted_at_create() {
    accepted(
        "share = tracked function (token: Token) -> (token: Token) {\n\
         \x20   create(P = function (name) { (token: Token) });\n\
         };\n",
    );
}

// ---- the kept part of a `Trade` ---------------------------------------------

// ---- the `Mask` of `main` -------------------------------------------------

/// A tracked function that takes the `Mask` of the first thread and gives it
/// back.
const WORK: &str = "work = tracked function (bound: Bound, mask: Mask(first, bound)) -> (mask) {\n\
     };\n";

#[test]
fn main_passes_its_mask_on_and_leaves_it() {
    accepted(&format!(
        "{WORK}\
         main = function (host: Host(.Nil)) -> (host: Host(_)) {{\n\
         \x20   work();\n\
         }};\n"
    ));
}

#[test]
fn main_leaves_its_mask() {
    accepted("main = function (host: Host(.Nil)) -> (host: Host(_)) {\n};\n");
}

#[test]
fn main_does_not_leave_a_mask_below_the_top() {
    // An invariant is open where the `Mask` is below `.Top`: it is closed
    // before `main` ends.
    let (codes, shown) = run("main = function (host: Host(.Nil)) -> (host: Host(_)) {\n\
         \x20   lower();\n\
         };\n");
    assert_eq!(codes, vec!["LUS4001".to_string()], "{shown}");
}

#[test]
fn main_lowers_its_mask_once() {
    // A thread holds one `Mask`: once lowered, no `Mask` at `.Top` is left.
    let (codes, shown) = run("main = function (host: Host(.Nil)) -> (host: Host(_)) {\n\
         \x20   lower();\n\
         \x20   lower();\n\
         };\n");
    assert!(!codes.is_empty(), "{shown}");
    assert!(shown.contains("Mask"), "{shown}");
}

#[test]
fn a_function_that_is_not_main_has_no_mask() {
    let (codes, shown) = run(&format!(
        "{WORK}\
         other = function (host: Host(.Nil)) -> (host: Host(_)) {{\n\
         \x20   work();\n\
         }};\n"
    ));
    assert!(!codes.is_empty(), "{shown}");
    assert!(shown.contains("Mask"), "{shown}");
}

#[test]
fn a_function_that_is_not_main_does_not_leave_a_mask() {
    refused(
        "LUS4001",
        "other = function (host: Host(.Nil), root: Mask(first, .Top)) -> (host: Host(_)) {\n};\n",
    );
}

#[test]
fn a_lambda_of_main_does_not_leave_a_mask() {
    refused(
        "LUS4001",
        "main = function (host: Host(.Nil)) -> (host: Host(_)) {\n\
         \x20   drop = tracked function (root: Mask(first, .Top)) {\n\
         \x20   };\n\
         };\n",
    );
}

// ---- a hole of `NoMask` -----------------------------------------------------

#[test]
fn a_hole_of_no_mask_over_a_mask_is_refused() {
    let shown = stored(
        "wrong = function (t: ThreadId = _) -> NoMask(Mask(t, .At(.Successor(.Zero)))) {\n\
         \x20   _\n\
         };\n",
    );
    assert!(shown.contains("`Mask(t, At(1))` is a mask"), "{shown}");
}

#[test]
fn a_hole_of_no_mask_over_a_tuple_that_holds_an_opened_is_refused_with_its_path() {
    let shown = stored(
        "wrong = function (t: ThreadId = _, n: Name = _) -> NoMask((a: u64, m: Opened(n, .Atomic, t, .Top))) {\n\
         \x20   _\n\
         };\n",
    );
    assert!(shown.contains("Opened(n, Atomic, t, Top)"), "{shown}");
    assert!(shown.contains("path: m"), "{shown}");
}

#[test]
fn a_hole_of_no_mask_over_a_function_type_is_decided() {
    // The binders and the result of a function are where a mask stands.
    accepted(
        "fine = function (t: ThreadId = _)\n\
         \x20   -> NoMask(tracked function (m: Mask(t, .At(.Successor(.Zero)))) -> (m)) {\n\
         \x20   _\n\
         };\n",
    );
}

#[test]
fn a_hole_of_no_mask_over_a_trade_is_decided() {
    // `Give` and `Get` are the binder and the result of the step.
    accepted(
        "fine = function (t: ThreadId = _) -> NoMask(trade.Trade(Mask(t, .At(.Successor(.Zero))), Unit)) {\n\
         \x20   _\n\
         };\n",
    );
}

#[test]
fn a_hole_of_no_mask_over_a_type_variable_reads_the_fact_in_scope() {
    accepted(
        "fine = function (S: Type = _, plain: NoMask(S)) -> NoMask((a: u64, s: S)) {\n\
         \x20   _\n\
         };\n",
    );
}

#[test]
fn a_hole_of_no_mask_over_a_type_variable_with_no_fact_is_refused() {
    let shown = stored(
        "wrong = function (S: Type = _) -> NoMask(S) {\n\
         \x20   _\n\
         };\n",
    );
    assert!(shown.contains("a fact `NoMask(S)`"), "{shown}");
}
