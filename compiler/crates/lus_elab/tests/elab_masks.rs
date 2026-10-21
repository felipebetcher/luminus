//! The two rules of masks (`lang.md` 4.8), from source. A `Mask`, a
//! `RootMask`, an `Above` and an `Opened` are never stored: LUS4025 stands
//! at a field of a `type`, and at a hole of `NoMask` that fails, which is
//! how the state given to `spawn`, the content of an invariant and the kept
//! part of a `Trade` are held. The `RootMask` of the
//! first thread is in scope in `main` from its first statement, with no
//! name, and `main` may leave it (`lang.md` 4.2).

mod elab_lib;

use lus_diag::text::render_text;
use lus_elab::{passes, top};

/// The prelude: the numbers, a type with one value and `NoMask`.
const PRELUDE: &str = "pub Nat = type { pub Zero, pub Succ(pred: Self) };\n\
     pub Unit = 0 type { pub Unit };\n\
     pub extern NoMask: function (S: Type) -> 0 Type;\n";

/// The machine: `u64`.
const MACHINE: &str = crate::machine!();

/// The `Host`, which `main` takes and gives back.
const EFFECTS: &str = "pub extern Host: tracked Type;\n";

/// The threads, the masks and `create`, as the library declares them. The
/// content of `create` is a family over the name of the invariant, and so is
/// the fact that it mentions no mask.
const INVARIANT: &str = "pub extern ThreadId: 0 Type;\n\
     pub extern first: ThreadId;\n\
     pub extern Name: 0 Type;\n\
     pub Kind = 0 type { pub Atomic, pub Local(thread: ThreadId) };\n\
     pub extern Token: tracked Type;\n\
     pub extern RootMask: function (thread: ThreadId) -> tracked Type;\n\
     pub extern Mask: function (thread: ThreadId, bound: Nat) -> tracked Type;\n\
     pub extern Above: function (thread: ThreadId, bound: Nat) -> tracked Type;\n\
     pub extern Opened: function (name: Name, kind: Kind, thread: ThreadId, bound: Nat)\n\
     \x20   -> tracked Type;\n\
     pub extern take_mask: tracked function (thread: ThreadId, bound: Nat, root: RootMask(thread))\n\
     \x20   -> (mask: Mask(thread, bound), above: Above(thread, bound));\n\
     pub extern give_mask: tracked function (\n\
     \x20   thread: ThreadId,\n\
     \x20   bound: Nat,\n\
     \x20   mask: Mask(thread, bound),\n\
     \x20   above: Above(thread, bound),\n\
     ) -> (root: RootMask(thread));\n\
     pub extern create: tracked function (\n\
     \x20   P: function (name: Name) -> tracked Type,\n\
     \x20   plain: function (name: Name) -> NoMask(P(name)),\n\
     \x20   token: Token,\n\
     ) -> (token: Token);\n";

/// `spawn`, which keeps a state.
const THREADS: &str = "(u64) = std.machine;\n\
     pub extern spawn: function (S: Type, state: S, plain: NoMask(S)) -> u64;\n";

/// `Trade`, and `make`, which keeps a part of the tokens in scope.
const TRADE: &str = "(Nat) = std.prelude;\n\
     (Token) = std.invariant;\n\
     pub extern Trade: function (Give: tracked Type, Get: tracked Type, bound: Nat = .Zero)\n\
     \x20   -> tracked Type;\n\
     pub extern make: tracked function (Kept: tracked Type, plain: NoMask(Kept), token: Token)\n\
     \x20   -> (token: Token);\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Nat, Unit, NoMask) = std.prelude;\n\
     (u64) = std.machine;\n\
     (Host) = std.effects;\n\
     (ThreadId, first, Name, Kind, Token, RootMask, Mask, Above, Opened, take_mask, give_mask,\n\
     \x20   create) = std.invariant;\n\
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
        "Keeper = tracked type (thread: ThreadId, bound: Nat) {\n\
         \x20   pub Keeper(mask: Mask(thread, bound)),\n\
         };\n",
    );
    assert!(shown.contains("Mask(thread, bound)"), "{shown}");
    assert!(shown.contains("a field of a `type`"), "{shown}");
}

#[test]
fn a_root_mask_in_a_field_is_refused() {
    let shown = stored("Keeper = tracked type { pub Keeper(root: RootMask(first)) };\n");
    assert!(shown.contains("RootMask(invariant.first)"), "{shown}");
}

#[test]
fn an_above_in_a_field_is_refused() {
    let shown = stored(
        "Keeper = tracked type (thread: ThreadId) {\n\
         \x20   pub Keeper(above: Above(thread, .Zero)),\n\
         };\n",
    );
    assert!(shown.contains("Above(thread, 0)"), "{shown}");
}

#[test]
fn an_opened_in_a_field_is_refused() {
    let shown = stored(
        "Keeper = tracked type (name: Name, thread: ThreadId) {\n\
         \x20   pub Keeper(open: Opened(name, .Atomic, thread, .Zero)),\n\
         };\n",
    );
    assert!(shown.contains("Opened(name, Atomic, thread, 0)"), "{shown}");
}

#[test]
fn a_mask_under_a_tuple_in_a_field_is_refused_with_its_path() {
    let shown = stored(
        "Keeper = tracked type (thread: ThreadId) {\n\
         \x20   pub Keeper(both: (token: Token, mask: Mask(thread, .Zero))),\n\
         };\n",
    );
    assert!(shown.contains("Mask(thread, 0)"), "{shown}");
    assert!(shown.contains("path: mask"), "{shown}");
}

#[test]
fn a_mask_as_a_parameter_of_a_former_in_a_field_is_refused() {
    let shown = stored(
        "Box = tracked type (T: tracked Type) { pub Box(value: T) };\n\
         Keeper = tracked type (thread: ThreadId) {\n\
         \x20   pub Keeper(inner: Box(Mask(thread, .Zero))),\n\
         };\n",
    );
    assert!(shown.contains("Box(invariant.Mask(thread, 0))"), "{shown}");
    assert!(shown.contains("path: value"), "{shown}");
}

#[test]
fn a_function_over_a_mask_in_a_field_is_accepted() {
    // The binders and the result of a function are where a mask stands.
    accepted(
        "Step = 0 type (thread: ThreadId) {\n\
         \x20   pub Step(step: tracked function (mask: Mask(thread, .Zero)) -> (mask)),\n\
         };\n",
    );
}

// ---- the accepted counterparts ----------------------------------------------

#[test]
fn a_mask_is_a_binder_and_a_result() {
    accepted(
        "pass = tracked function (thread: ThreadId, bound: Nat, mask: Mask(thread, bound))\n\
         \x20   -> (mask) {\n\
         };\n",
    );
}

#[test]
fn a_root_mask_goes_through_take_and_give() {
    accepted(
        "turn = tracked function (thread: ThreadId, root: RootMask(thread))\n\
         \x20   -> (root: RootMask(thread)) {\n\
         \x20   take_mask(bound = .Zero);\n\
         \x20   give_mask();\n\
         };\n",
    );
}

// ---- the state given to `spawn` ---------------------------------------------

#[test]
fn a_state_with_a_mask_is_refused_at_spawn() {
    let shown = stored(
        "start = function (thread: ThreadId, state: (count: u64, mask: Mask(thread, .Zero)))\n\
         \x20   -> u64 {\n\
         \x20   spawn(state)\n\
         };\n",
    );
    assert!(shown.contains("Mask(thread, 0)"), "{shown}");
}

#[test]
fn a_state_with_a_root_mask_is_refused_at_spawn() {
    let shown = stored(
        "start = function (state: (root: RootMask(first))) -> u64 {\n\
         \x20   spawn(state)\n\
         };\n",
    );
    assert!(
        shown.contains("invariant.RootMask(invariant.first)"),
        "{shown}"
    );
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
         \x20   create(P = function (name) { (open: Opened(name, .Atomic, thread, .Zero)) });\n\
         };\n",
    );
    assert!(shown.contains("Opened(name, Atomic, thread, 0)"), "{shown}");
}

#[test]
fn a_content_with_a_mask_is_refused_at_create() {
    let shown = stored(
        "share = tracked function (thread: ThreadId, token: Token) -> (token: Token) {\n\
         \x20   create(P = function (name) { Mask(thread, .Zero) });\n\
         };\n",
    );
    assert!(shown.contains("Mask(thread, 0)"), "{shown}");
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

#[test]
fn a_kept_part_with_an_above_is_refused_at_make() {
    let shown = stored(
        "deal = tracked function (thread: ThreadId, token: Token) -> (token: Token) {\n\
         \x20   trade.make(Kept = (token: Token, above: Above(thread, .Zero)));\n\
         };\n",
    );
    assert!(shown.contains("Above(thread, 0)"), "{shown}");
}

#[test]
fn a_kept_part_with_a_mask_is_refused_at_make() {
    let shown = stored(
        "deal = tracked function (thread: ThreadId, token: Token) -> (token: Token) {\n\
         \x20   trade.make(Kept = Mask(thread, .Zero));\n\
         };\n",
    );
    assert!(shown.contains("Mask(thread, 0)"), "{shown}");
}

#[test]
fn a_kept_part_with_no_mask_is_accepted_at_make() {
    accepted(
        "deal = tracked function (token: Token) -> (token: Token) {\n\
         \x20   trade.make(Kept = (token: Token));\n\
         };\n",
    );
}

// ---- the `RootMask` of `main` -----------------------------------------------

/// A tracked function that takes the `Mask` of the first thread and gives it
/// back.
const WORK: &str = "work = tracked function (bound: Nat, mask: Mask(first, bound)) -> (mask) {\n\
     };\n";

#[test]
fn main_takes_a_mask_from_its_root_and_gives_it_back() {
    accepted(&format!(
        "{WORK}\
         main = function (host: Host) -> (host) {{\n\
         \x20   take_mask(bound = .Succ(.Zero));\n\
         \x20   work();\n\
         \x20   give_mask();\n\
         }};\n"
    ));
}

#[test]
fn main_leaves_its_root() {
    accepted("main = function (host: Host) -> (host) {\n};\n");
}

#[test]
fn main_does_not_leave_a_mask() {
    // The `Mask` and the `Above` are no `RootMask`: they are given back.
    let (codes, shown) = run("main = function (host: Host) -> (host) {\n\
         \x20   take_mask(bound = .Zero);\n\
         };\n");
    assert!(!codes.is_empty(), "{shown}");
    assert!(codes.iter().all(|code| code == "LUS4001"), "{shown}");
}

#[test]
fn main_takes_its_mask_once() {
    // The `RootMask` is not in scope while its `Mask` is out.
    let (codes, shown) = run("main = function (host: Host) -> (host) {\n\
         \x20   take_mask(bound = .Zero);\n\
         \x20   take_mask(bound = .Zero);\n\
         };\n");
    assert_eq!(codes, vec!["LUS4018".to_string()], "{shown}");
    assert!(shown.contains("went to `take_mask` at line 9"), "{shown}");
}

#[test]
fn a_function_that_is_not_main_has_no_root() {
    let (codes, shown) = run("other = function (host: Host) -> (host) {\n\
         \x20   take_mask(bound = .Zero);\n\
         \x20   give_mask();\n\
         };\n");
    assert!(!codes.is_empty(), "{shown}");
    assert!(shown.contains("RootMask"), "{shown}");
}

#[test]
fn a_function_that_is_not_main_does_not_leave_a_root() {
    refused(
        "LUS4001",
        "other = function (host: Host, root: RootMask(first)) -> (host) {\n};\n",
    );
}

#[test]
fn a_lambda_of_main_does_not_leave_a_root() {
    refused(
        "LUS4001",
        "main = function (host: Host) -> (host) {\n\
         \x20   drop = tracked function (root: RootMask(first)) {\n\
         \x20   };\n\
         };\n",
    );
}

// ---- a hole of `NoMask` -----------------------------------------------------

#[test]
fn a_hole_of_no_mask_over_a_mask_is_refused() {
    let shown = stored(
        "wrong = function (t: ThreadId) -> NoMask(Mask(t, .Succ(.Zero))) {\n\
         \x20   _\n\
         };\n",
    );
    assert!(
        shown.contains("`invariant.Mask(t, 1)` is a mask"),
        "{shown}"
    );
}

#[test]
fn a_hole_of_no_mask_over_a_tuple_that_holds_an_above_is_refused_with_its_path() {
    let shown = stored(
        "wrong = function (t: ThreadId) -> NoMask((a: u64, m: Above(t, .Succ(.Zero)))) {\n\
         \x20   _\n\
         };\n",
    );
    assert!(shown.contains("Above(t, 1)"), "{shown}");
    assert!(shown.contains("path: m"), "{shown}");
}

#[test]
fn a_hole_of_no_mask_over_a_function_type_is_decided() {
    // The binders and the result of a function are where a mask stands.
    accepted(
        "fine = function (t: ThreadId)\n\
         \x20   -> NoMask(tracked function (m: Mask(t, .Succ(.Zero))) -> (m)) {\n\
         \x20   _\n\
         };\n",
    );
}

#[test]
fn a_hole_of_no_mask_over_a_trade_is_decided() {
    // `Give` and `Get` are the binder and the result of the step.
    accepted(
        "fine = function (t: ThreadId) -> NoMask(trade.Trade(Mask(t, .Succ(.Zero)), Unit)) {\n\
         \x20   _\n\
         };\n",
    );
}

#[test]
fn a_hole_of_no_mask_over_a_type_variable_reads_the_fact_in_scope() {
    accepted(
        "fine = function (S: Type, plain: NoMask(S)) -> NoMask((a: u64, s: S)) {\n\
         \x20   _\n\
         };\n",
    );
}

#[test]
fn a_hole_of_no_mask_over_a_type_variable_with_no_fact_is_refused() {
    let shown = stored(
        "wrong = function (S: Type) -> NoMask(S) {\n\
         \x20   _\n\
         };\n",
    );
    assert!(shown.contains("a fact `NoMask(S)`"), "{shown}");
}
