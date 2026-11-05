//! The registers of the hardware in the kernel (`lang.md` 2.2 and 4.2). The
//! programs are source, elaborated over the library of the repository. The
//! kernel accepts what the text allows: a register written and read in
//! `main` through the `Device` bound at its start, left at its `}`. Each
//! refusal is then one change made to the terms, as a checker that was
//! wrong would give them: a `Device` mentioned outside the start of `main`,
//! one bound by a second function, and one that is the `Device` of another
//! address than its type says.

use lus_core::ids::{GlobalId, Ix, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{Form, LetData, Term, Written};
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

const PRELUDE: &str = include_str!("../../../../../std/prelude.lus");
const MACHINE: &str = include_str!("../../../../../std/machine.lus");
const MEMORY: &str = include_str!("../../../../../std/memory.lus");
const EFFECTS: &str = include_str!("../../../../../std/effects.lus");
const DEVICE: &str = include_str!("../../../../../std/device.lus");
const BYTES: &str = include_str!("../../../../../std/bytes.lus");
const GHOST: &str = include_str!("../../../../../std/logical.lus");
const INVARIANT: &str = include_str!("../../../../../std/invariant.lus");

/// Two registers, a function that takes the `Device` of one and gives it
/// back, two functions that a test rewrites, and `main`.
const PROGRAM: &str = "\
(Event, Host, Blocking) = std.effects;
(Pointer) = std.memory;
(Device) = std.device;
device = std.device;

public external UART0: Pointer(u64);
public external UART1: Pointer(u64);

send = function (byte: u64, held: Device(UART0)) -> (held) {
    device.write(at = UART0, value = byte);
};

keep = function (held: Device(UART0)) -> (held: Device(UART0)) {
    (held)
};

second = function (may: ghost Blocking, host: Host(.Nil)) -> (host: Host(_)) {
    (host)
};

public main = function (host: Host(.Nil)) -> (host: Host(_)) {
    send(byte = 65);
    seen = device.read(at = UART0).got;
    device.write(at = UART1, value = seen);
};
";

/// The files of a run, held in memory.
struct Memory {
    map: MemoryFiles,
}

impl Files for Memory {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        self.map
            .get(path)
            .map(str::to_string)
            .ok_or(ReadError::NotFound)
    }

    fn identity(&self, path: &str) -> Option<String> {
        self.map.get(path)?;
        Some(memory_files::plain(path))
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let dir = memory_files::plain(dir);
        let prefix = format!("{dir}/");
        let mut found: Vec<String> = self
            .map
            .paths()
            .filter_map(|path| path.strip_prefix(prefix.as_str()))
            .filter(|rest| rest.ends_with(".lus"))
            .map(str::to_string)
            .collect();
        if found.is_empty() {
            return None;
        }
        found.sort();
        Some(found)
    }
}

/// The global of `main.lus` with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

/// What the kernel refuses of the program, each definition by its name
/// with the reason, once `change` has rewritten its terms. The elaborator
/// and the passes over the core accept the program as it is written.
fn kernel_says(change: Change) -> Vec<(String, Why)> {
    kernel_says_of(PROGRAM, change)
}

/// The same of the program `text`.
fn kernel_says_of(text: &str, change: Change) -> Vec<(String, Why)> {
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/effects.lus", EFFECTS),
        ("lib/bytes.lus", BYTES),
        ("lib/device.lus", DEVICE),
        ("lib/logical.lus", GHOST),
        ("lib/invariant.lus", INVARIANT),
        ("main.lus", text),
    ]);
    let roots = vec![("std".to_string(), "lib".to_string())];
    let inputs = vec!["main.lus".to_string()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&Memory { map }, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let mut diagnostics = session.diagnostics().to_vec();
        diagnostics.extend(run.diagnostics().iter().cloned());
        diagnostics.extend(lus_elab::passes::run(&mut run));
        let shown: Vec<String> = diagnostics
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(shown.is_empty(), "{}", shown.join("\n"));
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        let name_of = |id: GlobalId| {
            cx.signature()
                .global(id)
                .map_or_else(String::new, |decl| ctx.text_of(decl.name))
        };
        let main = session.module_by_name("main");
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| Some(declared.module) == main)
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let find = |name: &str| {
            own.iter()
                .copied()
                .find(|id| name_of(*id) == name)
                .unwrap_or_else(|| panic!("no `{name}` in the program"))
        };
        let mut store = cx.store().clone();
        let mut signature = cx.signature().clone();
        change(&mut store, &mut signature, &find);
        let some_value = |name| ctx.text_of(name) == "self";
        // `main` is the definition of that name (`lang.md` 4.2).
        let mains = [find("main")];
        let answer = lus_kernel::check_program(
            &store,
            &signature,
            run.check_info(),
            &globals,
            &some_value,
            &mains,
        );
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .filter(|refusal| own.contains(&refusal.global))
            .map(|refusal| (name_of(refusal.global), refusal.why))
            .collect()
    })
}

/// The `Device` of the declared value `name`.
fn device_of(signature: &Signature, value: GlobalId) -> GlobalId {
    signature
        .device_of(value)
        .expect("the declared value has a `Device`")
}

/// Replaces the body of the function `name` by `body`, under its binders.
fn rewrite(store: &mut TermStore, signature: &Signature, name: GlobalId, body: TermId) {
    let whole = signature
        .global(name)
        .and_then(|decl| decl.body)
        .expect("the function has a body");
    let Some(Term::Lam(telescope, _)) = store.term(whole) else {
        panic!("the function is no lambda");
    };
    assert!(store.overwrite_shared(whole, Term::Lam(telescope, body), Origin::CHECKER));
}

/// Writes `token` for both sides of the equation that is the type of the
/// field `same` of the one constructor of the former `name`, as a checker
/// that was wrong would give it.
fn mention_in_former(
    store: &mut TermStore,
    signature: &Signature,
    name: GlobalId,
    token: GlobalId,
) {
    let body = signature
        .global(name)
        .and_then(|decl| decl.body)
        .expect("the former has a body");
    let Some(Term::TypeCon(former)) = store.term(body) else {
        panic!("the global is no former");
    };
    let ctor = signature.type_con(former).expect("the former").ctors[0];
    let fields = signature.ctor(ctor).expect("the constructor").fields;
    let same = store.telescope(fields).expect("the fields")[1].ty;
    let Some(Term::App(head, args)) = store.term(same) else {
        panic!("the field is no equation");
    };
    let of = store.terms(args)[0];
    let token = store.add(Term::Global(token), Origin::CHECKER);
    let args = store.add_terms(&[of, token, token]);
    assert!(store.overwrite_shared(same, Term::App(head, args), Origin::CHECKER));
}

/// Two registers are written and read in `main` through the `Device`s
/// bound at its start, a function takes one and gives it back, and `main`
/// leaves both at its `}`: nothing is refused.
#[test]
fn a_register_used_through_its_device_is_accepted() {
    assert_eq!(kernel_says(&|_, _, _| {}), Vec::new());
}

/// The `Device` is in scope in `main` and nowhere else: a function that
/// mentions it would hold a second `Device` of the one register.
#[test]
fn the_device_mentioned_outside_the_start_of_main_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let keep = find("keep");
        let device = device_of(signature, find("UART0"));
        let ty = signature.global(keep).expect("the function").ty;
        let Some(Term::Pi(_, result, _)) = store.term(ty) else {
            panic!("the function has a function type");
        };
        let token = store.add(Term::Global(device), Origin::CHECKER);
        let fields = store.add_terms(&[token]);
        let body = store.add(Term::Tuple(result, fields), Origin::CHECKER);
        rewrite(store, signature, keep, body);
    });
    assert_eq!(refused, vec![("keep".to_string(), Why::Device)]);
}

/// The `Device` is bound at the start of `main` and of no other function:
/// a second function of the type of `main` that starts as `main` does
/// would hold a second `Device` of each register. `main` binds its `Blocking` first, from nothing;
/// `second` takes one held at `ghost`, which is no resource, so the copy binds
/// that one at `ghost` and goes on to what is named here.
#[test]
fn the_device_bound_by_a_second_function_of_the_type_of_main_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let whole = signature
            .global(find("main"))
            .and_then(|decl| decl.body)
            .expect("`main` has a body");
        let Some(Term::Lam(_, body)) = store.term(whole) else {
            panic!("`main` is no lambda");
        };
        let Some(Term::Let(first)) = store.term(body) else {
            panic!("`main` starts with no binding");
        };
        let mut data = store.let_data(first).expect("the binding");
        // `may`, the first parameter of `second`, past `host`, bound at `ghost`.
        data.value = store.add(Term::Var(Ix(1)), Origin::CHECKER);
        data.written = Written::Ghost;
        let binding = store.add_let(data);
        let body = store.add(Term::Let(binding), Origin::CHECKER);
        rewrite(store, signature, find("second"), body);
    });
    assert_eq!(refused, vec![("second".to_string(), Why::Device)]);
}

/// A `Device` is at the declared value it is the `Device` of: one whose
/// type names another register is not the token `main` holds of it.
#[test]
fn a_device_of_another_address_than_its_type_says_is_refused() {
    let refused = kernel_says(&|_, signature, find| {
        let first = device_of(signature, find("UART0"));
        signature
            .set_device(find("UART1"), first)
            .expect("the device");
    });
    assert!(
        refused.iter().any(|(_, why)| *why == Why::Device),
        "{refused:?}"
    );
}

/// Only a declared value whose type is a `Pointer(T)` has a `Device`: a
/// function is no register.
#[test]
fn a_device_of_what_is_no_declared_address_is_refused() {
    let refused = kernel_says(&|_, signature, find| {
        let first = device_of(signature, find("UART0"));
        signature
            .set_device(find("send"), first)
            .expect("the device");
    });
    assert!(
        refused.iter().any(|(_, why)| *why == Why::Device),
        "{refused:?}"
    );
}

/// Only `device.lus` and the checker make a `Device`: a function of the
/// program that applies its constructor makes one where the constructor is
/// not visible (`lang.md` 4.1, 4.2).
#[test]
fn a_device_made_by_a_function_of_the_program_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let keep = find("keep");
        let device = device_of(signature, find("UART0"));
        let made = signature
            .global(device)
            .and_then(|decl| decl.body)
            .expect("the device has a value");
        let made = store.term(made).expect("the value");
        let made = store.add(made, Origin::CHECKER);
        let ty = signature.global(keep).expect("the function").ty;
        let Some(Term::Pi(_, result, _)) = store.term(ty) else {
            panic!("the function has a function type");
        };
        let fields = store.add_terms(&[made]);
        let body = store.add(Term::Tuple(result, fields), Origin::CHECKER);
        rewrite(store, signature, keep, body);
    });
    assert_eq!(refused, vec![("keep".to_string(), Why::Hidden)]);
}

/// The `Device` of a register is the constructor of `Device` at its type,
/// its address and the part 1 (`lang.md` 4.2): one whose value is the
/// `Device` of another register is not the token `main` holds of it. Its
/// value is then of another type than the global, which is refused first.
#[test]
fn a_device_whose_value_is_another_register_s_is_refused() {
    let refused = kernel_says(&|store, signature, find| {
        let first = device_of(signature, find("UART0"));
        let second = device_of(signature, find("UART1"));
        let body = signature
            .global(second)
            .and_then(|decl| decl.body)
            .expect("the device has a value");
        let copied = store.term(body).expect("the value");
        let body = store.add(copied, Origin::CHECKER);
        signature
            .replace_global_body(first, body)
            .expect("the device");
    });
    assert!(
        refused
            .iter()
            .any(|(name, why)| name == "the device of `UART0`"
                && matches!(why, Why::Device | Why::Mismatch)),
        "{refused:?}"
    );
}

/// Two blocks of two registers, and a function that writes one register of
/// the first: the `Device` of the block is cut by field, and mended for
/// the result.
const BLOCKS: &str = "\
(Event, Host) = std.effects;
(Pointer) = std.memory;
(Device) = std.device;
device = std.device;

public Block = type { Block(status: u64, data: u64) };
public external BLOCK: Pointer(Block);
public external OTHER: Pointer(Block);

reset = function (held: Device(BLOCK)) -> (held) {
    device.write(at = BLOCK.status.pointer, value = 0);
};

public main = function (host: Host(.Nil)) -> (host: Host(_)) {
    device.write(at = BLOCK.data.pointer, value = 1);
};
";

/// What stands in the place of a mend, given its address and its parts.
type Mended<'a> = &'a dyn Fn(&mut TermStore, TermId, Vec<TermId>) -> (TermId, Vec<TermId>);

/// Rewrites every mend of the program: `change` is given the address and
/// the parts of one, and gives those of what stands in its place.
fn rewrite_mends(store: &mut TermStore, change: Mended) {
    let mut found = 0;
    for number in 0..store.term_count() {
        let term = TermId::new(number);
        let Some(Term::Form(form)) = store.term(term) else {
            continue;
        };
        let Some(Form::Mend(at, parts)) = store.form(form) else {
            continue;
        };
        let parts = store.terms(parts).to_vec();
        let (at, parts) = change(store, at, parts);
        let parts = store.add_terms(&parts);
        let form = store.add_form(Form::Mend(at, parts));
        let origin = store.origin(term).unwrap_or(Origin::CHECKER);
        assert!(store.overwrite_shared(term, Term::Form(form), origin));
        found += 1;
    }
    assert!(found > 0, "the program mends nothing");
}

/// The `Device` of a block is cut into the `Device` of each register, with
/// no shell, and mended from them; `main` leaves the pieces it cut
/// (`lang.md` 4.6).
#[test]
fn a_device_cut_and_mended_by_field_is_accepted() {
    assert_eq!(kernel_says_of(BLOCKS, &|_, _, _| {}), Vec::new());
}

/// The mend takes the `Device` of every field in the program: one short
/// would leave a `Device` of the block beside the `Device` of a register
/// of it.
#[test]
fn a_mend_of_a_device_with_a_field_missing_is_refused() {
    let refused = kernel_says_of(BLOCKS, &|store, _, _| {
        rewrite_mends(store, &|_, at, parts| (at, parts[..1].to_vec()));
    });
    assert!(
        refused.contains(&("reset".to_string(), Why::Mend)),
        "{refused:?}"
    );
}

/// Each part is the `Device` of its own field: the `Device` of one
/// register does not stand for another.
#[test]
fn a_mend_of_a_device_with_its_fields_in_another_order_is_refused() {
    let refused = kernel_says_of(BLOCKS, &|store, _, _| {
        rewrite_mends(store, &|_, at, parts| {
            (at, parts.into_iter().rev().collect())
        });
    });
    assert!(
        refused.contains(&("reset".to_string(), Why::Mend)),
        "{refused:?}"
    );
}

/// The parts are at the fields of the record the mend names: the registers
/// of one block do not make the `Device` of another.
#[test]
fn a_mend_of_a_device_at_another_address_is_refused() {
    let refused = kernel_says_of(BLOCKS, &|store, _, find| {
        let other = store.add(Term::Global(find("OTHER")), Origin::CHECKER);
        rewrite_mends(store, &|_, _, parts| (other, parts));
    });
    assert!(
        refused.contains(&("reset".to_string(), Why::Mend)),
        "{refused:?}"
    );
}

/// No type mentions the `Device` either: it stands at the start of `main`
/// and nowhere else (`lang.md` 4.2).
#[test]
fn the_device_mentioned_in_a_type_is_refused() {
    let text = format!(
        "{PROGRAM}\nSame = ghost type {{ Same(held: ghost Device(UART0), same: held == held) }};\n"
    );
    assert_eq!(kernel_says_of(&text, &|_, _, _| {}), Vec::new());
    let refused = kernel_says_of(&text, &|store, signature, find| {
        let device = device_of(signature, find("UART0"));
        mention_in_former(store, signature, find("Same"), device);
    });
    assert_eq!(refused, vec![("Same".to_string(), Why::Device)]);
}

/// `main` binds the `Mask` of the first thread and the `Device`s at its
/// start in no order (`lang.md` 4.2): the `Device` bound first and the
/// `Mask` second is accepted as the other order is.
#[test]
fn the_tokens_main_holds_are_bound_in_any_order() {
    let text = "\
(Event, Host) = std.effects;
(Mask) = std.invariant;
(Pointer) = std.memory;
(Device) = std.device;
public external UART0: Pointer(u64);
public main = function (host: Host(.Nil)) -> (host: Host(_)) {
};
";
    assert_eq!(kernel_says_of(text, &|_, _, _| {}), Vec::new());
    let refused = kernel_says_of(text, &|store, signature, find| {
        let whole = signature
            .global(find("main"))
            .and_then(|decl| decl.body)
            .expect("`main` has a body");
        let Some(Term::Lam(_, first)) = store.term(whole) else {
            panic!("`main` is no lambda");
        };
        let Some(Term::Let(root)) = store.term(first) else {
            panic!("`main` starts with no binding");
        };
        let root = store.let_data(root).expect("the binding");
        let Some(Term::Let(device)) = store.term(root.body) else {
            panic!("`main` binds one token");
        };
        let device = store.let_data(device).expect("the binding");
        // Neither type mentions the other binding, and the rest mentions
        // neither: the two bindings swap as they are.
        let inner = store.add_let(LetData {
            body: device.body,
            ..root
        });
        let inner = store.add(Term::Let(inner), Origin::CHECKER);
        let outer = store.add_let(LetData {
            body: inner,
            ..device
        });
        assert!(store.overwrite_shared(first, Term::Let(outer), Origin::CHECKER));
    });
    assert_eq!(refused, Vec::new());
}

/// No field of a `type` stores a `Mask` (`lang.md` 4.8, LUS4025): the field
/// of `Keep`, written `Unit`, is rewritten to `Mask(thread, bound)` as a
/// checker that was wrong would give it.
#[test]
fn a_mask_stored_in_a_field_is_refused() {
    let text = "\
(Event, Host) = std.effects;
(ThreadId, Bound) = std.invariant;
Keep = tracked type (thread: ThreadId, bound: Bound) {
    Keep(m: Unit, t: thread == thread, b: bound == bound),
};
public main = function (host: Host(.Nil)) -> (host: Host(_)) {
};
";
    assert_eq!(kernel_says_of(text, &|_, _, _| {}), Vec::new());
    let refused = kernel_says_of(text, &|store, signature, find| {
        let body = signature
            .global(find("Keep"))
            .and_then(|decl| decl.body)
            .expect("the former has a body");
        let former = match store.term(body) {
            Some(Term::Lam(_, inner)) => match store.term(inner) {
                Some(Term::App(head, _)) => head,
                _ => panic!("the former is applied to its parameters"),
            },
            _ => body,
        };
        let Some(Term::TypeCon(former)) = store.term(former) else {
            panic!("the global is no former");
        };
        let ctor = signature.type_con(former).expect("the former").ctors[0];
        let fields = signature.ctor(ctor).expect("the constructor").fields;
        let field = store.telescope(fields).expect("the fields")[0].ty;
        let mask = signature
            .builtins()
            .global(Known::InvariantMask)
            .expect("`Mask` is declared");
        let head = store.add(Term::Global(mask), Origin::CHECKER);
        let thread = store.add(Term::Var(Ix(1)), Origin::CHECKER);
        let bound = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let args = store.add_terms(&[thread, bound]);
        assert!(store.overwrite_shared(field, Term::App(head, args), Origin::CHECKER));
    });
    assert_eq!(refused, vec![("Keep".to_string(), Why::Stored)]);
}
