//! The registers of the hardware in the kernel (`lang.md` 2.2 and 4.2). The
//! programs are source, elaborated over the library of the repository. The
//! kernel accepts what the text allows: a register written and read in
//! `main` through the `Device` bound at its start, left at its `}`. Each
//! refusal is then one change made to the terms, as a checker that was
//! wrong would give them: a `Device` mentioned outside the start of `main`,
//! one bound by a second function, and one that is the `Device` of another
//! address than its type says.

use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::Term;
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

const PRELUDE: &str = include_str!("../../../../std/prelude.lus");
const MACHINE: &str = include_str!("../../../../std/machine.lus");
const MEMORY: &str = include_str!("../../../../std/memory.lus");
const EFFECTS: &str = include_str!("../../../../std/effects.lus");
const DEVICE: &str = include_str!("../../../../std/device.lus");

/// Two registers, a function that takes the `Device` of one and gives it
/// back, two functions that a test rewrites, and `main`.
const PROGRAM: &str = "\
(Host) = std.effects;
(Ref) = std.memory;
(Device) = std.device;
device = std.device;

pub extern UART0: Ref(u64);
pub extern UART1: Ref(u64);

send = function (byte: u64, held: Device(UART0)) -> (held) {
    device.write(at = UART0, value = byte);
};

keep = function (held: Device(UART0)) -> (held: Device(UART0)) {
    (held)
};

second = function (host: Host) -> (host) {
    (host)
};

pub main = function (host: Host) -> (host) {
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
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/effects.lus", EFFECTS),
        ("lib/device.lus", DEVICE),
        ("main.lus", PROGRAM),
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
    assert!(store.overwrite(whole, Term::Lam(telescope, body), Origin::CHECKER));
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
/// would hold a second `Device` of each register.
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

/// Only a declared value whose type is a `Ref(T)` has a `Device`: a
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
