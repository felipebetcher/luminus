//! The goal of a decided hole under branches that define locals
//! (`lang.md` 2.6 and 3.1), from source over the real `std/` and through
//! the kernel.
//!
//! Under such branches the goal is a function type over the locals it needs
//! alone, numbered again from zero. The type of each binder is the type of
//! its local: what a branch said of a local is said of no other local and of
//! no field of a tuple type, whatever numbers the two have.

use lus_core::ids::GlobalId;
use lus_elab::{DiskFiles, Files, ReadError, collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The path the program of a test is read at.
const MAIN: &str = "main.lus";

/// The files of the disk, and one program that is not on it.
struct WithMain {
    text: String,
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match path == MAIN {
            true => Ok(self.text.clone()),
            false => DiskFiles.read(path),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        match path == MAIN {
            true => Some(MAIN.to_string()),
            false => DiskFiles.identity(path),
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// What one program left: the code of each error of the checker, and what
/// the kernel refuses of the program's own definitions when there is none.
struct Out {
    codes: Vec<String>,
    kernel: Vec<String>,
}

/// Checks one program over `std/`, and then its definitions by the kernel.
fn run(text: &str) -> Out {
    let files = WithMain {
        text: text.to_string(),
    };
    let std = repo_root().join("std");
    with_big_stack(move || {
        let roots = vec![("std".to_string(), std.to_string_lossy().into_owned())];
        let inputs = vec![MAIN.to_string()];
        let mut session = load(&files, &roots, &inputs);
        collect(&mut session);
        let phase_one: Vec<String> = session
            .diagnostics()
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
        let mut run = top::elaborate(&session);
        let mut diagnostics = run.diagnostics().to_vec();
        diagnostics.extend(passes::run(&mut run));
        let codes: Vec<String> = diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect();
        if !codes.is_empty() {
            return Out {
                codes,
                kernel: Vec::new(),
            };
        }
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| !session.name_of(declared.module).starts_with("std"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        assert!(!own.is_empty(), "the program declares nothing");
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
        let kernel = match lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &own,
            &is_some_value,
            &mains,
        ) {
            Ok(()) => Vec::new(),
            Err(refusals) => refusals
                .iter()
                .map(|refusal| format!("{:?}", refusal.why))
                .collect(),
        };
        Out { codes, kernel }
    })
}

/// The second `convert` owes a goal under the branches of the first: the
/// one that took `(to, same)` apart defined locals, so the goal is closed
/// over the locals it needs, and the hypothesis of that branch is one of
/// them. Its type is an `Equal` at a tuple type whose `same` mentions its
/// `to`. Written at its new place, that `to` has the number of a local a
/// branch defined, and it is still the field.
#[test]
fn a_field_of_a_tuple_type_is_not_the_local_of_its_number() {
    let out = run("\
(Host, puts) = std.effects;

main = function (host: Host(.Nil)) -> (host: Host(_)) {
    bytes: Array(u8, 1) = [202];
    longs: Array(u64, 1) = [300];
    (to = wide) = convert(x = bytes[0], sign = .Unsigned, width = .Bits64);
    (to = small) = convert(x = longs[0], sign = .Unsigned, width = .Bits16);
};
");
    assert_eq!(out.codes, Vec::<String>::new());
    assert_eq!(out.kernel, Vec::<String>::new());
}
