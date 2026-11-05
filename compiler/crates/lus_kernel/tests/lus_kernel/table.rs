//! The declared types of the backend's table in the kernel (`lang.md` 2.2,
//! section 5; LUS6009). A declared `free Type` or `linear Type` that is not in the
//! table is refused at its declaration. A `tracked Type` and a `ghost Type` are
//! not in the program, and the table never holds them. The programs are
//! source, elaborated over the library of the repository, which declares
//! the types of the table itself.

use lus_core::ids::GlobalId;
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

const PRELUDE: &str = include_str!("../../../../../std/prelude.lus");
const MACHINE: &str = include_str!("../../../../../std/machine.lus");
const MEMORY: &str = include_str!("../../../../../std/memory.lus");
const GHOST: &str = include_str!("../../../../../std/logical.lus");
const BYTES: &str = include_str!("../../../../../std/bytes.lus");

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

/// What the kernel refuses of the declarations of `text`, each by its name
/// with the reason, and of the declarations of the library by the table.
/// The library is checked on its own for the rest. The elaborator and the
/// passes over the core accept the program; the backend, which raises
/// LUS6009 in a build, is not asked.
fn kernel_says(text: &str) -> Vec<(String, Why)> {
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/logical.lus", GHOST),
        ("lib/bytes.lus", BYTES),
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
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| session.path_of(declared.module).ends_with("main.lus"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        let name_of = |id: GlobalId| {
            cx.signature()
                .global(id)
                .map_or_else(String::new, |decl| ctx.text_of(decl.name))
        };
        let some_value = |name| ctx.text_of(name) == "self";
        // Each definition named `main` is the `main` of its program
        // (`lang.md` 4.2).
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| ctx.text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let answer = lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &mains,
        );
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .filter(|refusal| own.contains(&refusal.global) || refusal.why == Why::Table)
            .map(|refusal| (name_of(refusal.global), refusal.why))
            .collect()
    })
}

/// A declared `free Type` the table does not hold is refused at its
/// declaration, whether or not the program holds a value of it.
#[test]
fn a_declared_copied_type_not_in_the_table_is_refused() {
    let refused = kernel_says("public external Blob: free Type;\n");
    assert_eq!(refused, vec![("Blob".to_string(), Why::Table)]);
}

/// A declared former whose result is `linear Type` is read under its binders.
#[test]
fn a_declared_former_of_class_one_not_in_the_table_is_refused() {
    let refused = kernel_says("public external Box: function (T: Type) -> linear Type;\n");
    assert_eq!(refused, vec![("Box".to_string(), Why::Table)]);
}

/// A token and an opaque type have no bytes: the table never holds them,
/// and they are not refused. Nor are the types of the table the library
/// declares, which the program here mentions.
#[test]
fn tokens_opaque_types_and_the_types_of_the_table_are_accepted() {
    let text = "\
(Pointer) = std.memory;
public external Lock: tracked Type;
public external Handle: ghost Type;
public external Shared: function (T: Type) -> tracked Type;
public external HANDLE: Pointer(Handle);
public external FIRST: Pointer(Byte);
";
    assert_eq!(kernel_says(text), Vec::new());
}
