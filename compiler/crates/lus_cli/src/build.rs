//! `lus build`, `lus run` and `lus dump rir`: a checked program lowered to the
//! runtime IR, and from there through LLVM IR and `clang` to an executable.
//!
//! The three share one path up to the runtime IR: every error of `check`,
//! a refusal of the kernel among them, stops it, then `main` is found among the definitions of the file, then
//! the lowering runs from it (`lang.md` 5). Every diagnostic goes to standard
//! error, since standard output is the program's under `run` and the text of
//! the IR under `dump rir`.

use std::ffi::OsStr;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use lus_backend::driver::{self, BuildJob, Clang, Link, OptLevel};
use lus_backend::layout::{Layouts, Target};
use lus_backend::llvm::{EmitOptions, emit_for};
use lus_backend::lower::{Entries, Exported, lower_entries_laid};
use lus_backend::rir::Program;
use lus_backend::rir::print::print_program;
use lus_diag::diagnostic::{Diagnostic, sort};
use lus_diag::span::Loc;
use lus_elab::{Elaboration, Session};
use lus_term::ids::{GlobalId, Name};

use crate::args::{Build, Entry, Format, Running};
use crate::{
    Clock, Settings, all_diagnostics, declared_layouts, elaborate_beside_kernel, failing, files,
    kernel, not_checked, output, session_of, status,
};

/// How long `lus run` lets a program run. The driver needs a limit; this one
/// is a year, which no program run by hand reaches.
const RUN_LIMIT: Duration = Duration::from_secs(365 * 24 * 60 * 60);

/// The machine a build is for when `--target` does not say: this one, or
/// `arm64-apple` on a machine that is neither of the two targets.
pub(crate) fn default_target() -> Target {
    Target::host().unwrap_or(Target::Arm64Apple)
}

/// `lus build`: the executable, or an object file when the target is not this
/// machine, since a program for another machine cannot be linked here.
pub(crate) fn build(build: &Build, settings: &Settings, err: &mut dyn Write) -> u8 {
    let mut clock = Clock::new();
    let status = build_with(build, settings, &mut clock, err);
    if build.timings {
        clock.write(err);
    }
    status
}

/// The work of `build`, with the clock it laps. The program is checked and
/// lowered once; each output is emitted from it, so `--also-no-attributes`
/// costs an emission and a `clang`, not a second check.
fn build_with(build: &Build, settings: &Settings, clock: &mut Clock, err: &mut dyn Write) -> u8 {
    let target = build.target.unwrap_or_else(default_target);
    let program = match lowered(&build.program, target, clock, err) {
        Ok(program) => program,
        Err(status) => return status,
    };
    // The C compiler is found first: the IR is written for the LLVM it has.
    let Some(clang) = found_clang(settings, err) else {
        return 2;
    };
    let object_only = Target::host() != Some(target);
    if object_only {
        output::io_error(
            err,
            &build.out,
            "the target is not this machine, so this is an object file and it is not linked",
        );
    }
    let outputs = std::iter::once((build.attributes, build.out.as_str()))
        .chain(build.also_no_attributes.as_deref().map(|out| (false, out)));
    for (attributes, out) in outputs {
        let ir = match emitted(&program, target, attributes, &clang, err) {
            Ok(ir) => ir,
            Err(status) => return status,
        };
        clock.lap("emit");
        let out = PathBuf::from(out);
        let built = if build.emit_ir {
            // The driver writes the IR beside what it builds, which is where
            // `--emit-ir` asks for it.
            clang
                .build(&job(&ir, &build.link, out, target, object_only))
                .map_err(|error| error.to_string())
        } else {
            build_elsewhere(&clang, &ir, &build.link, &out, target, object_only)
        };
        clock.lap("clang");
        if let Err(message) = built {
            let _ = writeln!(err, "lus: {message}");
            return 2;
        }
    }
    0
}

/// `lus run`: builds the program for this machine into a directory of its
/// own, runs it and passes on what it wrote. The status is the program's.
pub(crate) fn run(
    running: &Running,
    settings: &Settings,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    let Some(target) = Target::host() else {
        let _ = writeln!(
            err,
            "lus: this machine is neither arm64 Apple nor x86-64 Linux, so no program can run on it"
        );
        return 2;
    };
    let entry = &running.program;
    let mut clock = Clock::new();
    let (clang, ir) = match compiled(entry, target, true, settings, &mut clock, err) {
        Ok(compiled) => compiled,
        Err(status) => return status,
    };
    let name = program_name(&entry.file);
    // The directory is taken away once the program has run.
    let ran = Scratch::new().and_then(|dir| {
        let built = (&clang, ir.as_str(), running.link.as_slice());
        let path = build_in(&dir, built, OsStr::new(&name), target, false)?;
        driver::run(&path, RUN_LIMIT).map_err(|error| error.to_string())
    });
    let ran = match ran {
        Ok(ran) => ran,
        Err(message) => {
            let _ = writeln!(err, "lus: {message}");
            return 2;
        }
    };
    let _ = out.write_all(&ran.stdout);
    let _ = err.write_all(&ran.stderr);
    match ran.status {
        // A status is one byte on every system this runs on, and it is what
        // the program gave to `exit`.
        Some(code) => u8::try_from(code & 0xff).unwrap_or(1),
        None => {
            let _ = writeln!(err, "lus: the program was killed by a signal");
            1
        }
    }
}

/// What `build` and `run` share: the program checked and lowered for
/// `target`, the C compiler, and the LLVM IR written for the LLVM it has.
/// Every error is written to `err` and gives the status the command ends
/// with.
fn compiled(
    entry: &Entry,
    target: Target,
    attributes: bool,
    settings: &Settings,
    clock: &mut Clock,
    err: &mut dyn Write,
) -> Result<(Clang, String), u8> {
    let program = lowered(entry, target, clock, err)?;
    // The C compiler is found first: the IR is written for the LLVM it has.
    let clang = found_clang(settings, err).ok_or(2u8)?;
    let ir = emitted(&program, target, attributes, &clang, err)?;
    clock.lap("emit");
    Ok((clang, ir))
}

/// `lus dump rir`: the runtime IR of the program, for `target` or this
/// machine's, in its text form.
pub(crate) fn dump_rir(
    entry: &Entry,
    target: Option<Target>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    let mut clock = Clock::new();
    match lowered(
        entry,
        target.unwrap_or_else(default_target),
        &mut clock,
        err,
    ) {
        Ok(program) => {
            let _ = write!(out, "{}", print_program(&program));
            0
        }
        Err(status) => status,
    }
}

/// Checks the program whose `main` the file defines and lowers it for
/// `target`. Every error is written to `err` and gives the status the command
/// ends with.
fn lowered(
    entry: &Entry,
    target: Target,
    clock: &mut Clock,
    err: &mut dyn Write,
) -> Result<Program, u8> {
    let asked = files::printed_path(&entry.file);
    let session = session_of(&entry.roots, std::slice::from_ref(&asked), target);
    clock.lap("modules and names");
    for input in session.input_errors() {
        output::io_error(err, &input.path, &input.reason);
    }
    // A program built is checked whole, with nothing taken from a cache.
    let (mut run, passed, pipeline) = elaborate_beside_kernel(&session, None);
    clock.lap("types and holes");
    let findings = lus_elab::passes::finish(&mut run, passed);
    let layouts = declared_layouts(&session, &run);
    clock.lap("passes over the core");
    // Only what the kernel accepted is compiled: a refusal is an error of the
    // run like any other, and stops the build below.
    let answer = kernel(&session, &mut run, &findings, !layouts.is_empty(), pipeline);
    let (checked, refused) = match answer {
        Ok(checked) => (Some(checked), Vec::new()),
        Err(refused) => (None, refused),
    };
    let global_name = qualified_names(&session, &run);
    let mut passes = lus_elab::passes::report(&mut run, findings, refused, &global_name);
    passes.extend(layouts);
    clock.lap("kernel");
    let diags = all_diagnostics(&session, &run, passes);
    let skipped = not_checked(&session, &run);
    let trouble = !session.input_errors().is_empty();
    // Warnings are said, and the program is built as written.
    output::write_diagnostics(err, &diags, &session.sources, Format::Text);
    let errors = failing(&diags, false);
    // A refusal of the kernel is an error said above, so its yes is there
    // whenever no error is: the lowering takes nothing else.
    let checked = match checked {
        Some(checked) if !trouble && errors == 0 && skipped.is_empty() => checked,
        _ => {
            output::write_not_checked(err, &skipped);
            output::write_count(err, &diags);
            // What was not checked always has an error behind it, but a
            // build must not go on from a definition nobody checked.
            return Err(status(trouble, errors.max(1)));
        }
    };
    output::write_count(err, &diags);
    let Some(module) = session
        .modules()
        .iter()
        .find(|module| session.path_of(module.id) == asked)
    else {
        output::io_error(
            err,
            &asked,
            "is a directory, and a program is built from the one file that defines `main`",
        );
        return Err(2);
    };
    let Some((main, main_loc)) = main_of(&session, &run, module.id, module.file) else {
        let expected = lus_backend::lower::instance::MAIN_TYPE;
        write_errors(
            err,
            &session,
            vec![crate::lowering::no_main(module.file, expected)],
        );
        return Err(1);
    };
    let global_name = qualified_names(&session, &run);
    let texts = run.ctx().name_texts().to_vec();
    let names = move |name: Name| {
        texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    };
    let info = run.check_info().clone();
    // The `public` definitions of the file that holds `main` are C symbols
    // (`lang.md` 5): the lowering is told which they are, by name.
    let public: Vec<(GlobalId, String)> = run
        .definitions()
        .iter()
        .filter(|defined| defined.module == module.id)
        .filter(|defined| {
            session
                .items(module.id)
                .get(defined.item.index as usize)
                .is_some_and(|item| item.is_pub)
        })
        .map(|defined| (defined.global, run.ctx().text_of(defined.name)))
        .collect();
    let exports: Vec<Exported<'_>> = public
        .iter()
        .map(|(global, name)| Exported {
            global: *global,
            name,
        })
        .collect();
    let entries = Entries {
        main: Some(main),
        exports: &exports,
        ..Entries::default()
    };
    let lowered = {
        let cx = run.ctx().cx();
        lower_entries_laid(
            cx.store(),
            cx.signature(),
            &checked,
            &info,
            &names,
            &global_name,
            entries,
            target,
        )
    };
    clock.lap("lower");
    let (program, _, laid) = lowered.map_err(|errors| {
        let diags = errors
            .iter()
            .map(|error| crate::lowering::diagnostic(&run, main_loc, &global_name, error))
            .collect();
        write_errors(err, &session, diags);
        1u8
    })?;
    // The checker proved with `layout`, and the program runs on the
    // backend's layouts: a type the two lay out apart is a defect of the
    // compiler (`lang.md` section 5).
    let cx = run.ctx().cx();
    let apart = Layouts::new(&program, target).ok().and_then(|layouts| {
        crate::layouts::first_apart(
            (cx.store(), cx.signature(), &info),
            &names,
            &program,
            &layouts,
            &laid,
        )
    });
    if let Some(ty) = apart {
        write_errors(
            err,
            &session,
            vec![crate::lowering::layouts_apart(main_loc, ty)],
        );
        return Err(1);
    }
    Ok(program)
}

/// Writes errors in the order a run reports them, and their count.
fn write_errors(err: &mut dyn Write, session: &Session, mut diags: Vec<Diagnostic>) {
    sort(&mut diags, &session.file_order());
    output::write_diagnostics(err, &diags, &session.sources, Format::Text);
    output::write_count(err, &diags);
}

/// The global of the definition `main` of a module, and where it writes its
/// name.
fn main_of(
    session: &Session,
    run: &Elaboration,
    module: lus_elab::ModuleId,
    file: lus_diag::span::FileId,
) -> Option<(GlobalId, Loc)> {
    let defined = run
        .definitions()
        .iter()
        .find(|defined| defined.module == module && run.ctx().text_of(defined.name) == "main")?;
    let span = session
        .items(module)
        .get(defined.item.index as usize)
        .map_or(lus_diag::span::Span::empty(0), |item| item.name.span);
    Some((defined.global, Loc::new(file, span)))
}

/// The qualified name of every global, `module.name`, by its number. The
/// lowering names the functions of the program from these.
pub(crate) fn qualified_names(
    session: &Session,
    run: &Elaboration,
) -> impl Fn(GlobalId) -> String + use<> {
    let signature = run.ctx().cx().signature();
    let mut qualified = vec![String::new(); signature.global_count() as usize];
    for declared in run.declared() {
        let module = session.name_of(declared.module);
        for index in declared.globals.0..declared.globals.1 {
            let bare = signature
                .global(GlobalId::new(index))
                .map_or_else(String::new, |decl| run.ctx().text_of(decl.name));
            if let Some(slot) = qualified.get_mut(index as usize) {
                *slot = format!("{module}.{bare}");
            }
        }
    }
    move |id: GlobalId| {
        qualified
            .get(id.index() as usize)
            .cloned()
            .unwrap_or_default()
    }
}

/// The LLVM IR of a lowered program, as the LLVM of `clang` reads it: an
/// instruction or a type only a newer LLVM has is written where `clang` has
/// it. The lowering gives only programs that verify and have a layout, so a
/// refusal here is a defect of the compiler.
fn emitted(
    program: &Program,
    target: Target,
    attributes: bool,
    clang: &Clang,
    err: &mut dyn Write,
) -> Result<String, u8> {
    let options = EmitOptions { facts: attributes };
    emit_for(program, target, options, clang.dialect()).map_err(|error| {
        let _ = writeln!(
            err,
            "lus: internal error: no LLVM IR for the program: {error}"
        );
        3
    })
}

/// The C compiler, with a warning when its version cannot be known to be
/// supported, or `None` after the error has been written.
fn found_clang(settings: &Settings, err: &mut dyn Write) -> Option<Clang> {
    match Clang::find_with(settings.clang.as_deref()) {
        Ok(clang) => {
            if let Some(warning) = clang.version_warning() {
                let _ = writeln!(err, "lus: warning: {warning}");
            }
            Some(clang)
        }
        Err(error) => {
            let _ = writeln!(err, "lus: {error}");
            None
        }
    }
}

/// One build at `-O2`, the level a program is built at.
fn job<'a>(
    ir: &'a str,
    link: &'a [Link],
    out: PathBuf,
    target: Target,
    object_only: bool,
) -> BuildJob<'a> {
    BuildJob {
        ir,
        link,
        out,
        target,
        opt: OptLevel::O2,
        object_only,
    }
}

/// Builds in a directory of its own and copies the result to `out`, so that
/// the IR the driver writes beside what it builds is not left beside `out`.
fn build_elsewhere(
    clang: &Clang,
    ir: &str,
    link: &[Link],
    out: &Path,
    target: Target,
    object_only: bool,
) -> Result<(), String> {
    let dir = Scratch::new()?;
    let name = out.file_name().unwrap_or(OsStr::new("program"));
    let made = build_in(&dir, (clang, ir, link), name, target, object_only)?;
    if let Some(parent) = out.parent().filter(|parent| !parent.as_os_str().is_empty()) {
        fs::create_dir_all(parent)
            .map_err(|error| format!("{}: cannot make the directory: {error}", parent.display()))?;
    }
    // A copy and not a rename: the temporary directory may be on another
    // file system. The copy keeps the permission to execute.
    fs::copy(&made, out).map_err(|error| format!("{}: cannot write: {error}", out.display()))?;
    Ok(())
}

/// Builds into `dir` under `name`, and gives the path of what was built:
/// the IR, with what `clang` links with it.
fn build_in(
    dir: &Scratch,
    (clang, ir, link): (&Clang, &str, &[Link]),
    name: &OsStr,
    target: Target,
    object_only: bool,
) -> Result<PathBuf, String> {
    let made = dir.path().join(name);
    clang
        .build(&job(ir, link, made.clone(), target, object_only))
        .map_err(|error| error.to_string())?;
    Ok(made)
}

/// The name of the executable `run` builds: the name of the file without its
/// `.lus`.
fn program_name(file: &str) -> String {
    Path::new(file)
        .file_stem()
        .map(|stem| stem.to_string_lossy().into_owned())
        .filter(|stem| !stem.is_empty())
        .unwrap_or_else(|| "program".to_string())
}

/// A directory of its own under the temporary directory of the system, taken
/// away with what is in it when it is dropped.
struct Scratch {
    path: PathBuf,
}

/// Tells apart the directories one process makes.
static MADE: AtomicU64 = AtomicU64::new(0);

impl Scratch {
    /// Makes a fresh directory. A name that is taken, by another process or an
    /// earlier run, is passed over for the next.
    fn new() -> Result<Scratch, String> {
        let base = std::env::temp_dir();
        let mut last = String::new();
        for _ in 0..16 {
            let number = MADE.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("lus-{}-{number}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Scratch { path }),
                Err(error) => {
                    last = format!("{}: cannot make the directory: {error}", path.display())
                }
            }
        }
        Err(last)
    }

    /// The directory.
    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_program_run_builds_is_named_after_its_file() {
        assert_eq!(program_name("examples/hello.lus"), "hello");
        assert_eq!(program_name("main.lus"), "main");
        assert_eq!(program_name(""), "program");
    }

    #[test]
    fn a_scratch_directory_is_fresh_and_goes_away() {
        let (one, other) = match (Scratch::new(), Scratch::new()) {
            (Ok(one), Ok(other)) => (one, other),
            _ => panic!("cannot make a temporary directory"),
        };
        assert_ne!(one.path(), other.path());
        assert!(one.path().is_dir());
        let path = one.path().to_path_buf();
        drop(one);
        assert!(!path.exists());
    }

    #[test]
    fn the_default_target_is_this_machine_when_it_is_one_of_the_two() {
        match Target::host() {
            Some(host) => assert_eq!(default_target(), host),
            None => assert_eq!(default_target(), Target::Arm64Apple),
        }
    }
}
