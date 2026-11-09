//! The `lus` command: it reads the arguments, runs the phases and prints the
//! diagnostics.
//!
//! Everything but the usage and `--version` runs on a thread of its own with a
//! stack of 1 GiB, because evaluation and conversion go down to a depth of
//! 10,000; the kernel runs beside it on a second one (`pipeline`). What
//! that thread writes comes back as bytes and is written out when it is
//! done, so a run prints nothing until it has finished.

mod args;
mod build;
mod dump;
mod files;
mod fix;
mod layouts;
mod lowering;
mod output;
mod pipeline;
mod runs;

use std::io::Write;

use lus_backend::layout::Target;
use lus_diag::codes;
use lus_diag::diagnostic::{Diagnostic, sort};
use lus_diag::json::quoted;
use lus_diag::source::SourceMap;
use lus_elab::top::{Elaboration, elaborate};
use lus_elab::{
    DiskFiles, ModuleState, Overlay, Session, collect, load, root_clash, target_module,
};
use lus_syntax::intern::Interner;
use lus_syntax::lexer::lex;
use lus_syntax::parser::parse;
use lus_syntax::print::print_ast;
use lus_term::ids::GlobalId;

use crate::args::{Check, Command, Dump, Fixing, Format, Root};
use crate::output::NotChecked;
use crate::pipeline::Pipeline;

/// The ten lines of the usage, printed on a wrong use.
const USAGE: &str = "\
lus check [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] [--format text|json] [--timings] [--fix] [--fix-only CODES] [--deny-warnings] [--runs FILE] PATH...
lus build [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] [--no-attributes] [--emit-ir] [--timings] [-l NAME] [-L DIR]... -o OUT FILE [INPUT]...
lus run [--root NAME=DIR]... [-l NAME] [-L DIR]... FILE [INPUT]...
lus dump tokens FILE
lus dump ast FILE
lus dump modules [--root NAME=DIR]... PATH...
lus dump core [--root NAME=DIR]... FILE
lus dump holes [--root NAME=DIR]... FILE
lus dump rir [--root NAME=DIR]... FILE
lus --version";

/// The stack the work of a run gets: evaluation and conversion go down to a
/// depth of 10,000, which no thread's own stack holds. The pages cost nothing
/// until they are touched.
pub(crate) const BIG_STACK: usize = 1 << 30;

/// Runs the command. It writes what the user asked for to `out`, the
/// diagnostics of `dump` and the errors of the run to `err`, and returns the
/// exit status: 0 with no error, 1 with errors, 2 on a wrong use, when a file
/// cannot be read or written or when `clang` cannot do its part, 3 when the
/// compiler itself went wrong. `lus run` ends with the status of the program
/// once it has run.
pub fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    run_with(args, Settings::from_env(), out, err)
}

/// What the environment tells the command. The process environment is one for
/// every test of a binary, so it is read once, in [`run`], and handed down.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Settings {
    /// The C compiler that `$LUS_CLANG` names, if it names one. With none,
    /// `clang` is looked for on the path.
    pub clang: Option<std::ffi::OsString>,
    /// Whether `lus check` takes from the cache and keeps into it, as the
    /// environment then says (`lus_cache::Config::from_env`). The `lus`
    /// executable does; a test, which checks what the compiler does with no
    /// cache, does not.
    pub cache: bool,
}

impl Settings {
    /// What the environment of this process says, with no cache.
    pub fn from_env() -> Settings {
        Settings {
            clang: std::env::var_os(lus_backend::driver::CLANG_VARIABLE),
            cache: false,
        }
    }
}

/// The same as [`run`] with the environment given instead of read.
pub fn run_with(
    args: &[String],
    settings: Settings,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    match args::parse(args) {
        Some(Command::Version) => {
            let _ = writeln!(out, "lus {}", env!("CARGO_PKG_VERSION"));
            0
        }
        Some(command) => {
            let made = on_a_big_stack(command, settings);
            let _ = out.write_all(&made.out);
            let _ = err.write_all(&made.err);
            made.status
        }
        None => usage(err),
    }
}

/// What one command wrote and the status it ended with. The work runs on a
/// thread of its own, so what it writes is carried back and not streamed.
struct Made {
    /// The exit status of the run.
    status: u8,
    /// What went to standard output.
    out: Vec<u8>,
    /// What went to standard error.
    err: Vec<u8>,
}

/// Does the work of a command on one thread with a stack of 1 GiB and waits
/// for it. A panic there is an error inside the compiler: it is reported and
/// the run ends with the status of an error of the command, and it is never
/// swallowed.
fn on_a_big_stack(command: Command, settings: Settings) -> Made {
    on_a_big_stack_with(move || {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let status = work(command, settings, &mut out, &mut err);
        Made { status, out, err }
    })
}

/// The thread itself, apart from what it runs, so that a test can put a panic
/// or a deep walk on it.
fn on_a_big_stack_with(work: impl FnOnce() -> Made + Send + 'static) -> Made {
    let started = std::thread::Builder::new()
        .stack_size(BIG_STACK)
        .spawn(work);
    let joined = match started {
        Ok(handle) => handle.join().map_err(|panic| panic_reason(&*panic)),
        Err(error) => Err(format!("cannot start the thread of the run: {error}")),
    };
    // Not 2: a caller has to tell "the command was wrong" from "the compiler
    // broke, the program may be fine".
    joined.unwrap_or_else(|reason| Made {
        status: BROKE,
        out: Vec::new(),
        err: format!("lus: internal error: {reason}\n").into_bytes(),
    })
}

/// What a panic said, when it said anything a string can hold.
fn panic_reason(panic: &(dyn std::any::Any + Send)) -> String {
    if let Some(message) = panic.downcast_ref::<&str>() {
        return (*message).to_string();
    }
    if let Some(message) = panic.downcast_ref::<String>() {
        return message.clone();
    }
    "the checker stopped and said nothing".to_string()
}

/// One command, on the thread that has the stack for it.
fn work(command: Command, settings: Settings, out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    let format = match &command {
        Command::Check(check) => check.format,
        _ => Format::Text,
    };
    if let Some(status) = refuse_roots(roots_of(&command), format, out, err) {
        return status;
    }
    match command {
        Command::Check(check) => check_kept(&check, settings, out, err),
        Command::Build(what) => build::build(&what, &settings, err),
        Command::Run(running) => build::run(&running, &settings, out, err),
        Command::Dump(Dump::Rir(entry, target)) => build::dump_rir(&entry, target, out, err),
        Command::Dump(Dump::Tokens(file)) => dump_file(OneFile::Tokens, &file, out, err),
        Command::Dump(Dump::Ast(file)) => dump_file(OneFile::Tree, &file, out, err),
        Command::Dump(Dump::Modules { roots, paths }) => dump_modules(&roots, &paths, out, err),
        Command::Dump(Dump::Core {
            roots,
            file,
            target,
        }) => dump_one(OneModule::Core, &roots, &file, target, out, err),
        Command::Dump(Dump::Holes { roots, file }) => {
            dump_one(OneModule::Holes, &roots, &file, None, out, err)
        }
        // The version needs no thread and `run` has printed it already.
        Command::Version => 0,
    }
}

/// The roots a command was given. The dumps of one file read no root.
fn roots_of(command: &Command) -> &[Root] {
    match command {
        Command::Check(check) => &check.roots,
        Command::Build(what) => &what.program.roots,
        Command::Run(running) => &running.program.roots,
        Command::Dump(Dump::Rir(entry, _)) => &entry.roots,
        Command::Dump(
            Dump::Modules { roots, .. } | Dump::Core { roots, .. } | Dump::Holes { roots, .. },
        ) => roots,
        Command::Dump(Dump::Tokens(_) | Dump::Ast(_)) | Command::Version => &[],
    }
}

/// LUS1013 for each root that is not a directory, and for each root that has
/// the name or the directory of an earlier one: a path from a root has to say
/// which directory it means (`lang.md` 2.9). These are errors of the command
/// line, so the run ends there with the status of a wrong use. The JSON form
/// writes one object for each on standard output, where the errors of a run
/// go, and the text form one line for each on standard error.
fn refuse_roots(
    roots: &[Root],
    format: Format,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> Option<u8> {
    let found = root_errors(roots);
    if found.is_empty() {
        return None;
    }
    let title = codes::title(codes::ROOTS_CLASH);
    for (message, data) in &found {
        match format {
            Format::Text => {
                let _ = writeln!(err, "error[{}]: {title}: {message}", codes::ROOTS_CLASH);
            }
            Format::Json => {
                let fields: Vec<String> = data
                    .iter()
                    .map(|(key, value)| format!("{}: {}", quoted(key), quoted(value)))
                    .collect();
                let _ = writeln!(
                    out,
                    "{{\"code\": {}, \"error\": {}, \"message\": {}, \"data\": {{{}}}, \"notes\": []}}",
                    quoted(&codes::ROOTS_CLASH.to_string()),
                    quoted(title),
                    quoted(message),
                    fields.join(", ")
                );
            }
        }
    }
    Some(2)
}

/// One error of the roots of the command line: its message and its data, in
/// the order the data is printed.
type RootError = (String, Vec<(&'static str, String)>);

/// The errors of the roots, in the order they were given: a root that is not
/// a directory, and a root that clashes with the first earlier one it
/// clashes with.
fn root_errors(roots: &[Root]) -> Vec<RootError> {
    let shown = |(name, dir): &Root| format!("`--root {name}={dir}`");
    let mut found = Vec::new();
    for (at, root) in roots.iter().enumerate() {
        let (name, dir) = root;
        if !std::fs::metadata(dir).is_ok_and(|meta| meta.is_dir()) {
            found.push((
                format!("a root is a directory: {} is not one", shown(root)),
                vec![("root", name.clone()), ("directory", dir.clone())],
            ));
        }
        let earlier = roots.iter().take(at).find(|other| {
            let pair = [(*other).clone(), root.clone()];
            root_clash(&DiskFiles, &pair).is_some()
        });
        if let Some(other) = earlier {
            found.push((
                format!("{} and {}", shown(other), shown(root)),
                vec![
                    ("first", format!("{}={}", other.0, other.1)),
                    ("second", format!("{name}={dir}")),
                ],
            ));
        }
    }
    found
}

/// Prints the usage and gives the exit status of a wrong use.
fn usage(err: &mut dyn Write) -> u8 {
    let _ = writeln!(err, "{USAGE}");
    2
}

/// Which of the two dumps of one file is asked for. They read one file and
/// print what one phase made of it, so they share everything but that.
#[derive(Clone, Copy)]
enum OneFile {
    /// `dump tokens`: one token on each line.
    Tokens,
    /// `dump ast`: the tree as S-expressions.
    Tree,
}

/// `lus check`, or what a check of the same arguments over the same files
/// wrote, when the store kept it (`runs`). The check takes from the cache
/// unless `LUS_CACHE=off`. Under `LUS_CACHE=verify` the check runs and takes
/// nothing, and a difference from what was kept, or from what the cache
/// would have given, is said on standard error and ends the run with the
/// status of an error of the compiler.
fn check_kept(check: &Check, settings: Settings, out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    let cache = settings
        .cache
        .then(lus_elab::kept::Cache::for_check)
        .flatten();
    if let Some(cache) = &cache {
        cache.compare_verdicts_by(lus_kernel::verdict::Left::same_in_one_run);
    }
    // A check that writes its fixes, or that is many runs, is no one check
    // to keep whole: each definition of each run still reads the cache.
    let whole = check.fix == Fixing::No && check.runs.is_none();
    let key = cache
        .as_ref()
        .filter(|_| whole)
        .and_then(|_| runs::key(check));
    let (Some(cache), Some(key)) = (cache.clone(), key) else {
        let status = check_files(check, settings, &DiskFiles, cache.clone(), out, err);
        return verified(cache.as_deref(), status, err);
    };
    let mut kept = runs::replay(&cache, &key);
    let verify = cache.verifies();
    // Another process running this check is waited for, a few seconds at
    // most: what it kept is then taken here. The claim is held until what
    // this check makes is kept.
    let mut _claim = None;
    if kept.is_none() {
        let (claim, waited) = runs::claim(&cache, &key);
        _claim = claim;
        if waited {
            kept = runs::replay(&cache, &key);
        }
    }
    if let Some((wrote, said, status)) = &kept
        && !verify
    {
        let _ = out.write_all(wrote);
        let _ = err.write_all(said);
        return *status;
    }
    let files = runs::Recorded::new();
    let mut wrote = Vec::new();
    let mut said = Vec::new();
    let status = check_files(
        check,
        settings,
        &files,
        Some(cache.clone()),
        &mut wrote,
        &mut said,
    );
    let _ = out.write_all(&wrote);
    let _ = err.write_all(&said);
    // A check that made otherwise than the cache would have given is kept by
    // no one.
    let differences = cache.take_differences();
    if !differences.is_empty() {
        return verified_by(&differences, err);
    }
    match kept {
        Some(found) if found != (wrote.clone(), said.clone(), status) => {
            let _ = writeln!(
                err,
                "lus: verify: the kept check of these files wrote otherwise"
            );
            BROKE
        }
        Some(_) => status,
        None => {
            runs::keep(&cache, &key, &files, &wrote, &said, status);
            runs::collect(&cache);
            status
        }
    }
}

/// The status of a check given `cache`: `status`, or that of an error of
/// the compiler when the check, under `LUS_CACHE=verify`, made otherwise
/// than the cache would have given, which is said on standard error.
fn verified(cache: Option<&lus_elab::kept::Cache>, status: u8, err: &mut dyn Write) -> u8 {
    let differences = cache
        .map(|cache| cache.take_differences())
        .unwrap_or_default();
    if differences.is_empty() {
        return status;
    }
    verified_by(&differences, err)
}

/// Says each difference a check under `LUS_CACHE=verify` found, and gives
/// the status of an error of the compiler.
fn verified_by(differences: &[String], err: &mut dyn Write) -> u8 {
    for difference in differences {
        let _ = writeln!(err, "lus: verify: {difference}");
    }
    BROKE
}

/// `lus check`: finds the modules of the run, names their top level, checks
/// the types of every definition, runs the kernel on those with no error,
/// and prints the diagnostics to standard output in the order of the modules.
///
/// With `--runs` it does so for each run the file lists, one after the
/// other. With `--fix` it applies the fixes of the errors and checks again,
/// until a round applies none, and prints what the last round found; a
/// round that brings an error that is no spelling is taken back, and the
/// check prints what the round before it found (`crate::fix`).
fn check_files(
    check: &Check,
    _settings: Settings,
    files: &dyn lus_elab::files::Files,
    cache: Option<std::rc::Rc<lus_elab::kept::Cache>>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    let runs = match &check.runs {
        None => vec![Run {
            roots: check.roots.clone(),
            paths: check.paths.clone(),
            read_only: false,
        }],
        Some(file) => match runs_in(file) {
            Ok(runs) => runs,
            Err(reason) => {
                output::io_error(err, file, &reason);
                return 2;
            }
        },
    };
    if check.runs.is_some() {
        for run in &runs {
            if let Some(status) = refuse_roots(&run.roots, check.format, out, err) {
                return status;
            }
        }
    }
    let only = match &check.fix {
        Fixing::Only(codes) => Some(codes.as_slice()),
        Fixing::No | Fixing::Every => None,
    };
    let mut rounds = 0;
    let mut written = fix::Applied::new();
    // The text of each file after each round: a round that brings every
    // file it writes back to a text it had is a cycle of fixes, and stops.
    let mut seen: std::collections::BTreeSet<(std::path::PathBuf, String)> =
        std::collections::BTreeSet::new();
    let mut cycle = false;
    // A run that read no file the last round wrote says what it said: only
    // the others are checked again.
    let mut made: Vec<Checked> = Vec::with_capacity(runs.len());
    let mut changed: Option<std::collections::BTreeSet<std::path::PathBuf>> = None;
    // The round just applied, as the runs stood before it.
    let mut last: Option<Round> = None;
    loop {
        for (at, Run { roots, paths, .. }) in runs.iter().enumerate() {
            let again = match (&changed, made.get(at)) {
                (Some(changed), Some(run)) => {
                    run.gathered.read.iter().any(|path| changed.contains(path))
                }
                _ => true,
            };
            if !again {
                continue;
            }
            let run = check_run(check, files, cache.clone(), (roots, paths), only);
            match made.get_mut(at) {
                Some(slot) => *slot = run,
                None => made.push(run),
            }
        }
        // A round whose check brings an error that is no spelling is taken
        // back, and the fixes stop (`crate::fix`).
        if let Some(round) = last.take() {
            let after = plain_of(&made);
            let broke = fix::brought(&round.plain, &after);
            if !broke.is_empty() {
                if let Err(reason) = fix::take_back(&round.texts) {
                    let _ = writeln!(err, "lus: {reason}");
                    return 2;
                }
                let _ = writeln!(
                    err,
                    "lus: a round of fixes brought errors that are no spelling, and was taken back:"
                );
                for (code, path, message) in broke {
                    let at = path
                        .as_deref()
                        .map(|path| format!(" in {}", path.display()))
                        .unwrap_or_default();
                    let _ = writeln!(err, "  {code}{at}: {message}");
                }
                return finished(&round.made, &round.written, out, err);
            }
        }
        // A run read only gives none of its fixes.
        let fixes: Vec<fix::Fix> = match check.fix {
            Fixing::No => Vec::new(),
            Fixing::Every | Fixing::Only(_) => made
                .iter()
                .zip(&runs)
                .filter(|(_, run)| !run.read_only)
                .flat_map(|(made, _)| made.gathered.fixes.iter().cloned())
                .collect(),
        };
        let mut texts = std::collections::BTreeMap::new();
        for run in &made {
            for (path, text) in &run.gathered.texts {
                texts.entry(path.clone()).or_insert_with(|| text.clone());
            }
        }
        for (path, text) in &texts {
            seen.insert((path.clone(), text.clone()));
        }
        let applied = match fixes.is_empty() || rounds >= fix::MOST_ROUNDS || cycle {
            true => fix::Applied::new(),
            false => match fix::apply(&fixes, &texts) {
                Ok(applied) => applied,
                Err(reason) => {
                    let _ = writeln!(err, "lus: {reason}");
                    return 2;
                }
            },
        };
        if applied.is_empty() {
            let status = finished(&made, &written, out, err);
            if cycle {
                let _ = writeln!(err, "lus: the fixes undo each other, and stopped");
            } else if !fixes.is_empty() && rounds >= fix::MOST_ROUNDS {
                let _ = writeln!(
                    err,
                    "lus: fixes are still left after {} rounds",
                    fix::MOST_ROUNDS
                );
            }
            return status;
        }
        last = Some(Round {
            texts: applied
                .keys()
                .filter_map(|path| Some((path.clone(), texts.get(path)?.clone())))
                .collect(),
            plain: plain_of(&made),
            made: made.clone(),
            written: written.clone(),
        });
        cycle = applied.keys().all(|path| {
            std::fs::read_to_string(path).is_ok_and(|text| seen.contains(&(path.clone(), text)))
        });
        changed = Some(applied.keys().cloned().collect());
        for (path, count) in applied {
            *written.entry(path).or_insert(0) += count;
        }
        rounds += 1;
    }
}

/// One run of `lus check`: its roots and its paths, and whether `--fix`
/// only reads it.
struct Run {
    roots: Vec<Root>,
    paths: Vec<String>,
    /// A run `--fix` applies none of the fixes of: a program kept for the
    /// errors it has.
    read_only: bool,
}

/// A round of `--fix` as the runs stood before it: what it is taken back to
/// where its check brings an error that is no spelling.
struct Round {
    /// The texts the files it wrote had before.
    texts: std::collections::BTreeMap<std::path::PathBuf, String>,
    /// The errors with no edit of every run.
    plain: std::collections::BTreeMap<fix::Plain, usize>,
    /// What each run wrote.
    made: Vec<Checked>,
    /// The files the rounds before it wrote.
    written: fix::Applied,
}

/// The errors with no edit of every run, counted together.
fn plain_of(made: &[Checked]) -> std::collections::BTreeMap<fix::Plain, usize> {
    let mut plain = std::collections::BTreeMap::new();
    for run in made {
        for (error, count) in &run.gathered.plain {
            *plain.entry(error.clone()).or_insert(0) += count;
        }
    }
    plain
}

/// Writes what each run wrote and the files `--fix` wrote, and gives the
/// status the check ends with.
fn finished(
    made: &[Checked],
    written: &fix::Applied,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    let mut status = 0;
    for run in made {
        let _ = out.write_all(&run.out);
        let _ = err.write_all(&run.err);
        status = status.max(run.status);
    }
    write_fixed(err, written);
    status
}

/// What one run of `lus check` wrote, the status it ends with, and what
/// `--fix` reads of it.
#[derive(Clone)]
struct Checked {
    out: Vec<u8>,
    err: Vec<u8>,
    status: u8,
    gathered: fix::Gathered,
}

/// One run of `lus check` over `roots` and `paths`, as [`check_files`]
/// says, with what it writes kept apart.
fn check_run(
    check: &Check,
    files: &dyn lus_elab::files::Files,
    cache: Option<std::rc::Rc<lus_elab::kept::Cache>>,
    (roots, paths): (&[Root], &[String]),
    only: Option<&[codes::Code]>,
) -> Checked {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let mut clock = Clock::new();
    let target = check.target.unwrap_or_else(build::default_target);
    let session = session_from(files, roots, paths, target);
    clock.lap("modules and names");
    for input in session.input_errors() {
        output::io_error(&mut err, &input.path, &input.reason);
    }
    let (mut run, passed, pipeline) = elaborate_beside_kernel(&session, cache);
    clock.lap("types and holes");
    // A hole the checker could not decide is the error of the definition it
    // stands in (`lang.md` section 3), so it is already among the errors of
    // the run.
    let mut passes = lus_elab::passes::finish(&mut run, passed);
    passes.extend(declared_layouts(&session, &run));
    clock.lap("passes over the core");
    let refused = kernel(&session, &mut run, &passes, pipeline);
    passes.extend(refused);
    clock.lap("kernel");
    let diags = all_diagnostics(&session, &run, passes);
    output::write_diagnostics(&mut out, &diags, &session.sources, check.format);
    clock.lap("output");
    if check.timings {
        clock.write(&mut err);
        write_counts(&mut err, run.ctx());
    }
    // What the command makes goes to standard output, and that is what was
    // not checked as much as the errors. Only the count is left on standard
    // error.
    let not_checked = not_checked(&session, &run);
    match check.format {
        Format::Text => {
            output::write_not_checked(&mut out, &not_checked);
            output::write_count(&mut err, &diags);
        }
        Format::Json => {
            output::write_not_checked_json(&mut out, &not_checked);
        }
    }
    let gathered = match check.fix {
        Fixing::No => fix::Gathered::default(),
        Fixing::Every | Fixing::Only(_) => fix::gather(&diags, &session.sources, only),
    };
    Checked {
        out,
        err,
        status: status(
            !session.input_errors().is_empty(),
            failing(&diags, check.deny_warnings),
        ),
        gathered,
    }
}

/// The runs of a file of `--runs`: one on each line, its roots as `--root
/// NAME=DIR` and then its paths, the words split at spaces, with
/// `--read-only` for a run whose fixes `--fix` does not apply. A blank line
/// and one that starts with `#` are no run.
fn runs_in(file: &str) -> Result<Vec<Run>, String> {
    let text = std::fs::read_to_string(file).map_err(|error| error.to_string())?;
    let mut runs = Vec::new();
    for (number, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let wrong = || {
            format!(
                "line {}: a run is `--read-only`, `--root NAME=DIR`... and its paths",
                number + 1
            )
        };
        let mut roots = Vec::new();
        let mut paths = Vec::new();
        let mut read_only = false;
        let mut words = line.split_whitespace();
        while let Some(word) = words.next() {
            match word {
                "--root" => {
                    let value = words.next().ok_or_else(wrong)?;
                    roots.push(args::root_named(value).ok_or_else(wrong)?);
                }
                "--read-only" => read_only = true,
                option if option.starts_with('-') => return Err(wrong()),
                path => paths.push(path.to_string()),
            }
        }
        if paths.is_empty() {
            return Err(wrong());
        }
        runs.push(Run {
            roots,
            paths,
            read_only,
        });
    }
    Ok(runs)
}

/// One line on standard error for each file `--fix` wrote, with how many
/// edits it took, by the path from the directory the command runs in.
fn write_fixed(err: &mut dyn Write, written: &fix::Applied) {
    let here = std::env::current_dir().ok();
    for (path, count) in written {
        let shown = here
            .as_ref()
            .and_then(|here| path.strip_prefix(here).ok())
            .unwrap_or(path);
        let edits = if *count == 1 { "edit" } else { "edits" };
        let _ = writeln!(err, "fixed: {} ({count} {edits})", shown.display());
    }
}

/// One line for each count of the work of the elaborator, and for the
/// unfoldings of the evaluator: counts, so that one program gives one
/// answer on every machine, and a change to the checker is read as fewer
/// of something.
fn write_counts(err: &mut dyn Write, ctx: &lus_elab::ctx::Ctx) {
    // What the signature reaches is what a later reader can still read;
    // the rest of the store is what the run kept and needs no more.
    let roots = pipeline::roots_of_all(ctx.cx().signature());
    let reached = ctx.cx().store().reached_counts(&roots);
    let counts = ctx.counts();
    let decisions = ctx.cx().decisions();
    let lines = [
        ("statements", counts.statements),
        ("moves", counts.moves),
        ("match walks", counts.walks),
        ("match walks kept", counts.walks_kept),
        ("token requests", counts.requests),
        ("candidates compared", counts.candidates),
        ("goals asked", counts.asks),
        ("goals remembered", counts.asks_remembered),
        ("scopes read", counts.sites),
        ("holes decided at the end", decisions.holes_at_end.get()),
        ("hypotheses read", decisions.hypotheses_read.get()),
        ("atoms compared", decisions.atoms_compared.get()),
        (
            "goals read under every hypothesis",
            decisions.whole_scopes.get(),
        ),
        ("unfoldings", ctx.cx().forces()),
        (
            "terms in the store",
            u64::from(ctx.cx().store().term_count()),
        ),
        (
            "telescope binders",
            u64::from(ctx.cx().store().binder_count()),
        ),
        (
            "argument entries",
            u64::from(ctx.cx().store().term_list_count()),
        ),
        ("terms the signature reaches", u64::from(reached.0)),
        (
            "argument entries the signature reaches",
            u64::from(reached.1),
        ),
        (
            "telescope binders the signature reaches",
            u64::from(reached.2),
        ),
        ("metas", u64::from(ctx.cx().metas().count())),
        ("scope nodes", u64::from(ctx.cx().metas().scope_count())),
        ("name nodes", u64::from(ctx.cx().name_count())),
    ];
    for (name, count) in lines {
        let _ = writeln!(err, "count {name}: {count}");
    }
}

/// The time each phase of a run took, in the order they ran.
struct Clock {
    last: std::time::Instant,
    laps: Vec<(&'static str, std::time::Duration)>,
}

impl Clock {
    /// A clock that starts now.
    fn new() -> Clock {
        Clock {
            last: std::time::Instant::now(),
            laps: Vec::new(),
        }
    }

    /// Ends one phase and starts the next.
    fn lap(&mut self, phase: &'static str) {
        let now = std::time::Instant::now();
        self.laps.push((phase, now.duration_since(self.last)));
        self.last = now;
    }

    /// One line for each phase and one for the whole, in milliseconds.
    fn write(&self, err: &mut dyn Write) {
        let mut total = std::time::Duration::ZERO;
        for (phase, took) in &self.laps {
            total = total.saturating_add(*took);
            let _ = writeln!(err, "time {phase}: {:.1} ms", took.as_secs_f64() * 1000.0);
        }
        let _ = writeln!(err, "time total: {:.1} ms", total.as_secs_f64() * 1000.0);
    }
}

/// The kernel's answer on every global of the run, from the thread that
/// checked each module as it was left, or from a run of the kernel here when
/// the thread's answer does not count. It gives one LUS7001 for each
/// refusal, or LUS9002 for a limit it reached. `passes` are the errors of
/// the passes.
///
/// The kernel runs only on a run with no other error (`lang.md` section 8):
/// it checks the program that would be compiled, and a run with an error
/// compiles nothing. A definition that mentions a declaration that failed is
/// still checked against the type that declaration claims, so that the run
/// reports more errors, and that reads a refused declaration as if it held.
/// The kernel has no notion of a failed declaration, since reading it as
/// declared is exactly what it would refuse.
fn kernel(
    session: &Session,
    run: &mut Elaboration,
    passes: &[Diagnostic],
    pipeline: Pipeline,
) -> Vec<Diagnostic> {
    let clean = failing(session.diagnostics(), false) == 0
        && failing(run.diagnostics(), false) == 0
        && failing(passes, false) == 0;
    if !clean {
        return Vec::new();
    }
    let globals = kernel_globals(run);
    // Each definition named `main` is the `main` of its program
    // (`lang.md` 4.2).
    let mains: Vec<GlobalId> = run
        .definitions()
        .iter()
        .filter(|defined| run.ctx().text_of(defined.name) == "main")
        .map(|defined| defined.global)
        .collect();
    let answer = match pipeline.end(run, &globals, &mains) {
        Some(answer) => answer,
        None if !lus_elab::verdicts::kept(run) => {
            let ctx = run.ctx();
            let cx = ctx.cx();
            let some_value = |name| ctx.text_of(name) == lus_term::term::SOME_VALUE;
            lus_kernel::check_program(
                cx.store(),
                cx.signature(),
                run.check_info(),
                &globals,
                &some_value,
                &mains,
            )
        }
        None => {
            let offers = lus_elab::verdicts::offers(run, &globals, lus_elab::verdicts::At::End)
                .into_iter()
                .map(pipeline::offered)
                .collect();
            let (answer, accepted) = {
                let ctx = run.ctx();
                let cx = ctx.cx();
                let some_value = |name| ctx.text_of(name) == lus_term::term::SOME_VALUE;
                lus_kernel::check_program_offered(
                    cx.store(),
                    cx.signature(),
                    run.check_info(),
                    &globals,
                    &some_value,
                    &mains,
                    offers,
                )
            };
            // A refusal is never kept; what was accepted beside it is.
            let found = accepted.into_iter().map(pipeline::found).collect();
            lus_elab::verdicts::keep(run, found);
            answer
        }
    };
    match answer {
        Ok(()) => Vec::new(),
        Err(refusals) => {
            let global_name = build::qualified_names(session, run);
            refusals
                .iter()
                .map(|refusal| lowering::kernel_refusal(session, run, &global_name, refusal))
                .collect()
        }
    }
}

/// Elaborates the session, taking from `cache` when there is one, runs the
/// passes over each closed part of a module as it is left, and keeps the
/// kernel a part behind on a thread of its own, which [`kernel`] asks for
/// its answer. What the passes found is reported by
/// `lus_elab::passes::finish`.
fn elaborate_beside_kernel(
    session: &Session,
    cache: Option<std::rc::Rc<lus_elab::kept::Cache>>,
) -> (Elaboration<'_, 'static>, lus_elab::passes::Passed, Pipeline) {
    let mut pipeline = Pipeline::start();
    let mut passed = lus_elab::passes::Passed::default();
    let run = lus_elab::top::elaborate_each(session, cache, &mut |run, so_far, whole| {
        if !pipeline.wants(run, whole) {
            return;
        }
        if let Some(piece) = lus_elab::passes::part(run, &mut passed, so_far, whole) {
            pipeline.left(session, run, &piece);
        }
    });
    (run, passed, pipeline)
}

/// The declared types of the run that the backend has no layout for
/// (LUS6009, `lang.md` 2.2). It is asked of every run, so that `check` says
/// what `build` would.
fn declared_layouts(session: &Session, run: &Elaboration) -> Vec<Diagnostic> {
    lowering::declared_types_with_no_layout(session, run)
}

/// Every global the run declared, in the order the elaborator checked them,
/// which is the order the kernel checks them in.
fn kernel_globals(run: &Elaboration) -> Vec<GlobalId> {
    run.declared()
        .iter()
        .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
        .collect()
}

/// The errors of every phase in the one order a run reports them: the modules
/// in order, and inside a module by position (`lang.md` section 8). Each
/// phase already gives its own in that order, so the sort only merges them.
///
/// Warnings and edits stand only in the files of the paths the run names
/// (`lang.md` 8): a warning elsewhere, or one whose fix writes elsewhere,
/// is not reported, and an error keeps only the edits in those files.
fn all_diagnostics(
    session: &Session,
    run: &Elaboration,
    passes: Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    let mut diags: Vec<Diagnostic> = session.diagnostics().to_vec();
    diags.extend(run.diagnostics().iter().cloned());
    diags.extend(passes);
    diags.retain_mut(|diag| {
        let named = |loc: lus_diag::span::Loc| session.is_named(loc.file);
        if diag.is_error() {
            diag.edits.retain(|edit| named(edit.loc));
            return true;
        }
        named(diag.loc) && !diag.edits.is_empty() && diag.edits.iter().all(|edit| named(edit.loc))
    });
    sort(&mut diags, &session.file_order());
    diags
}

/// How many of `diags` fail the run: the errors, and the warnings too under
/// `--deny-warnings`.
fn failing(diags: &[Diagnostic], deny_warnings: bool) -> usize {
    diags
        .iter()
        .filter(|diag| deny_warnings || diag.is_error())
        .count()
}

/// `lus dump modules`: the module graph of the run on standard output, and the
/// diagnostics on standard error in text form, as the other dumps print them.
fn dump_modules(
    roots: &[(String, String)],
    paths: &[String],
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    let session = session_of(roots, paths, build::default_target());
    for input in session.input_errors() {
        output::io_error(err, &input.path, &input.reason);
    }
    let _ = write!(out, "{}", dump::print_modules(&session));
    output::write_diagnostics(err, session.diagnostics(), &session.sources, Format::Text);
    status(
        !session.input_errors().is_empty(),
        failing(session.diagnostics(), false),
    )
}

/// The whole of phase 1 on the files of this machine: the module graph, and
/// then the top-level names of every module that is checked. Under the root
/// `std` the module `std.target` is the one the compiler writes for `target`
/// (`lang.md` 6).
fn session_of(roots: &[(String, String)], paths: &[String], target: Target) -> Session {
    session_from(&DiskFiles, roots, paths, target)
}

/// The same, over the files `below`.
fn session_from(
    below: &dyn lus_elab::files::Files,
    roots: &[(String, String)],
    paths: &[String],
    target: Target,
) -> Session {
    let library = roots.iter().find(|(name, _)| name == "std");
    let mut session = match library {
        Some((_, dir)) => {
            let overlay = Overlay {
                below,
                path: files::target_path(dir),
                text: target_module(target.constructor()),
            };
            load(&overlay, roots, paths)
        }
        None => load(below, roots, paths),
    };
    collect(&mut session);
    session
}

/// Which dump of one module is asked for. They run the whole of phase 2 and
/// print one module of it, so they share everything but the printing.
#[derive(Clone, Copy)]
enum OneModule {
    /// `dump core`: each definition as `name : type` and `name = body`.
    Core,
    /// `dump holes`: each hole with its goal and its hypotheses.
    Holes,
}

/// `lus dump core` and `lus dump holes`: what one file became on standard
/// output, and the diagnostics of the run on standard error, as the other
/// dumps print them. The run is for `target`, or for the default target.
fn dump_one(
    what: OneModule,
    roots: &[(String, String)],
    file: &str,
    target: Option<Target>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> u8 {
    let asked = files::printed_path(file);
    let target = target.unwrap_or_else(build::default_target);
    let session = session_of(roots, std::slice::from_ref(&asked), target);
    for input in session.input_errors() {
        output::io_error(err, &input.path, &input.reason);
    }
    // `dump holes` reports every hole, so each is written out as it is
    // decided.
    let mut run = match what {
        OneModule::Holes => lus_elab::top::elaborate_with(&session, |ctx| ctx.report_holes()),
        OneModule::Core => elaborate(&session),
    };
    // `dump core` shows the marks the passes infer, so they run before it is
    // written (`lang.md` 1.2). What they refuse is not printed here: a dump is
    // a picture of what one module became, and `lus check` is what reports.
    if matches!(what, OneModule::Core) {
        let _ = lus_elab::passes::run(&mut run);
    }
    if let Some(module) = session
        .modules()
        .iter()
        .find(|module| session.path_of(module.id) == asked)
    {
        let text = match what {
            OneModule::Core => lus_elab::dump::print_module(&mut run, module.id),
            OneModule::Holes => {
                lus_elab::dump::print_holes(&mut run, module.file, &session.sources)
            }
        };
        let _ = write!(out, "{text}");
    }
    let diags = all_diagnostics(&session, &run, Vec::new());
    output::write_diagnostics(err, &diags, &session.sources, Format::Text);
    status(!session.input_errors().is_empty(), failing(&diags, false))
}

/// What was not checked, in the order of the modules: a module that was not
/// checked at all, and then every definition of a module that was checked
/// whose type could not be found (`lang.md` section 8).
fn not_checked(session: &Session, run: &Elaboration) -> Vec<NotChecked> {
    let mut found = Vec::new();
    for module in session.modules() {
        if let ModuleState::NotChecked { because } = &module.state {
            found.push(NotChecked {
                what: module.name.clone(),
                because: dump::reason(session, because).to_string(),
                mentions: false,
            });
            // A module that was not checked has no definition of its own.
            continue;
        }
        for definition in run.not_checked() {
            if definition.module == module.id {
                found.push(NotChecked {
                    what: format!("{}.{}", module.name, definition.name),
                    because: definition.because.clone(),
                    mentions: true,
                });
            }
        }
    }
    found
}

/// `lus dump tokens FILE` and `lus dump ast FILE`: what the file becomes on
/// standard output, and its diagnostics on standard error in text form.
fn dump_file(what: OneFile, file: &str, out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    let display = files::printed_path(file);
    let text = match files::read(file) {
        Ok(text) => text,
        Err(reason) => {
            output::io_error(err, &display, &reason);
            return 2;
        }
    };
    let mut sources = SourceMap::new();
    let mut interner = Interner::new();
    let id = sources.add(display, text);
    let mut diags = match what {
        OneFile::Tokens => {
            let (tokens, diags) = lex(id, sources.text(id));
            for token in &tokens {
                // A span of the lexer is always inside the text and on a
                // character boundary, but a miss must not end the run.
                let text = sources.text(id).get(token.span.range()).unwrap_or("");
                let _ = writeln!(
                    out,
                    "{:?} {}..{} `{text}`",
                    token.kind, token.span.start, token.span.end
                );
            }
            diags
        }
        OneFile::Tree => {
            let (ast, diags) = parse(id, sources.text(id), &mut interner);
            let _ = write!(out, "{}", print_ast(&ast, sources.text(id), &interner));
            diags
        }
    };
    sort(&mut diags, &[id]);
    output::write_diagnostics(err, &diags, &sources, Format::Text);
    status(false, failing(&diags, false))
}

/// The exit status of a run the compiler could not finish, or whose cache
/// was found wrong: the program may be fine.
const BROKE: u8 = 3;

/// The exit status of a run: 2 when a file could not be read, 1 when the
/// files gave errors, 0 when nothing went wrong.
fn status(trouble: bool, errors: usize) -> u8 {
    if trouble {
        2
    } else if errors != 0 {
        1
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(args: &[&str]) -> (u8, String, String) {
        let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let status = run(&args, &mut out, &mut err);
        let out = String::from_utf8(out).unwrap_or_default();
        let err = String::from_utf8(err).unwrap_or_default();
        (status, out, err)
    }

    #[test]
    fn the_usage_has_the_ten_lines() {
        let (_, _, err) = call(&["check"]);
        let lines: Vec<&str> = err.lines().collect();
        assert_eq!(lines.len(), 10, "{err}");
        assert!(lines[0].starts_with("lus check "), "{err}");
        assert_eq!(
            lines[1],
            "lus build [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] \
             [--no-attributes] [--emit-ir] [--timings] [-l NAME] [-L DIR]... -o OUT FILE [INPUT]..."
        );
        assert_eq!(
            lines[2],
            "lus run [--root NAME=DIR]... [-l NAME] [-L DIR]... FILE [INPUT]..."
        );
        assert_eq!(lines[3], "lus dump tokens FILE");
        assert_eq!(lines[4], "lus dump ast FILE");
        assert_eq!(lines[5], "lus dump modules [--root NAME=DIR]... PATH...");
        assert_eq!(lines[6], "lus dump core [--root NAME=DIR]... FILE");
        assert_eq!(lines[7], "lus dump holes [--root NAME=DIR]... FILE");
        assert_eq!(lines[8], "lus dump rir [--root NAME=DIR]... FILE");
        assert_eq!(lines[9], "lus --version");
    }

    #[test]
    fn a_panic_of_the_work_is_an_internal_error_and_not_a_crash() {
        // The thread of a run carries a panic back as text, so a defect of
        // the checker is reported and the process still ends on its own.
        let made = on_a_big_stack_with(|| panic!("a defect of the checker"));
        assert_eq!(made.status, 3);
        assert!(made.out.is_empty());
        assert_eq!(
            String::from_utf8(made.err).unwrap_or_default(),
            "lus: internal error: a defect of the checker\n"
        );
    }

    #[test]
    fn the_work_of_a_run_has_a_stack_of_one_gibibyte() {
        // A term of the prelude goes 10,000 frames deep, which no thread's
        // own stack holds. The test walks down far enough that the 2 MiB of a
        // test thread would be gone.
        fn down(left: u32) -> u32 {
            let mut room = [0u8; 1024];
            room[0] = 1;
            if left == 0 {
                return u32::from(room[0]);
            }
            down(left - 1) + u32::from(room[0])
        }
        let made = on_a_big_stack_with(|| Made {
            status: u8::try_from(down(20_000) % 251).unwrap_or(0),
            out: Vec::new(),
            err: Vec::new(),
        });
        assert_eq!(u32::from(made.status), 20_001 % 251);
    }
}
