//! The `clang` driver and the run harness.
//!
//! The back end prints LLVM IR as text and hands it to `clang`, which
//! optimizes, assembles and links it. This module is that hand-off: it finds
//! `clang`, checks that its version is one this compiler writes IR for,
//! builds a program, and runs a built program under a time limit so that a
//! program which loops cannot hang a test suite.
//!
//! Every command line is a `ArrayList` of arguments given to [`std::process::Command`].
//! No shell is ever involved, so no path and no name needs quoting.

use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs;
use std::io::Read;
use std::ops::RangeInclusive;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use crate::layout::Target;
use crate::llvm::Dialect;

/// The LLVM major versions this compiler writes IR for. Textual LLVM IR is not
/// stable across versions, so the range is narrow and it is widened only by
/// running the suite on the new version.
pub const SUPPORTED_LLVM: RangeInclusive<u32> = 21..=21;

/// The environment variable that names the C compiler to use.
pub const CLANG_VARIABLE: &str = "LUS_CLANG";

/// How much `clang` is asked to optimize.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OptLevel {
    /// `-O0`: what the emitter wrote, near enough to read in the assembly.
    O0,
    /// `-O2`: the level a released program is built at.
    O2,
}

impl OptLevel {
    /// The flag to give `clang`.
    pub fn flag(self) -> &'static str {
        match self {
            OptLevel::O0 => "-O0",
            OptLevel::O2 => "-O2",
        }
    }

    /// A short name, for a directory or a message.
    pub fn name(self) -> &'static str {
        match self {
            OptLevel::O0 => "O0",
            OptLevel::O2 => "O2",
        }
    }
}

/// What the first line of `clang --version` says.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Version {
    /// LLVM's own major version. Every distribution we know of (Debian,
    /// Ubuntu, Homebrew, FreeBSD) repackages LLVM and keeps its numbering, so
    /// a vendor name in front of `clang version` does not change the number.
    Llvm(u32),
    /// A vendor whose numbering is its own, so LLVM's cannot be read off the
    /// line. Apple is the one: `Apple clang version 17.0.0` is not LLVM 17.
    Vendor {
        /// The vendor's name, as the line spells it.
        vendor: String,
        /// The vendor's own major number.
        major: u32,
    },
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Version::Llvm(major) => write!(f, "LLVM {major}"),
            Version::Vendor { vendor, major } => write!(f, "{vendor} clang {major}"),
        }
    }
}

/// Whether the `clang` that was found is one this compiler supports.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Supported {
    /// The line gave LLVM's version and it is inside [`SUPPORTED_LLVM`].
    Yes,
    /// The line gave LLVM's version and it is outside the range.
    No,
    /// The line gave a vendor's own number, so LLVM's version is not known.
    /// The caller may run, and should say that it does not know.
    Unknown,
}

/// The vendor whose `clang` numbering is its own and not LLVM's.
const OWN_NUMBERING: &str = "Apple";

/// Reads the version out of one line of `clang --version`, or `None` when that
/// line says nothing about a version.
pub fn version_of_line(line: &str) -> Option<Version> {
    let words: Vec<&str> = line.split_whitespace().collect();
    // The shape is `[VENDOR...] (clang|LLVM) version N.M.P [(...)]`.
    let at = words.iter().position(|word| *word == "version")?;
    let before = words.get(at.checked_sub(1)?)?;
    if *before != "clang" && *before != "LLVM" {
        return None;
    }
    let number = words.get(at + 1)?;
    let digits: String = number.chars().take_while(char::is_ascii_digit).collect();
    let major: u32 = digits.parse().ok()?;
    let vendor = words.get(..at - 1).unwrap_or(&[]).join(" ");
    if vendor == OWN_NUMBERING {
        Some(Version::Vendor { vendor, major })
    } else {
        Some(Version::Llvm(major))
    }
}

/// Reads the version out of the whole of what `clang --version` printed: the
/// first line that says a version wins.
fn version_of_output(text: &str) -> Option<(Version, String)> {
    text.lines()
        .find_map(|line| version_of_line(line).map(|found| (found, line.trim().to_string())))
}

/// A `clang` that was found and whose version was read.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Clang {
    program: PathBuf,
    version: Version,
    line: String,
}

impl Clang {
    /// Finds `clang`: `$LUS_CLANG`, else `clang` on the path. It runs
    /// `--version` once. A version that is known to be outside
    /// [`SUPPORTED_LLVM`] is an error; a vendor's own numbering is not, and
    /// [`Clang::version_is_supported`] then says it is not known.
    pub fn find() -> Result<Clang, DriverError> {
        Self::find_with(std::env::var_os(CLANG_VARIABLE).as_deref())
    }

    /// The same as [`Clang::find`] with the value of `$LUS_CLANG` passed in
    /// instead of read. A test uses this so that it does not have to write the
    /// environment, which every other test in the process shares.
    pub fn find_with(from_variable: Option<&OsStr>) -> Result<Clang, DriverError> {
        let from_variable = from_variable.filter(|value| !value.is_empty());
        let named = from_variable.is_some();
        let program = PathBuf::from(from_variable.unwrap_or_else(|| OsStr::new("clang")));
        let printed = Command::new(&program).arg("--version").output();
        let printed = match printed {
            Ok(printed) => printed,
            Err(error) => {
                return Err(DriverError::NotFound {
                    program,
                    named,
                    cause: error.to_string(),
                });
            }
        };
        let text = String::from_utf8_lossy(&printed.stdout).into_owned();
        let Some((version, line)) = version_of_output(&text) else {
            return Err(DriverError::NoVersion {
                program,
                printed: first_line(&text),
            });
        };
        let found = Clang {
            program,
            version,
            line,
        };
        if found.version_is_supported() == Supported::No {
            return Err(DriverError::Version {
                program: found.program,
                version: found.version,
                line: found.line,
            });
        }
        Ok(found)
    }

    /// The program that is run.
    pub fn program(&self) -> &Path {
        &self.program
    }

    /// The version its first line gave.
    pub fn version(&self) -> &Version {
        &self.version
    }

    /// What its LLVM has beyond the oldest one this compiler writes for.
    /// A vendor's own numbering does not say which LLVM is behind it, so
    /// nothing is assumed of it.
    pub fn dialect(&self) -> Dialect {
        match &self.version {
            Version::Llvm(major) => Dialect::of_llvm(*major),
            Version::Vendor { .. } => Dialect::default(),
        }
    }

    /// The line the version was read from, as `clang` printed it.
    pub fn version_line(&self) -> &str {
        &self.line
    }

    /// Whether this `clang` is inside the supported range. A vendor with its
    /// own numbering gives [`Supported::Unknown`]: the caller may build, and
    /// should warn that the LLVM version behind the vendor's is not known.
    pub fn version_is_supported(&self) -> Supported {
        match &self.version {
            Version::Llvm(major) => {
                if SUPPORTED_LLVM.contains(major) {
                    Supported::Yes
                } else {
                    Supported::No
                }
            }
            Version::Vendor { .. } => Supported::Unknown,
        }
    }

    /// What to say when the version is not known to be supported, or `None`
    /// when it is.
    pub fn version_warning(&self) -> Option<String> {
        match self.version_is_supported() {
            Supported::Yes => None,
            Supported::Unknown => Some(format!(
                "`{}` says `{}`, which is {}'s own numbering and not LLVM's, \
                 so whether it is {} cannot be known from the line. \
                 Name an LLVM build in {CLANG_VARIABLE} to be sure.",
                self.program.display(),
                self.line,
                OWN_NUMBERING,
                range_text(),
            )),
            // `Clang::find` refuses this one, so it is only reached by a
            // caller that built a `Clang` some other way.
            Supported::No => Some(format!(
                "`{}` is {}, and this compiler writes IR for {}.",
                self.program.display(),
                self.version,
                range_text(),
            )),
        }
    }

    /// Writes the IR next to the output and builds it. What the job links
    /// goes on the same command line after the IR, in its order. `clang`
    /// refuses `-o` with several inputs when it makes an object, so an
    /// object-only job takes the IR alone and links nothing.
    pub fn build(&self, job: &BuildJob<'_>) -> Result<(), DriverError> {
        let ir = ir_path(&job.out);
        if let Some(parent) = ir.parent() {
            fs::create_dir_all(parent).map_err(|error| DriverError::Io {
                path: parent.to_path_buf(),
                doing: "make the directory of the output",
                cause: error.to_string(),
            })?;
        }
        fs::write(&ir, job.ir).map_err(|error| DriverError::Io {
            path: ir.clone(),
            doing: "write the LLVM IR",
            cause: error.to_string(),
        })?;

        let mut args: Vec<OsString> = Vec::new();
        let links = !job.object_only;
        args.push(OsString::from(job.opt.flag()));
        // The IR carries a `target triple` line of its own. Without this the
        // build is noisy whenever the two agree only in spirit.
        args.push(OsString::from("-Wno-override-module"));
        // No product is fused into a sum where the IR does not say so: the
        // IR writes no `contract` flag and calls `llvm.fma` by name, and the
        // code generator is told to fuse nothing of its own (`lang.md` 5).
        args.push(OsString::from("-ffp-contract=off"));
        if Target::host() != Some(job.target) {
            args.push(OsString::from("-target"));
            args.push(OsString::from(job.target.triple()));
        }
        if job.object_only {
            args.push(OsString::from("-c"));
        } else if makes_threads(job.ir) {
            // The C library of some targets keeps threads in a library of
            // its own, and this is how `clang` is told to link it.
            args.push(OsString::from("-pthread"));
        }
        args.push(OsString::from("-o"));
        args.push(job.out.clone().into_os_string());
        args.push(ir.clone().into_os_string());
        if links {
            for link in job.link {
                link.push_to(&mut args);
            }
        }
        if links && fuses(job.ir) {
            // A target with no instruction of its own for a fused
            // multiply-add calls `fma` of the C library, which glibc keeps
            // in `libm`; on macOS `-lm` names the C library itself. It goes
            // after every object, where the linker looks for what they
            // call.
            args.push(OsString::from("-lm"));
        }

        let ran = Command::new(&self.program).args(&args).output();
        let ran = match ran {
            Ok(ran) => ran,
            Err(error) => {
                return Err(DriverError::NotFound {
                    program: self.program.clone(),
                    named: false,
                    cause: error.to_string(),
                });
            }
        };
        if ran.status.success() {
            return Ok(());
        }
        Err(DriverError::Failed {
            command: command_text(&self.program, &args),
            status: ran.status.code(),
            stderr: String::from_utf8_lossy(&ran.stderr).into_owned(),
        })
    }
}

/// True when the IR calls `pthread_create`: the program makes threads
/// (`lang.md` 5).
fn makes_threads(ir: &str) -> bool {
    ir.lines()
        .any(|line| line.starts_with("declare i32 @pthread_create("))
}

/// True when the IR calls `llvm.fma`, which a target with no fused
/// multiply-add of its own lowers to a call of `fma` or `fmaf` of `libm`
/// (`lang.md` 5).
fn fuses(ir: &str) -> bool {
    ir.lines().any(|line| {
        line.starts_with("declare ")
            && (line.contains("@llvm.fma.f64(") || line.contains("@llvm.fma.f32("))
    })
}

/// Where [`Clang::build`] writes the IR: the output path with `.ll` after it.
pub fn ir_path(out: &Path) -> PathBuf {
    let mut name = out.file_name().map(OsStr::to_os_string).unwrap_or_default();
    name.push(".ll");
    out.with_file_name(name)
}

/// One thing a build links with the program, as the command line gave it.
/// A static library is searched for the symbols the files before it left
/// unresolved, so the order is kept.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Link {
    /// `-l NAME`: the library `libNAME` in the directories of the linker.
    Library(String),
    /// `-L DIR`: one more directory a library is looked for in.
    Directory(PathBuf),
    /// A C file, an object or a static library, compiled where it is C and
    /// linked.
    Input(PathBuf),
}

impl Link {
    /// Puts the arguments of `clang` this stands for at the end of `args`.
    fn push_to(&self, args: &mut Vec<OsString>) {
        match self {
            Link::Library(name) => {
                args.push(OsString::from("-l"));
                args.push(OsString::from(name));
            }
            Link::Directory(dir) => {
                args.push(OsString::from("-L"));
                args.push(dir.clone().into_os_string());
            }
            Link::Input(file) => args.push(file.clone().into_os_string()),
        }
    }
}

/// One build: the IR, what to link with it, and where the result goes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BuildJob<'a> {
    /// The LLVM IR as text.
    pub ir: &'a str,
    /// Libraries, directories and files linked on the same command line, in
    /// order.
    pub link: &'a [Link],
    /// The program or object to write. The IR goes to this path with `.ll`
    /// after it.
    pub out: PathBuf,
    /// The machine to build for. `-target` is given only when it is not the
    /// host.
    pub target: Target,
    /// How much to optimize.
    pub opt: OptLevel,
    /// When true, `-c`: compile to an object and do not link. This is how a
    /// target that cannot be linked on this machine is still checked.
    pub object_only: bool,
}

/// What a built program did.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RunResult {
    /// The bytes it wrote to standard output.
    pub stdout: Vec<u8>,
    /// The bytes it wrote to standard error.
    pub stderr: Vec<u8>,
    /// Its exit status, or `None` when a signal killed it.
    pub status: Option<i32>,
}

/// How often the run loop asks whether the program has ended. Small enough
/// that a program of a few milliseconds is not held up, large enough that the
/// wait costs nothing.
const POLL: Duration = Duration::from_millis(2);

/// Runs a built program and gives what it wrote and its status. Past the time
/// limit the program is killed and the call is a [`DriverError::Timeout`], so
/// that a program which loops cannot hang the caller.
pub fn run(path: &Path, timeout: Duration) -> Result<RunResult, DriverError> {
    run_in(path, None, timeout)
}

/// [`run`], with the program started in `dir` where one is given, so that
/// the files it makes by a relative path are there.
pub fn run_in(
    path: &Path,
    dir: Option<&Path>,
    timeout: Duration,
) -> Result<RunResult, DriverError> {
    // A bare name would be looked up on the path, which is not what a caller
    // that built a file in a directory means.
    let program = if path.is_absolute() {
        path.to_path_buf()
    } else {
        Path::new(".").join(path)
    };
    let mut command = Command::new(&program);
    if let Some(dir) = dir {
        command.current_dir(dir);
    }
    let started = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn();
    let mut child = match started {
        Ok(child) => child,
        Err(error) => {
            return Err(DriverError::Io {
                path: program,
                doing: "run the program",
                cause: error.to_string(),
            });
        }
    };
    // The pipes are drained while we wait, so a program that writes more than
    // a pipe holds does not block on its own output.
    let out_reader = child.stdout.take().map(drain);
    let err_reader = child.stderr.take().map(drain);

    let deadline = Instant::now() + timeout;
    let mut ended = None;
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                ended = Some(status);
                break;
            }
            Ok(None) => {}
            Err(error) => {
                let _ = child.kill();
                return Err(DriverError::Io {
                    path: program,
                    doing: "wait for the program",
                    cause: error.to_string(),
                });
            }
        }
        if Instant::now() >= deadline {
            break;
        }
        thread::sleep(POLL);
    }

    let Some(status) = ended else {
        let _ = child.kill();
        let _ = child.wait();
        // The readers end once the pipes close, which the kill does.
        let _ = out_reader.map(join);
        let _ = err_reader.map(join);
        return Err(DriverError::Timeout {
            path: program,
            limit: timeout,
        });
    };
    Ok(RunResult {
        stdout: out_reader.map(join).unwrap_or_default(),
        stderr: err_reader.map(join).unwrap_or_default(),
        status: status.code(),
    })
}

/// Reads a pipe to its end in a thread of its own.
fn drain<R: Read + Send + 'static>(mut handle: R) -> thread::JoinHandle<Vec<u8>> {
    thread::spawn(move || {
        let mut bytes = Vec::new();
        // A read that fails leaves what was read; the caller sees a short
        // output, which is more use than no output at all.
        let _ = handle.read_to_end(&mut bytes);
        bytes
    })
}

/// What a reader thread read. A thread that panicked gives nothing.
fn join(handle: thread::JoinHandle<Vec<u8>>) -> Vec<u8> {
    handle.join().unwrap_or_default()
}

/// Why the driver could not do what it was asked.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DriverError {
    /// No C compiler runs under that name.
    NotFound {
        /// The name that was tried.
        program: PathBuf,
        /// True when `$LUS_CLANG` named it.
        named: bool,
        /// What the operating system said.
        cause: String,
    },
    /// The compiler ran but said nothing about a version.
    NoVersion {
        /// The name that was tried.
        program: PathBuf,
        /// Its first line.
        printed: String,
    },
    /// The version is outside [`SUPPORTED_LLVM`].
    Version {
        /// The name that was tried.
        program: PathBuf,
        /// What was read.
        version: Version,
        /// The line it was read from.
        line: String,
    },
    /// `clang` ran and refused the work.
    Failed {
        /// The command line, for a person to run again by hand.
        command: String,
        /// The status it ended with, or `None` when a signal killed it.
        status: Option<i32>,
        /// Everything it wrote to standard error.
        stderr: String,
    },
    /// A file could not be read or written.
    Io {
        /// The file or directory.
        path: PathBuf,
        /// What was being done to it.
        doing: &'static str,
        /// What the operating system said.
        cause: String,
    },
    /// A program did not end inside its time limit and was killed.
    Timeout {
        /// The program.
        path: PathBuf,
        /// The limit it passed.
        limit: Duration,
    },
}

impl fmt::Display for DriverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DriverError::NotFound {
                program,
                named,
                cause,
            } => {
                write!(f, "`{}` does not run ({cause}). ", program.display())?;
                if *named {
                    write!(
                        f,
                        "{CLANG_VARIABLE} names it. Point {CLANG_VARIABLE} at a `clang` \
                         that is there, or clear it to use the one on the path."
                    )
                } else {
                    write!(
                        f,
                        "Put `clang` on the path or name one in {CLANG_VARIABLE}."
                    )
                }
            }
            DriverError::NoVersion { program, printed } => write!(
                f,
                "`{}` does not say which version it is. Its first line is `{printed}`. \
                 Name a `clang` in {CLANG_VARIABLE}.",
                program.display()
            ),
            DriverError::Version {
                program,
                version,
                line,
            } => write!(
                f,
                "`{}` is {version}, and this compiler writes IR for {}. \
                 Its first line is `{line}`. Name a supported `clang` in {CLANG_VARIABLE}.",
                program.display(),
                range_text()
            ),
            DriverError::Failed {
                command,
                status,
                stderr,
            } => {
                let ended = match status {
                    Some(code) => format!("ended with {code}"),
                    None => "was killed by a signal".to_string(),
                };
                write!(f, "this command {ended}:\n  {command}\nit said:\n{stderr}")
            }
            DriverError::Io { path, doing, cause } => {
                write!(f, "cannot {doing} at {}: {cause}", path.display())
            }
            DriverError::Timeout { path, limit } => write!(
                f,
                "{} did not end inside {:.1} seconds and was killed",
                path.display(),
                limit.as_secs_f64()
            ),
        }
    }
}

impl std::error::Error for DriverError {}

/// The supported range, as a person reads it.
fn range_text() -> String {
    if SUPPORTED_LLVM.start() == SUPPORTED_LLVM.end() {
        format!("LLVM {}", SUPPORTED_LLVM.start())
    } else {
        format!(
            "LLVM {} to {}",
            SUPPORTED_LLVM.start(),
            SUPPORTED_LLVM.end()
        )
    }
}

/// The first line of what a program printed, for a message.
fn first_line(text: &str) -> String {
    text.lines().next().unwrap_or("").trim().to_string()
}

/// A command line as one string, for a message only. Nothing runs through a
/// shell, so this is never parsed back.
fn command_text(program: &Path, args: &[OsString]) -> String {
    let mut text = program.display().to_string();
    for arg in args {
        text.push(' ');
        text.push_str(&arg.to_string_lossy());
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn llvms_own_line_gives_its_major() {
        assert_eq!(
            version_of_line("clang version 21.1.0 (https://github.com/llvm/llvm-project abc)"),
            Some(Version::Llvm(21))
        );
    }

    #[test]
    fn apples_line_is_apples_own_numbering() {
        assert_eq!(
            version_of_line("Apple clang version 17.0.0 (clang-1700.0.13.3)"),
            Some(Version::Vendor {
                vendor: "Apple".to_string(),
                major: 17
            })
        );
    }

    #[test]
    fn the_dialect_follows_the_version_of_llvm_and_assumes_nothing_of_a_vendor() {
        let of = |version: Version| Clang {
            program: PathBuf::from("clang"),
            version,
            line: String::new(),
        };
        assert_eq!(of(Version::Llvm(21)).dialect(), Dialect::default());
        assert!(of(Version::Llvm(22)).dialect().ptrtoaddr);
        let apple = Version::Vendor {
            vendor: "Apple".to_string(),
            major: 30,
        };
        assert_eq!(of(apple).dialect(), Dialect::default());
    }

    #[test]
    fn a_program_that_makes_threads_is_linked_with_them() {
        assert!(makes_threads(
            "target triple = \"x\"\n\ndeclare i32 @pthread_create(ptr, ptr, ptr, ptr)\n"
        ));
        assert!(!makes_threads("declare ptr @malloc(i64 noundef)\n"));
    }

    #[test]
    fn a_program_that_fuses_is_linked_with_the_library_of_fma() {
        assert!(fuses(
            "declare double @llvm.fma.f64(double, double, double)\n"
        ));
        assert!(fuses("declare float @llvm.fma.f32(float, float, float)\n"));
        assert!(!fuses("declare double @llvm.sqrt.f64(double)\n"));
    }

    #[test]
    fn apples_older_line_says_llvm_and_is_still_apples() {
        assert_eq!(
            version_of_line("Apple LLVM version 10.0.1 (clang-1001.0.46.4)"),
            Some(Version::Vendor {
                vendor: "Apple".to_string(),
                major: 10
            })
        );
    }

    #[test]
    fn debian_keeps_llvms_numbering() {
        assert_eq!(
            version_of_line("Debian clang version 19.1.7 (3)"),
            Some(Version::Llvm(19))
        );
    }

    #[test]
    fn ubuntu_keeps_llvms_numbering() {
        assert_eq!(
            version_of_line("Ubuntu clang version 18.1.3 (1ubuntu1)"),
            Some(Version::Llvm(18))
        );
    }

    #[test]
    fn homebrew_keeps_llvms_numbering() {
        assert_eq!(
            version_of_line("Homebrew clang version 21.1.0"),
            Some(Version::Llvm(21))
        );
    }

    #[test]
    fn a_line_with_no_version_gives_nothing() {
        assert_eq!(version_of_line("Target: arm64-apple-darwin27.0.0"), None);
        assert_eq!(version_of_line("cc (Debian 12.2.0-14) 12.2.0"), None);
        assert_eq!(version_of_line(""), None);
        assert_eq!(version_of_line("version 21"), None);
        assert_eq!(version_of_line("clang version"), None);
        assert_eq!(version_of_line("clang version x.y"), None);
    }

    #[test]
    fn the_version_is_read_from_the_first_line_that_has_one() {
        let printed = "Apple clang version 21.0.0 (clang-2100.3.34.2)\n\
                       Target: arm64-apple-darwin27.0.0\n\
                       Thread model: posix\n";
        let found = version_of_output(printed);
        assert_eq!(
            found,
            Some((
                Version::Vendor {
                    vendor: "Apple".to_string(),
                    major: 21
                },
                "Apple clang version 21.0.0 (clang-2100.3.34.2)".to_string()
            ))
        );
    }

    #[test]
    fn a_version_inside_the_range_is_supported() {
        let found = Clang {
            program: PathBuf::from("clang"),
            version: Version::Llvm(21),
            line: "clang version 21.1.0".to_string(),
        };
        assert_eq!(found.version_is_supported(), Supported::Yes);
        assert_eq!(found.version_warning(), None);
    }

    #[test]
    fn a_version_outside_the_range_is_not() {
        let found = Clang {
            program: PathBuf::from("clang"),
            version: Version::Llvm(19),
            line: "Debian clang version 19.1.7 (3)".to_string(),
        };
        assert_eq!(found.version_is_supported(), Supported::No);
        let warning = found.version_warning().unwrap_or_default();
        assert!(warning.contains(&range_text()), "{warning}");
    }

    #[test]
    fn a_vendors_own_numbering_is_not_known() {
        let found = Clang {
            program: PathBuf::from("clang"),
            version: Version::Vendor {
                vendor: "Apple".to_string(),
                major: 21,
            },
            line: "Apple clang version 21.0.0 (clang-2100.3.34.2)".to_string(),
        };
        assert_eq!(found.version_is_supported(), Supported::Unknown);
        let warning = found.version_warning().unwrap_or_default();
        assert!(warning.contains("Apple"), "{warning}");
        assert!(warning.contains(&range_text()), "{warning}");
    }

    #[test]
    fn the_message_of_a_version_outside_the_range_names_both() {
        let error = DriverError::Version {
            program: PathBuf::from("/usr/bin/clang"),
            version: Version::Llvm(19),
            line: "Debian clang version 19.1.7 (3)".to_string(),
        };
        let text = error.to_string();
        assert!(text.contains("LLVM 19"), "{text}");
        assert!(text.contains(&range_text()), "{text}");
        assert!(text.contains(CLANG_VARIABLE), "{text}");
    }

    #[test]
    fn a_clang_that_is_not_there_says_where_to_put_one() {
        // The value is passed in, not written to the environment, so this test
        // does not race with any other test of this process.
        let missing = OsStr::new("/nowhere/at/all/clang");
        let found = Clang::find_with(Some(missing));
        let Err(error) = found else {
            panic!("`{}` must not be a C compiler", missing.to_string_lossy());
        };
        let DriverError::NotFound { named, .. } = &error else {
            panic!("the error is {error:?}");
        };
        assert!(*named, "the variable named it");
        let text = error.to_string();
        assert!(text.contains(CLANG_VARIABLE), "{text}");
        assert!(text.contains("/nowhere/at/all/clang"), "{text}");
    }

    #[test]
    fn an_empty_variable_falls_back_to_the_path() {
        // An empty `LUS_CLANG` is a variable nobody set on purpose.
        let found = Clang::find_with(Some(OsStr::new("")));
        match found {
            Ok(found) => assert_eq!(found.program(), Path::new("clang")),
            Err(DriverError::NotFound { program, named, .. }) => {
                assert_eq!(program, PathBuf::from("clang"));
                assert!(!named);
            }
            // A `clang` on the path outside the supported range was still found there.
            Err(DriverError::Version { program, .. }) => {
                assert_eq!(program, PathBuf::from("clang"));
            }
            Err(error) => panic!("the error is {error:?}"),
        }
    }

    #[test]
    fn the_ir_goes_next_to_the_output() {
        assert_eq!(
            ir_path(Path::new("/tmp/run/hello/hello")),
            PathBuf::from("/tmp/run/hello/hello.ll")
        );
        // An object keeps its own name, so the two never collide.
        assert_eq!(
            ir_path(Path::new("/tmp/run/hello/hello.o")),
            PathBuf::from("/tmp/run/hello/hello.o.ll")
        );
    }
}
