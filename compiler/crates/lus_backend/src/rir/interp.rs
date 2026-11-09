//! An interpreter of a `Program`, for tests only. It runs a function of the
//! runtime IR on values, so that what the lowering makes of a core program can
//! be compared with what evaluation of the core gives, without a C compiler.
//!
//! Memory is one flat array of bytes, laid out by [`Layouts`] for the target,
//! so a `load`, a `store`, a `fieldaddr` and an `elemaddr` touch the bytes the
//! emitter would. An integer is as many bytes as its width, little endian,
//! and a `byte` is one byte. A byte is the eight
//! bits memory holds there, a piece of an address like any other: every
//! byte of this memory is defined, zero before anything is written, so
//! `freeze` gives the byte it is given.
//! A `ptr` and a `code` are eight bytes little endian;
//! a `code` is the number of its function plus one, so that 0 is never a
//! function. A variant in memory is its tag word, then the leaves of its
//! constructor at the offsets `Layouts` gives (`lang.md` section 5); a niche
//! variant is its one address, and 0 is its empty constructor.
//!
//! The first page is never handed out, so null and every field of null is an
//! error. `malloc` bumps and `free` marks its block dead without ever giving
//! it back, so a use after free is always seen. `realloc` always moves: it
//! takes a fresh block, copies what both sizes hold, and marks the old one
//! dead, so a program that keeps using the old address is caught too. A
//! string constant is its bytes and a final 0, in a block that may not be
//! written, and a constant of static data is its scalars at the offsets
//! `Layouts` gives, with zero between them, in a block that may not be
//! written either. A cell of static memory is laid out the same way, in a
//! block the program writes and never frees. `memcpy` is `memmove` between two ranges that do not
//! overlap, and an error between two that do.
//!
//! An instruction on integers whose operation has no result, a division by
//! zero or a shift by the width, is [`InterpError::NoResult`]: its operands
//! are ones a proof ruled out, and the machine gives nothing for them.
//!
//! By default the facts a proof gave are trusted: `nuw`, `nsw` and `inbounds`
//! change nothing, and a `load` or a `store` reads and writes wherever its
//! address is. Under [`Strict::Yes`] each one is checked where it is used,
//! and so is the address of every `load` and `store` that is not marked
//! `unaligned`, which the alignment of its leaf has to divide, and a
//! parameter said to be a power of two where a call enters, and one that
//! does not hold is [`InterpError::FactWasWrong`]: the proof that
//! gave it was wrong, and the emitter would have told LLVM something false.
//! An `unreachable` end, and a `switch` with no arm for the constructor it
//! meets, are errors: the emitter traps there under `--no-attributes`, so an
//! interpreter that meets one has found a program the checker should have
//! refused.
//!
//! An address is its number, so `address` and `expose` give the word of
//! the address, and `fromexposed` the address of a word. `expose` keeps the
//! address among the exposed ones, and `fromexposed` stops the run unless
//! its word is one of them and the block it is in is still there: the
//! number of an address that was never exposed, or of a cell that ended,
//! names no cell (`lang.md` 2.10). No block is ever made again at an address
//! that ended, so a number never names a cell made after.
//!
//! A thread runs to its end where it is made: `threadcreate` writes the
//! handle, calls the entry on the stack of the thread that made it, and gives
//! 0 once it returned. That is one of the schedules the machine may choose,
//! the one where the new thread ends before the old one goes on, and no other
//! is tried: a thread that waits for what the one that made it does next
//! never ends here, and the run stops at its bound of steps. A `threadjoin`
//! of a handle that names no thread, or one that was joined already, is an
//! error.
//!
//! So one thread runs at a time, an atomic instruction is its read and its
//! write with nothing between them, and a fence is nothing: every order
//! gives what `seqcst` gives, which each order allows.
//!
//! Frames live on a stack of their own, so a deep recursion is an error and
//! never a crash, and a `tailcall` reuses the frame it leaves.
//!
//! A `slot` and an `alloca` take a block of their own, which C may not
//! `free`. One `slot` op gives the same block every time it runs in one call.
//! An `alloca` op that runs again in one call ends the block it gave before,
//! as the stack restore before its block does, and every block of a frame ends
//! when the frame returns or makes a tail call. A use of one that ended is a
//! use after free.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::verify::{RirError, verify};
use super::{
    BlockId, CArg, CType, End, FuncId, Function, Inst, Op, Program, Ty, ValueId, VariantId,
    VectorTy,
};
use super::{float, int, vector};
use crate::layout::{LayoutError, Layouts, Scalar, Target};

/// A bound on the instructions a run may take, block ends counted. It is there
/// so that a test of a program that loops ends with an error and never hangs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Steps(pub u64);

impl Steps {
    /// One hundred million. The most any program of the test suite takes is
    /// twelve million, for two recursion cycles of a million turns each, so
    /// this is room enough and still ends a loop in a few seconds.
    pub const DEFAULT: Steps = Steps(100_000_000);
}

impl Default for Steps {
    fn default() -> Self {
        Steps::DEFAULT
    }
}

/// Whether a run checks the facts a proof gave, or trusts them as the emitter
/// does.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Strict {
    /// `nuw`, `nsw` and `inbounds` change nothing, and an `unreachable` end is
    /// [`InterpError::Unreachable`].
    #[default]
    No,
    /// An `add`, `truncated_difference` or `mul` marked `nuw` or `nsw` that wraps, an `elemaddr`
    /// marked `inbounds` whose address leaves the block of its base, a
    /// `load` or a `store` not marked `unaligned` at an address the
    /// alignment of its leaf does not divide, a parameter said to be a
    /// power of two that is not, and an `unreachable` end that is reached
    /// are [`InterpError::FactWasWrong`].
    Yes,
}

/// How deep calls may nest before the run stops with
/// [`InterpError::StackOverflow`]. A `tailcall` never adds to it.
pub const MOST_FRAMES: usize = 1_000_000;

/// How many threads may stand made and not joined at once. A
/// `threadcreate` past it makes nothing and gives `EAGAIN`, as
/// `pthread_create` does when the system has no room for one more, so the
/// path of a program where no thread is made runs here too (`lang.md` 5).
/// [`run_with_threads`] runs a program under another bound, 0 among them.
pub const MOST_THREADS: usize = 64;

/// What `threadcreate` gives when no thread was made: `EAGAIN` of Linux.
const NO_ROOM: u64 = 11;

/// How many bytes the whole memory may take. A `malloc` past it gives null,
/// which a program has to be ready for anyway.
pub const MEMORY_LIMIT: u64 = 1 << 28;

/// The first address ever handed out. Everything below it is the page of null,
/// so an access through null or a field of null is caught.
const FIRST_ADDRESS: u64 = 4096;

/// The alignment of every block `malloc` gives, as the C library's.
const BLOCK_ALIGN: u64 = 16;

/// How a run ended.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Outcome {
    /// Everything the program wrote to standard output.
    pub output: Vec<u8>,
    /// The status the parent process would see: 0 when `main` returns, and the
    /// low eight bits of the argument of `exit` when it is called.
    pub exit: i32,
}

/// Why a run stopped without an outcome.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum InterpError {
    /// The verifier refused the program.
    Invalid(Vec<RirError>),
    /// The program has no layout on the target.
    Layout(LayoutError),
    /// The program has no `main`.
    NoMain,
    /// A function was run on values that are not what its parameters take.
    Arguments {
        /// The function.
        function: String,
    },
    /// A C symbol this interpreter does not know.
    UnknownSymbol(String),
    /// A C symbol it knows, declared with C types that are not its own.
    SymbolSignature(String),
    /// An access at or near the null address.
    Null {
        /// The address.
        address: u64,
    },
    /// An access to a block that was freed.
    UseAfterFree {
        /// The address.
        address: u64,
    },
    /// An access that is not inside one block.
    OutOfBounds {
        /// The address.
        address: u64,
        /// How many bytes were touched.
        size: u64,
    },
    /// A write to a string constant.
    ReadOnly {
        /// The address.
        address: u64,
    },
    /// A `free` of an address that is not the start of a live block.
    InvalidFree {
        /// The address.
        address: u64,
    },
    /// A `free` of a block that was freed already.
    DoubleFree {
        /// The address.
        address: u64,
    },
    /// A `realloc` of a live block to zero bytes. C leaves to the library
    /// whether that frees the block, so a program never asks for it.
    ReallocToZero {
        /// The address of the block.
        address: u64,
    },
    /// A variant read from memory whose tag names no constructor.
    BadTag {
        /// What it is called.
        variant: String,
        /// The tag word that was read.
        tag: u64,
    },
    /// A code address read from memory that names no function.
    BadCode {
        /// The word that was read.
        word: u64,
    },
    /// A call through a code address whose function takes or gives back other
    /// types than the call says.
    CodeMismatch {
        /// The function the address names.
        function: String,
    },
    /// An `unreachable` end was reached.
    Unreachable {
        /// The function.
        function: String,
        /// The number of the block.
        block: u32,
    },
    /// A `switch` met a constructor it has no arm for.
    NoArm {
        /// The function.
        function: String,
        /// The number of the block.
        block: u32,
        /// The constructor met.
        ctor: String,
    },
    /// Under [`Strict::Yes`], a fact a proof gave does not hold where it is
    /// used.
    FactWasWrong {
        /// The function.
        function: String,
        /// The number of the block.
        block: u32,
        /// Which fact, and what the values were.
        fact: String,
    },
    /// An instruction on integers met operands it has no result for: the
    /// proof its operation owes did not hold.
    NoResult {
        /// The function.
        function: String,
        /// The number of the block.
        block: u32,
        /// The instruction, and why it has none.
        what: String,
    },
    /// The run took more instructions than its bound.
    OutOfSteps,
    /// Calls nested deeper than [`MOST_FRAMES`].
    StackOverflow,
    /// A `slot` or an `alloca` found no room left in the memory of the
    /// interpreter. The memory is never taken back, so that a use after the
    /// end is caught, and a loop or a cycle of tail calls that makes a block
    /// of the stack at each turn fills it, as one `alloca` larger than the
    /// memory does at once.
    StackFull,
    /// The constructor of a niche variant that holds the address was made from
    /// null, which reads back as the other constructor.
    NullInNiche {
        /// The variant.
        variant: String,
    },
    /// A `memcpy` between two ranges that overlap, which C leaves undefined.
    Overlap {
        /// Where the bytes go.
        to: u64,
        /// Where they come from.
        from: u64,
        /// How many there are.
        size: u64,
    },
    /// A `threadjoin` of a word that is the handle of no thread, or of a
    /// thread that was joined already.
    NoThread {
        /// The word.
        handle: u64,
    },
    /// A `fromexposed` of a word that is the address of no exposed cell that
    /// is there.
    NotExposed {
        /// The word.
        number: u64,
    },
    /// The program is broken in a way the verifier should have refused.
    Broken(String),
}

impl fmt::Display for InterpError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InterpError::Invalid(errors) => {
                write!(out, "the program does not verify:")?;
                for error in errors {
                    write!(out, "\n  {error}")?;
                }
                Ok(())
            }
            InterpError::Layout(error) => write!(out, "the program has no layout: {error}"),
            InterpError::NoMain => write!(out, "the program has no `main`"),
            InterpError::Arguments { function } => {
                write!(
                    out,
                    "`{function}` is run on values its parameters do not take"
                )
            }
            InterpError::UnknownSymbol(name) => {
                write!(
                    out,
                    "the C symbol `{name}` is not one the interpreter knows"
                )
            }
            InterpError::SymbolSignature(name) => {
                write!(
                    out,
                    "the C symbol `{name}` is declared with types not its own"
                )
            }
            InterpError::Null { address } => write!(out, "an access to null, at {address:#x}"),
            InterpError::UseAfterFree { address } => {
                write!(out, "an access to freed memory at {address:#x}")
            }
            InterpError::OutOfBounds { address, size } => {
                write!(
                    out,
                    "an access of {size} bytes at {address:#x} is outside any block"
                )
            }
            InterpError::ReadOnly { address } => {
                write!(out, "a write to a string constant at {address:#x}")
            }
            InterpError::InvalidFree { address } => {
                write!(
                    out,
                    "a `free` of {address:#x}, which is no block `malloc` gave"
                )
            }
            InterpError::DoubleFree { address } => {
                write!(out, "a second `free` of the block at {address:#x}")
            }
            InterpError::ReallocToZero { address } => {
                write!(
                    out,
                    "a `realloc` of the block at {address:#x} to zero bytes, which C leaves to the library"
                )
            }
            InterpError::BadTag { variant, tag } => {
                write!(
                    out,
                    "a `{variant}` in memory has the tag {tag}, which is no constructor"
                )
            }
            InterpError::BadCode { word } => {
                write!(out, "the code address {word:#x} names no function")
            }
            InterpError::CodeMismatch { function } => write!(
                out,
                "a call through a code address does not have the types of `{function}`"
            ),
            InterpError::Unreachable { function, block } => {
                write!(
                    out,
                    "`unreachable` was reached in `{function}`, block b{block}"
                )
            }
            InterpError::NoArm {
                function,
                block,
                ctor,
            } => write!(
                out,
                "the `switch` of `{function}`, block b{block}, has no arm for `{ctor}`"
            ),
            InterpError::FactWasWrong {
                function,
                block,
                fact,
            } => write!(
                out,
                "a fact a proof gave is wrong in `{function}`, block b{block}: {fact}"
            ),
            InterpError::NoResult {
                function,
                block,
                what,
            } => write!(
                out,
                "an instruction of `{function}`, block b{block}, has no result: {what}"
            ),
            InterpError::OutOfSteps => write!(out, "the run took more steps than its bound"),
            InterpError::StackOverflow => {
                write!(out, "calls nested deeper than {MOST_FRAMES} frames")
            }
            InterpError::StackFull => write!(out, "the interpreter's stack is full"),
            InterpError::NullInNiche { variant } => write!(
                out,
                "the constructor of `{variant}` that holds an address is made from null"
            ),
            InterpError::Overlap { to, from, size } => write!(
                out,
                "a `memcpy` of {size} bytes from {from:#x} to {to:#x}, which overlap"
            ),
            InterpError::NoThread { handle } => write!(
                out,
                "a `threadjoin` of {handle:#x}, which is no thread left to join"
            ),
            InterpError::NotExposed { number } => write!(
                out,
                "a `fromexposed` of {number:#x}, which is the address of no exposed cell that is there"
            ),
            InterpError::Broken(what) => write!(out, "a broken program: {what}"),
        }
    }
}

impl std::error::Error for InterpError {}

/// Runs the `main` of a program on a target and gives what it printed and the
/// status it ended with. The program is verified first, and the facts a proof
/// gave are trusted.
pub fn run(program: &Program, target: Target, limit: Steps) -> Result<Outcome, InterpError> {
    run_with(program, target, limit, Strict::No)
}

/// Runs the `main` of a program as [`run`] does, and checks the facts a proof
/// gave when `strict` says so.
pub fn run_with(
    program: &Program,
    target: Target,
    limit: Steps,
    strict: Strict,
) -> Result<Outcome, InterpError> {
    run_with_threads(program, target, limit, strict, MOST_THREADS)
}

/// Runs the `main` of a program as [`run_with`] does, with at most `most`
/// threads made and not joined at once. With 0, every `threadcreate` makes
/// nothing, and the program runs the path it has for that.
pub fn run_with_threads(
    program: &Program,
    target: Target,
    limit: Steps,
    strict: Strict,
    most: usize,
) -> Result<Outcome, InterpError> {
    let main = program.main.ok_or(InterpError::NoMain)?;
    let (_, outcome) = run_on(program, target, (main, &[]), (limit, most), strict)?;
    Ok(outcome)
}

/// Runs one function of a program on argument values, and gives the values it
/// returned with what it printed. The program is verified first. When the run
/// calls `exit`, there are no values and the outcome has the status; when the
/// function returns, the status is 0.
pub fn run_function(
    program: &Program,
    target: Target,
    func: FuncId,
    args: &[Value],
    limit: Steps,
    strict: Strict,
) -> Result<(Vec<Value>, Outcome), InterpError> {
    run_on(program, target, (func, args), (limit, MOST_THREADS), strict)
}

/// [`run_function`] with a bound on the threads.
fn run_on(
    program: &Program,
    target: Target,
    (func, args): (FuncId, &[Value]),
    (limit, most): (Steps, usize),
    strict: Strict,
) -> Result<(Vec<Value>, Outcome), InterpError> {
    verify(program).map_err(InterpError::Invalid)?;
    let layouts = Layouts::new(program, target).map_err(InterpError::Layout)?;
    let function = program
        .function(func)
        .ok_or_else(|| broken("the function to run is not in the program"))?;
    let takes: Vec<Ty> = function.params().iter().map(|(_, ty)| *ty).collect();
    let fits = takes.len() == args.len()
        && takes
            .iter()
            .zip(args)
            .all(|(ty, value)| value_fits(program, value, *ty));
    if !fits {
        return Err(InterpError::Arguments {
            function: function.name.clone(),
        });
    }
    let mut machine = Machine::new(program, layouts, limit, strict)?;
    machine.most_threads = most;
    machine.push(func, args.to_vec())?;
    match machine.run()? {
        Ended::Returned(results) => Ok((results, machine.outcome(0))),
        Ended::Exited(status) => Ok((Vec::new(), machine.outcome(status))),
    }
}

/// True when a value is one of a type. The arguments a caller hands in have
/// not been through the verifier, so they are checked here.
fn value_fits(program: &Program, value: &Value, ty: Ty) -> bool {
    match (value, ty) {
        (Value::I64(_), Ty::I64) | (Value::Ptr(_), Ty::Ptr) => true,
        (Value::I8(_), Ty::I8) | (Value::Byte(_), Ty::Byte) => true,
        (Value::I16(_), Ty::I16) | (Value::I32(_), Ty::I32) => true,
        (Value::Code(func), Ty::Code) => program.function(*func).is_some(),
        (
            Value::Variant {
                variant,
                ctor,
                fields,
            },
            Ty::Variant(id),
        ) => {
            let Some(def) = program.variant(id).and_then(|def| def.ctor(*ctor)) else {
                return false;
            };
            *variant == id
                && def.fields.len() == fields.len()
                && def
                    .fields
                    .iter()
                    .zip(fields)
                    .all(|(ty, field)| value_fits(program, field, *ty))
        }
        _ => false,
    }
}

/// One runtime value: what a value of the runtime IR holds while a program
/// runs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Value {
    /// An `i64`, as its 64 bits.
    I64(u64),
    /// An `i32`, as its 32 bits.
    I32(u32),
    /// An `i16`, as its 16 bits.
    I16(u16),
    /// An `i8`, as its 8 bits.
    I8(u8),
    /// An `f32`, as its 32 bits.
    F32(u32),
    /// An `f64`, as its 64 bits.
    F64(u64),
    /// A vector, as the bits of each lane, lane 0 first: one for each lane,
    /// with nothing set above the width.
    Vector(VectorTy, Vec<u64>),
    /// A `byte`, as the 8 bits memory holds for it.
    Byte(u8),
    /// A `ptr`, as its address in the flat memory.
    Ptr(u64),
    /// A `code`: the function it names.
    Code(FuncId),
    /// A value of a variant type.
    Variant {
        /// The variant type.
        variant: VariantId,
        /// The number of its constructor.
        ctor: u32,
        /// The fields of that constructor, in order.
        fields: Vec<Value>,
    },
}

impl Value {
    /// The value of an integer type that has these bits. What is above the
    /// width is dropped.
    pub fn integer(ty: Ty, bits: u64) -> Option<Value> {
        match ty {
            Ty::I64 => Some(Value::I64(bits)),
            Ty::I32 => Some(Value::I32(bits as u32)),
            Ty::I16 => Some(Value::I16(bits as u16)),
            Ty::I8 => Some(Value::I8(bits as u8)),
            Ty::F32 | Ty::F64 | Ty::Vector(_) | Ty::Byte | Ty::Ptr | Ty::Code | Ty::Variant(_) => {
                None
            }
        }
    }

    /// The runtime type the value is of.
    pub fn ty(&self) -> Ty {
        match self {
            Value::I64(_) => Ty::I64,
            Value::I32(_) => Ty::I32,
            Value::I16(_) => Ty::I16,
            Value::I8(_) => Ty::I8,
            Value::F32(_) => Ty::F32,
            Value::F64(_) => Ty::F64,
            Value::Vector(ty, _) => Ty::Vector(*ty),
            Value::Byte(_) => Ty::Byte,
            Value::Ptr(_) => Ty::Ptr,
            Value::Code(_) => Ty::Code,
            Value::Variant { variant, .. } => Ty::Variant(*variant),
        }
    }

    /// The type and the bits of an integer, or `None` for a value that is
    /// no integer.
    pub fn integer_bits(&self) -> Option<(Ty, u64)> {
        match self {
            Value::I64(bits) => Some((Ty::I64, *bits)),
            Value::I32(bits) => Some((Ty::I32, u64::from(*bits))),
            Value::I16(bits) => Some((Ty::I16, u64::from(*bits))),
            Value::I8(bits) => Some((Ty::I8, u64::from(*bits))),
            Value::F32(_)
            | Value::F64(_)
            | Value::Vector(..)
            | Value::Byte(_)
            | Value::Ptr(_)
            | Value::Code(_)
            | Value::Variant { .. } => None,
        }
    }
}

/// What a block of memory is now.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Live,
    Freed,
    Constant,
    /// A cell of static memory: live as long as the program, and not one
    /// `free` may take.
    Static,
    /// A `slot` or an `alloca`: live, and not one `free` may take.
    Stack,
}

#[derive(Clone, Copy, Debug)]
struct Region {
    size: u64,
    kind: Kind,
}

/// The flat memory: its bytes from address 0 on, and the blocks in it by the
/// address they start at.
struct Memory {
    bytes: Vec<u8>,
    blocks: BTreeMap<u64, Region>,
    /// The addresses `expose` gave the number of.
    exposed: BTreeSet<u64>,
}

impl Memory {
    fn new() -> Memory {
        Memory {
            bytes: vec![0; FIRST_ADDRESS as usize],
            blocks: BTreeMap::new(),
            exposed: BTreeSet::new(),
        }
    }

    /// A fresh block of zeroes, or `None` when memory is full. A block of no
    /// byte still takes one, so that each block has an address of its own.
    fn alloc(&mut self, size: u64, kind: Kind) -> Option<u64> {
        self.alloc_aligned(size, BLOCK_ALIGN, kind)
    }

    /// A block at a multiple of `align`, or of what `malloc` gives where
    /// that is more: the stack and static data are at the alignment of
    /// their layout, as the emitter places them.
    fn alloc_aligned(&mut self, size: u64, align: u64, kind: Kind) -> Option<u64> {
        let align = align.max(BLOCK_ALIGN);
        let top = self.bytes.len() as u64;
        let start = top.checked_add(align - 1)? / align * align;
        let end = start.checked_add(size.max(1))?;
        if end > MEMORY_LIMIT {
            return None;
        }
        self.bytes.resize(usize::try_from(end).ok()?, 0);
        self.blocks.insert(start, Region { size, kind });
        Some(start)
    }

    fn free(&mut self, address: u64) -> Result<(), InterpError> {
        if address == 0 {
            // `free(NULL)` does nothing, in C as here.
            return Ok(());
        }
        match self.blocks.get_mut(&address) {
            Some(region) if region.kind == Kind::Live => {
                region.kind = Kind::Freed;
                Ok(())
            }
            Some(region) if region.kind == Kind::Freed => Err(InterpError::DoubleFree { address }),
            _ => Err(InterpError::InvalidFree { address }),
        }
    }

    /// The bytes of `size` at `address`, when they are all inside one block
    /// that may be touched this way.
    fn range(
        &self,
        address: u64,
        size: u64,
        write: bool,
    ) -> Result<std::ops::Range<usize>, InterpError> {
        if address < FIRST_ADDRESS {
            return Err(InterpError::Null { address });
        }
        let outside = InterpError::OutOfBounds { address, size };
        let Some((&start, region)) = self.blocks.range(..=address).next_back() else {
            return Err(outside);
        };
        match region.kind {
            Kind::Freed => return Err(InterpError::UseAfterFree { address }),
            Kind::Constant if write => return Err(InterpError::ReadOnly { address }),
            Kind::Live | Kind::Constant | Kind::Static | Kind::Stack => {}
        }
        let end = address.checked_add(size).ok_or(outside.clone())?;
        let block_end = start.checked_add(region.size).ok_or(outside.clone())?;
        if end > block_end {
            return Err(outside);
        }
        let low = usize::try_from(address).map_err(|_| outside.clone())?;
        let high = usize::try_from(end).map_err(|_| outside)?;
        Ok(low..high)
    }

    fn read(&self, address: u64, size: u64) -> Result<&[u8], InterpError> {
        let range = self.range(address, size, false)?;
        self.bytes
            .get(range)
            .ok_or_else(|| InterpError::Broken("a block lies past the bytes".to_string()))
    }

    fn write(&mut self, address: u64, bytes: &[u8]) -> Result<(), InterpError> {
        let range = self.range(address, bytes.len() as u64, true)?;
        let place = self
            .bytes
            .get_mut(range)
            .ok_or_else(|| InterpError::Broken("a block lies past the bytes".to_string()))?;
        place.copy_from_slice(bytes);
        Ok(())
    }

    fn read_word(&self, address: u64) -> Result<u64, InterpError> {
        let bytes = self.read(address, 8)?;
        let mut word = [0u8; 8];
        word.copy_from_slice(bytes);
        Ok(u64::from_le_bytes(word))
    }

    fn read_byte(&self, address: u64) -> Result<u8, InterpError> {
        Ok(self.read(address, 1)?.first().copied().unwrap_or(0))
    }

    fn write_word(&mut self, address: u64, word: u64) -> Result<(), InterpError> {
        self.write(address, &word.to_le_bytes())
    }

    /// The address a number names, when it is the number of an exposed
    /// address whose block is still there.
    fn exposed_at(&self, number: u64) -> Result<u64, InterpError> {
        let gone = InterpError::NotExposed { number };
        if !self.exposed.contains(&number) {
            return Err(gone);
        }
        match self.blocks.range(..=number).next_back() {
            Some((_, region)) if region.kind != Kind::Freed => Ok(number),
            _ => Err(gone),
        }
    }

    /// Ends a block of the stack. Nothing may touch it after.
    fn pop(&mut self, address: u64) {
        if let Some(region) = self.blocks.get_mut(&address)
            && region.kind == Kind::Stack
        {
            region.kind = Kind::Freed;
        }
    }

    /// `realloc`: a null address is `malloc`; otherwise the block has to be
    /// live and start at the address. The new block is always fresh, holds
    /// the bytes both sizes share, and the old one dies with it. When memory
    /// is full the answer is null and the old block stays as it was, as C
    /// says.
    fn realloc(&mut self, address: u64, size: u64) -> Result<u64, InterpError> {
        if address == 0 {
            return Ok(self.alloc(size, Kind::Live).unwrap_or(0));
        }
        let old = match self.blocks.get(&address) {
            Some(region) if region.kind == Kind::Live => region.size,
            Some(region) if region.kind == Kind::Freed => {
                return Err(InterpError::DoubleFree { address });
            }
            _ => return Err(InterpError::InvalidFree { address }),
        };
        if size == 0 {
            return Err(InterpError::ReallocToZero { address });
        }
        let Some(fresh) = self.alloc(size, Kind::Live) else {
            return Ok(0);
        };
        self.copy(fresh, address, old.min(size))?;
        self.free(address)?;
        Ok(fresh)
    }

    /// `memmove`: both ranges are checked, and they may overlap.
    fn copy(&mut self, to: u64, from: u64, size: u64) -> Result<(), InterpError> {
        if size == 0 {
            return Ok(());
        }
        let source = self.range(from, size, false)?;
        let target = self.range(to, size, true)?;
        if source.end > self.bytes.len() || target.end > self.bytes.len() {
            return Err(InterpError::Broken(
                "a block lies past the bytes".to_string(),
            ));
        }
        self.bytes.copy_within(source, target.start);
        Ok(())
    }
}

/// Puts every constant of static data in memory and gives the address of
/// each, by its id. Every block is taken first, since a constant may hold
/// the address of one declared after it.
fn place_data(
    program: &Program,
    layouts: &Layouts,
    memory: &mut Memory,
    (strings, declared): (&[u64], &[u64]),
) -> Result<Vec<u64>, InterpError> {
    let mut data = Vec::with_capacity(program.data.len());
    for def in &program.data {
        let whole = layouts
            .of_lay(&def.lay)
            .ok_or_else(|| broken("a constant of nothing the program has"))?;
        let kind = if def.cell {
            Kind::Static
        } else {
            Kind::Constant
        };
        let address = memory
            .alloc_aligned(whole.size, whole.align, kind)
            .ok_or_else(|| InterpError::Broken("the constants fill memory".to_string()))?;
        data.push(address);
    }
    for (def, &address) in program.data.iter().zip(&data) {
        let scalars = layouts
            .data_scalars(program, def)
            .ok_or_else(|| broken("a constant whose values are not its layout's"))?;
        for (offset, scalar) in scalars {
            let word = match &scalar {
                // A vector is its lanes side by side, lane 0 at the lowest
                // address, each its bytes from the lowest (`lang.md` 5).
                Scalar::Vector(ty, lanes) => {
                    let width = (ty.lane_bits() / 8) as usize;
                    let bytes: Vec<u8> = lanes
                        .iter()
                        .flat_map(|lane| lane.to_le_bytes().into_iter().take(width))
                        .collect();
                    let range = memory.range(address.wrapping_add(offset), ty.size(), false)?;
                    match memory.bytes.get_mut(range) {
                        Some(place) if place.len() == bytes.len() => place.copy_from_slice(&bytes),
                        _ => return Err(broken("a vector constant of the wrong count of lanes")),
                    }
                    continue;
                }
                Scalar::Word(word) | Scalar::Int(_, word) => *word,
                Scalar::Null => 0,
                Scalar::String(id) => strings
                    .get(id.index() as usize)
                    .copied()
                    .ok_or_else(|| broken("no string has this id"))?,
                Scalar::Data(id) => data
                    .get(id.index() as usize)
                    .copied()
                    .ok_or_else(|| broken("no constant has this id"))?,
                Scalar::Code(func) => u64::from(func.index()) + 1,
                Scalar::DataAt(id, by) => data
                    .get(id.index() as usize)
                    .map(|start| start.wrapping_add(*by))
                    .ok_or_else(|| broken("no constant has this id"))?,
                Scalar::Declared(id) => declared
                    .get(id.index() as usize)
                    .copied()
                    .ok_or_else(|| broken("no declared value has this id"))?,
                Scalar::DeclaredAt(id, by) => declared
                    .get(id.index() as usize)
                    .map(|start| start.wrapping_add(*by))
                    .ok_or_else(|| broken("no declared value has this id"))?,
            };
            let size = layouts
                .of_ty(scalar.ty())
                .ok_or_else(|| broken("a constant holds a scalar with no size"))?
                .size
                .min(8);
            // The bytes are what the block holds before the program runs,
            // so they are put there and not stored.
            let range = memory.range(address.wrapping_add(offset), size, false)?;
            let bytes = word.to_le_bytes();
            if let (Some(place), Some(low)) =
                (memory.bytes.get_mut(range), bytes.get(..size as usize))
            {
                place.copy_from_slice(low);
            }
        }
    }
    Ok(data)
}

/// One call that has not returned. Its values are the slots from `base` on in
/// the value stack, one for each value its function defines.
#[derive(Clone, Copy, Debug)]
struct Frame {
    func: FuncId,
    block: BlockId,
    /// The instruction to run next in `block`. Once it is past the last, the
    /// end of the block runs.
    inst: usize,
    base: usize,
}

/// How the function a run started with ended.
enum Ended {
    /// It returned these values.
    Returned(Vec<Value>),
    /// `exit` was called with this status.
    Exited(i32),
}

/// What one instruction asks of the loop.
enum Flow {
    /// Go on with the next instruction.
    Next,
    /// Push a frame for a call.
    Call(FuncId, Vec<Value>),
    /// The program ends with this status.
    Exit(i32),
}

/// The C functions the interpreter runs itself.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Known {
    Malloc,
    Realloc,
    Free,
    Memmove,
    Memcpy,
    Memset,
    Puts,
    Putchar,
    Exit,
}

/// What one parameter of a known C function is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Param {
    /// `size_t`: an `i64` leaf.
    Word,
    /// A pointer: a `ptr` leaf.
    Address,
    /// C's `int`: `int`, or an `i64` leaf that the callee reads the low half of.
    Int,
}

impl Known {
    fn of(name: &str) -> Option<Known> {
        Some(match name {
            "malloc" => Known::Malloc,
            "realloc" => Known::Realloc,
            "free" => Known::Free,
            "memmove" => Known::Memmove,
            "memcpy" => Known::Memcpy,
            "memset" => Known::Memset,
            "puts" => Known::Puts,
            "putchar" => Known::Putchar,
            "exit" => Known::Exit,
            _ => return None,
        })
    }

    /// The parameters, and the one C type the result may be declared as. A
    /// result may always be left out, since C lets a caller drop it.
    fn signature(self) -> (&'static [Param], Option<CType>) {
        match self {
            Known::Malloc => (&[Param::Word], Some(CType::Leaf(Ty::Ptr))),
            Known::Realloc => (&[Param::Address, Param::Word], Some(CType::Leaf(Ty::Ptr))),
            Known::Free => (&[Param::Address], None),
            Known::Memmove | Known::Memcpy => (
                &[Param::Address, Param::Address, Param::Word],
                Some(CType::Leaf(Ty::Ptr)),
            ),
            Known::Memset => (
                &[Param::Address, Param::Int, Param::Word],
                Some(CType::Leaf(Ty::Ptr)),
            ),
            Known::Puts => (&[Param::Address], Some(CType::Int)),
            Known::Putchar => (&[Param::Int], Some(CType::Int)),
            Known::Exit => (&[Param::Int], None),
        }
    }
}

/// The whole state of a run.
struct Machine<'a> {
    program: &'a Program,
    layouts: Layouts,
    memory: Memory,
    output: Vec<u8>,
    /// The address of each string constant, by its id.
    strings: Vec<u64>,
    /// The address of each constant of static data, by its id.
    data: Vec<u64>,
    /// The address of each declared value, by its id.
    declared: Vec<u64>,
    /// How many value slots each function needs, by its id.
    slots: Vec<usize>,
    frames: Vec<Frame>,
    /// The blocks of the stack each frame holds, by the block and the number
    /// of the op that made each. One entry for each frame.
    stack: Vec<BTreeMap<(u32, usize), u64>>,
    values: Vec<Option<Value>>,
    /// How many threads were made. The handle of a thread is its number,
    /// from 1 on.
    threads: u64,
    /// The handles of the threads that ended and were not joined yet.
    ended: Vec<u64>,
    /// How many of those may stand at once.
    most_threads: usize,
    steps: u64,
    limit: u64,
    strict: Strict,
}

impl<'a> Machine<'a> {
    fn new(
        program: &'a Program,
        layouts: Layouts,
        limit: Steps,
        strict: Strict,
    ) -> Result<Self, InterpError> {
        let mut memory = Memory::new();
        let mut strings = Vec::with_capacity(program.strings.len());
        for bytes in &program.strings {
            let size = bytes.len() as u64 + 1;
            let address = memory
                .alloc(size, Kind::Constant)
                .ok_or_else(|| InterpError::Broken("the strings fill memory".to_string()))?;
            let range = memory.range(address, bytes.len() as u64, false)?;
            if let Some(place) = memory.bytes.get_mut(range) {
                place.copy_from_slice(bytes);
            }
            strings.push(address);
        }
        // No linker places a declared value here: each is a place of its
        // own that holds zeros when the program starts.
        let mut declared = Vec::with_capacity(program.declared.len());
        for found in &program.declared {
            let whole = layouts.of_lay(&found.lay).ok_or_else(|| {
                InterpError::Broken("a declared value of no layout the program has".to_string())
            })?;
            let size = whole.size;
            let address = memory
                .alloc_aligned(size.max(1), whole.align, Kind::Live)
                .ok_or_else(|| {
                    InterpError::Broken("the declared values fill memory".to_string())
                })?;
            declared.push(address);
        }
        // A constant may hold the address of a declared value, so those
        // are placed first.
        let data = place_data(program, &layouts, &mut memory, (&strings, &declared))?;
        let slots = program.functions.iter().map(slot_count).collect();
        Ok(Machine {
            program,
            layouts,
            memory,
            output: Vec::new(),
            strings,
            data,
            declared,
            slots,
            frames: Vec::new(),
            stack: Vec::new(),
            values: Vec::new(),
            threads: 0,
            ended: Vec::new(),
            most_threads: MOST_THREADS,
            steps: 0,
            limit: limit.0,
            strict,
        })
    }

    /// Runs until the first function returns or `exit` is called.
    fn run(&mut self) -> Result<Ended, InterpError> {
        loop {
            let frame = self.top()?;
            let program = self.program;
            let function = self.function(frame.func)?;
            let block = function
                .block(frame.block)
                .ok_or_else(|| broken("a frame is in a block its function does not have"))?;
            self.tick()?;
            if let Some(inst) = block.insts.get(frame.inst) {
                if let Some(top) = self.frames.last_mut() {
                    top.inst += 1;
                }
                match self.exec(frame, inst)? {
                    Flow::Next => {}
                    Flow::Call(callee, args) => self.push(callee, args)?,
                    Flow::Exit(status) => return Ok(Ended::Exited(status)),
                }
                continue;
            }
            match &block.end {
                End::Jump { to, args } => {
                    let args = self.gets(frame.base, args)?;
                    self.enter(*to, args)?;
                }
                End::Switch { on, arms } => {
                    let Value::Variant { ctor, fields, .. } = self.get(frame.base, *on)?.clone()
                    else {
                        return Err(broken("a `switch` is on a value that is not a variant"));
                    };
                    let Some(&(_, to)) = arms.iter().find(|(arm, _)| *arm == ctor) else {
                        let name = match self.value_ty(function, *on) {
                            Some(Ty::Variant(id)) => program
                                .variant(id)
                                .and_then(|def| def.ctor(ctor))
                                .map(|def| def.name.clone()),
                            _ => None,
                        };
                        return Err(InterpError::NoArm {
                            function: function.name.clone(),
                            block: frame.block.index(),
                            ctor: name.unwrap_or_else(|| ctor.to_string()),
                        });
                    };
                    self.enter(to, fields)?;
                }
                End::Return(results) => {
                    let results = self.gets(frame.base, results)?;
                    self.pop_stack();
                    self.frames.pop();
                    self.values.truncate(frame.base);
                    let Some(caller) = self.frames.last().copied() else {
                        return Ok(Ended::Returned(results));
                    };
                    let call = self.caller_inst(caller)?;
                    // The entry of a thread gives nothing back: what the
                    // instruction that made the thread gives is 0, since it
                    // was made.
                    let results = match call.op {
                        Op::ThreadCreate { .. } => vec![Value::I64(0)],
                        _ => results,
                    };
                    self.put_all(caller.base, &call.results, results)?;
                }
                End::TailCall { func, args } => {
                    let args = self.gets(frame.base, args)?;
                    self.pop_stack();
                    self.frames.pop();
                    self.values.truncate(frame.base);
                    self.push(*func, args)?;
                }
                End::Unreachable if self.strict == Strict::Yes => {
                    return Err(InterpError::FactWasWrong {
                        function: function.name.clone(),
                        block: frame.block.index(),
                        fact: "`unreachable` was reached".to_string(),
                    });
                }
                End::Unreachable => {
                    return Err(InterpError::Unreachable {
                        function: function.name.clone(),
                        block: frame.block.index(),
                    });
                }
            }
        }
    }

    /// Ends every block of the stack the frame on top holds.
    fn pop_stack(&mut self) {
        if let Some(held) = self.stack.pop() {
            for address in held.values() {
                self.memory.pop(*address);
            }
        }
    }

    /// The block of the stack an op of the frame on top makes: the one it made
    /// already when `again` keeps it, and a fresh one of `size` bytes
    /// otherwise, which ends the one it made before.
    fn stack_block(
        &mut self,
        frame: Frame,
        (size, align): (u64, u64),
        again: bool,
    ) -> Result<u64, InterpError> {
        let key = (frame.block.index(), frame.inst);
        let held = self
            .stack
            .last_mut()
            .ok_or_else(|| broken("a frame has no stack"))?;
        if let Some(&address) = held.get(&key) {
            if again {
                return Ok(address);
            }
            self.memory.pop(address);
        }
        let address = self
            .memory
            .alloc_aligned(size, align, Kind::Stack)
            .ok_or(InterpError::StackFull)?;
        if let Some(held) = self.stack.last_mut() {
            held.insert(key, address);
        }
        Ok(address)
    }

    fn outcome(&mut self, status: i32) -> Outcome {
        Outcome {
            output: std::mem::take(&mut self.output),
            exit: status,
        }
    }

    fn tick(&mut self) -> Result<(), InterpError> {
        if self.steps >= self.limit {
            return Err(InterpError::OutOfSteps);
        }
        self.steps += 1;
        Ok(())
    }

    fn top(&self) -> Result<Frame, InterpError> {
        self.frames
            .last()
            .copied()
            .ok_or_else(|| broken("the run has no frame"))
    }

    fn function(&self, func: FuncId) -> Result<&'a Function, InterpError> {
        self.program
            .function(func)
            .ok_or_else(|| broken("a call names no function"))
    }

    /// The call a frame is waiting on: the instruction before the one it runs
    /// next.
    fn caller_inst(&self, frame: Frame) -> Result<&'a Inst, InterpError> {
        let function = self.function(frame.func)?;
        frame
            .inst
            .checked_sub(1)
            .and_then(|at| function.block(frame.block)?.insts.get(at))
            .ok_or_else(|| broken("a return has no call to go back to"))
    }

    /// Starts a call: a new frame at the entry of `func`, its parameters bound
    /// to `args`.
    fn push(&mut self, func: FuncId, args: Vec<Value>) -> Result<(), InterpError> {
        if self.frames.len() >= MOST_FRAMES {
            return Err(InterpError::StackOverflow);
        }
        let count = self
            .slots
            .get(func.index() as usize)
            .copied()
            .ok_or_else(|| broken("a call names no function"))?;
        let base = self.values.len();
        self.values.resize(base + count, None);
        self.stack.push(BTreeMap::new());
        self.frames.push(Frame {
            func,
            block: BlockId::new(0),
            inst: 0,
            base,
        });
        if self.strict == Strict::Yes {
            let function = self.function(func)?;
            for (index, (fact, arg)) in function.facts.params.iter().zip(&args).enumerate() {
                let ones = match arg {
                    Value::I64(bits) => bits.count_ones(),
                    Value::I32(bits) => bits.count_ones(),
                    Value::I16(bits) => bits.count_ones(),
                    Value::I8(bits) => bits.count_ones(),
                    _ => 1,
                };
                if fact.power_of_two && ones != 1 {
                    let frame = self.top()?;
                    let fact =
                        format!("parameter {index} is said to be a power of two and is {arg:?}");
                    return Err(self.wrong(frame, fact));
                }
            }
        }
        self.enter(BlockId::new(0), args)
    }

    /// Goes to a block of the frame on top, its parameters bound to `args`.
    fn enter(&mut self, to: BlockId, args: Vec<Value>) -> Result<(), InterpError> {
        let frame = self.top()?;
        let function = self.function(frame.func)?;
        let block = function
            .block(to)
            .ok_or_else(|| broken("a jump to a block the function does not have"))?;
        if block.params.len() != args.len() {
            return Err(broken("a block is given the wrong number of values"));
        }
        for (&(id, _), value) in block.params.iter().zip(args) {
            self.put(frame.base, id, value)?;
        }
        if let Some(top) = self.frames.last_mut() {
            top.block = to;
            top.inst = 0;
        }
        Ok(())
    }

    fn get(&self, base: usize, id: ValueId) -> Result<&Value, InterpError> {
        self.values
            .get(base + id.index() as usize)
            .and_then(Option::as_ref)
            .ok_or_else(|| broken("a value is read before it is defined"))
    }

    fn gets(&self, base: usize, ids: &[ValueId]) -> Result<Vec<Value>, InterpError> {
        ids.iter().map(|id| self.get(base, *id).cloned()).collect()
    }

    fn put(&mut self, base: usize, id: ValueId, value: Value) -> Result<(), InterpError> {
        let slot = self
            .values
            .get_mut(base + id.index() as usize)
            .ok_or_else(|| broken("a value outside its frame"))?;
        *slot = Some(value);
        Ok(())
    }

    fn put_all(
        &mut self,
        base: usize,
        ids: &[ValueId],
        values: Vec<Value>,
    ) -> Result<(), InterpError> {
        if ids.len() != values.len() {
            return Err(broken("an instruction gives the wrong number of values"));
        }
        for (id, value) in ids.iter().zip(values) {
            self.put(base, *id, value)?;
        }
        Ok(())
    }

    fn word(&self, base: usize, id: ValueId) -> Result<u64, InterpError> {
        match self.get(base, id)? {
            Value::I64(word) => Ok(*word),
            _ => Err(broken("an `i64` was expected")),
        }
    }

    /// The bits of an integer of the type an instruction names.
    fn integer(&self, base: usize, id: ValueId, ty: Ty) -> Result<u64, InterpError> {
        match self.get(base, id)?.integer_bits() {
            Some((found, bits)) if found == ty => Ok(bits),
            _ => Err(broken("an integer of another type was expected")),
        }
    }

    /// The bits of a value of an integer type or of a float type.
    fn bits(&self, base: usize, id: ValueId, ty: Ty) -> Result<u64, InterpError> {
        match (self.get(base, id)?, ty) {
            (Value::F32(bits), Ty::F32) => Ok(u64::from(*bits)),
            (Value::F64(bits), Ty::F64) => Ok(*bits),
            (_, ty) if ty.is_integer() => self.integer(base, id, ty),
            _ => Err(broken("a float of another type was expected")),
        }
    }

    /// The value of an integer type or of a float type of these bits.
    fn of_bits(ty: Ty, bits: u64) -> Result<Value, InterpError> {
        match ty {
            Ty::F32 => Ok(Value::F32(bits as u32)),
            Ty::F64 => Ok(Value::F64(bits)),
            _ => Self::made(ty, bits),
        }
    }

    /// The lanes of a vector of the type an instruction names.
    fn lanes(&self, base: usize, id: ValueId, ty: VectorTy) -> Result<&[u64], InterpError> {
        match self.get(base, id)? {
            Value::Vector(found, lanes) if *found == ty => Ok(lanes),
            _ => Err(broken("a vector of another type was expected")),
        }
    }

    /// The vector of a type an instruction gives, of these lanes.
    fn vector(ty: VectorTy, lanes: Vec<u64>) -> Result<Value, InterpError> {
        if lanes.len() != ty.count() as usize {
            return Err(broken("a vector of the wrong count of lanes"));
        }
        let mask = int::mask(ty.lane());
        Ok(Value::Vector(
            ty,
            lanes.into_iter().map(|lane| lane & mask).collect(),
        ))
    }

    /// The lane of a vector an `i64` names, or why there is none: past the
    /// last lane, LLVM gives poison.
    fn lane_index(
        &self,
        frame: Frame,
        id: ValueId,
        ty: VectorTy,
        what: &str,
    ) -> Result<usize, InterpError> {
        let index = self.word(frame.base, id)?;
        match usize::try_from(index) {
            Ok(at) if index < u64::from(ty.count()) => Ok(at),
            _ => Err(self.no_result(frame, format!("`{what}` of lane {index} of {}", ty.text()))),
        }
    }

    /// The value of an integer type an instruction gives.
    fn made(ty: Ty, bits: u64) -> Result<Value, InterpError> {
        Value::integer(ty, bits)
            .ok_or_else(|| broken("an instruction on a type that is no integer"))
    }

    /// The error of an instruction on integers that has no result where the
    /// frame is.
    fn no_result(&self, frame: Frame, what: String) -> InterpError {
        match self.function(frame.func) {
            Ok(function) => InterpError::NoResult {
                function: function.name.clone(),
                block: frame.block.index(),
                what,
            },
            Err(error) => error,
        }
    }

    fn address(&self, base: usize, id: ValueId) -> Result<u64, InterpError> {
        match self.get(base, id)? {
            Value::Ptr(address) => Ok(*address),
            _ => Err(broken("a `ptr` was expected")),
        }
    }

    /// The type of a value of a function, read from where it is defined.
    fn value_ty(&self, function: &Function, id: ValueId) -> Option<Ty> {
        self.program.value_types(function).get(&id.index()).copied()
    }

    /// Runs one instruction of the frame on top.
    fn exec(&mut self, frame: Frame, inst: &'a Inst) -> Result<Flow, InterpError> {
        let base = frame.base;
        let decision = |dec: VariantId, holds: bool| Value::Variant {
            variant: dec,
            ctor: if holds { 0 } else { 1 },
            fields: Vec::new(),
        };
        let option = |option: VariantId, ty: Ty, found: Option<u64>| {
            let fields = match found {
                Some(bits) => vec![Self::made(ty, bits)?],
                None => Vec::new(),
            };
            Ok::<Value, InterpError>(Value::Variant {
                variant: option,
                ctor: if fields.is_empty() { 1 } else { 0 },
                fields,
            })
        };
        let value = match &inst.op {
            Op::ConstI64(word) => Value::I64(*word),
            Op::Const { ty, bits } => Self::made(*ty, *bits)?,
            Op::ConstVector { ty, lanes } => Self::vector(*ty, lanes.clone())?,
            Op::Int { op, ty, a, b } => {
                let (x, y) = (self.integer(base, *a, *ty)?, self.integer(base, *b, *ty)?);
                if self.strict == Strict::Yes && int::wraps(*op, *ty, x, y) {
                    let fact = format!("`int {}` of {x} and {y} wraps", op.text());
                    return Err(self.wrong(frame, fact));
                }
                match int::int_op(*op, *ty, x, y) {
                    Ok(bits) => Self::made(*ty, bits)?,
                    Err(why) => {
                        let what = format!("`int {}` of {x} and {y} is {why}", op.text());
                        return Err(self.no_result(frame, what));
                    }
                }
            }
            Op::IntUnary { op, ty, a } => {
                let x = self.integer(base, *a, *ty)?;
                Self::made(*ty, int::unary(*op, *ty, x))?
            }
            Op::IntWide {
                op,
                ty,
                a,
                b,
                carry,
            } => {
                let (x, y) = (self.integer(base, *a, *ty)?, self.integer(base, *b, *ty)?);
                let c = match carry {
                    Some(carry) => self.integer(base, *carry, *ty)?,
                    None => 0,
                };
                match int::wide(*op, *ty, x, y, c) {
                    Ok((low, high)) => {
                        let values = vec![Self::made(*ty, low)?, Self::made(*ty, high)?];
                        return self.results(base, inst, values);
                    }
                    Err(why) => {
                        let what = format!("`wide {}` of {x}, {y} and {c} is {why}", op.text());
                        return Err(self.no_result(frame, what));
                    }
                }
            }
            Op::IntChecked {
                op,
                signed,
                ty,
                a,
                b,
                option: variant,
            } => {
                let (x, y) = (self.integer(base, *a, *ty)?, self.integer(base, *b, *ty)?);
                option(*variant, *ty, int::checked(*op, *signed, *ty, x, y))?
            }
            Op::IntCompare { op, ty, a, b, dec } => {
                let (x, y) = (self.integer(base, *a, *ty)?, self.integer(base, *b, *ty)?);
                decision(*dec, int::compare(*op, *ty, x, y))
            }
            Op::Convert {
                from,
                signed,
                to,
                a,
            } => {
                let x = self.integer(base, *a, *from)?;
                Self::made(*to, int::convert(*from, *signed, *to, x))?
            }
            Op::ConvertChecked {
                from,
                from_signed,
                to,
                to_signed,
                a,
                option: variant,
            } => {
                let x = self.integer(base, *a, *from)?;
                let found = int::convert_checked(*from, *from_signed, *to, *to_signed, x);
                option(*variant, *to, found)?
            }
            Op::Bitcast { from, to, a } => {
                let bits = self.bits(base, *a, *from)?;
                Self::of_bits(*to, bits)?
            }
            Op::FloatSign { op, ty, a, b } => {
                let x = self.bits(base, *a, *ty)?;
                let y = match b {
                    Some(b) => self.bits(base, *b, *ty)?,
                    None => 0,
                };
                Self::of_bits(*ty, float::sign(*op, *ty, x, y))?
            }
            Op::FloatArith { op, ty, a, b, c } => {
                let mut operands = vec![self.bits(base, *a, *ty)?];
                for more in [b, c].into_iter().flatten() {
                    operands.push(self.bits(base, *more, *ty)?);
                }
                Self::of_bits(*ty, float::arith(*op, *ty, &operands))?
            }
            Op::FloatTest { test, ty, a, dec } => {
                let x = self.bits(base, *a, *ty)?;
                decision(*dec, float::test(*test, *ty, x))
            }
            Op::FloatCompare { op, ty, a, b, dec } => {
                let (x, y) = (self.bits(base, *a, *ty)?, self.bits(base, *b, *ty)?);
                decision(*dec, float::compare(*op, *ty, x, y))
            }
            Op::FloatToInt {
                from,
                to,
                signed,
                a,
            } => {
                let x = self.bits(base, *a, *from)?;
                Self::made(*to, float::to_int(*from, *to, *signed, x))?
            }
            Op::IntToFloat {
                from,
                signed,
                to,
                a,
            } => {
                let x = self.integer(base, *a, *from)?;
                Self::of_bits(*to, float::to_float(*from, *signed, *to, x))?
            }
            Op::FloatConvert { from, to, a } => {
                let x = self.bits(base, *a, *from)?;
                Self::of_bits(*to, float::convert(*from, *to, x))?
            }
            Op::Splat { ty, a } => {
                let x = self.integer(base, *a, ty.lane())?;
                Self::vector(*ty, vec![x; ty.count() as usize])?
            }
            Op::Extract { ty, v, index } => {
                let at = self.lane_index(frame, *index, *ty, "extract")?;
                let lanes = self.lanes(base, *v, *ty)?;
                let x = lanes
                    .get(at)
                    .copied()
                    .ok_or_else(|| broken("a lane past the count"))?;
                Self::made(ty.lane(), x)?
            }
            Op::Insert { ty, v, index, a } => {
                let at = self.lane_index(frame, *index, *ty, "insert")?;
                let x = self.integer(base, *a, ty.lane())?;
                let mut lanes = self.lanes(base, *v, *ty)?.to_vec();
                let lane = lanes
                    .get_mut(at)
                    .ok_or_else(|| broken("a lane past the count"))?;
                *lane = x;
                Self::vector(*ty, lanes)?
            }
            Op::VectorInt { op, ty, a, b } => {
                let (x, y) = (self.lanes(base, *a, *ty)?, self.lanes(base, *b, *ty)?);
                match vector::int_op(*op, *ty, x, y) {
                    Ok(lanes) => Self::vector(*ty, lanes)?,
                    Err(why) => {
                        let what = format!("`int {}` of {x:?} and {y:?} is {why}", op.text());
                        return Err(self.no_result(frame, what));
                    }
                }
            }
            Op::VectorUnary { op, ty, a } => {
                let x = self.lanes(base, *a, *ty)?;
                Self::vector(*ty, vector::unary(*op, *ty, x))?
            }
            Op::VectorCompare { op, ty, a, b } => {
                let (x, y) = (self.lanes(base, *a, *ty)?, self.lanes(base, *b, *ty)?);
                Self::vector(*ty, vector::compare(*op, *ty, x, y))?
            }
            Op::VectorSelect { ty, mask, a, b } => {
                let m = self.lanes(base, *mask, *ty)?;
                let (x, y) = (self.lanes(base, *a, *ty)?, self.lanes(base, *b, *ty)?);
                Self::vector(*ty, vector::select(*ty, m, x, y))?
            }
            Op::VectorReduce { op, ty, a } => {
                let x = self.lanes(base, *a, *ty)?;
                Self::made(ty.lane(), vector::reduce(*op, *ty, x))?
            }
            Op::Shuffle {
                ty,
                out,
                a,
                b,
                mask,
            } => {
                let (x, y) = (self.lanes(base, *a, *ty)?, self.lanes(base, *b, *ty)?);
                let lanes = vector::shuffle(mask, x, y)
                    .ok_or_else(|| broken("a shuffle index past the lanes"))?;
                Self::vector(*out, lanes)?
            }
            Op::ConstNull => Value::Ptr(0),
            Op::ConstString(id) => Value::Ptr(
                self.strings
                    .get(id.index() as usize)
                    .copied()
                    .ok_or_else(|| broken("no string has this id"))?,
            ),
            Op::ConstData(id) => Value::Ptr(
                self.data
                    .get(id.index() as usize)
                    .copied()
                    .ok_or_else(|| broken("no constant has this id"))?,
            ),
            Op::ConstDeclared(id) => Value::Ptr(
                self.declared
                    .get(id.index() as usize)
                    .copied()
                    .ok_or_else(|| broken("no declared value has this id"))?,
            ),
            Op::ConstCode(func) => {
                self.function(*func)?;
                Value::Code(*func)
            }
            Op::SizeOf(lay) => Value::I64(
                self.layouts
                    .of_lay(lay)
                    .ok_or_else(|| broken("`sizeof` of nothing the program has"))?
                    .size,
            ),
            Op::Equal { a, b, dec } | Op::Unequal { a, b, dec } => {
                let same = match (self.get(base, *a)?, self.get(base, *b)?) {
                    (Value::Ptr(x), Value::Ptr(y)) => x == y,
                    _ => return Err(broken("`equal` of two values that are no addresses")),
                };
                decision(*dec, same == matches!(inst.op, Op::Equal { .. }))
            }
            Op::Make {
                variant,
                ctor,
                fields,
            } => {
                let fields = self.gets(base, fields)?;
                // A niche reads null as its empty constructor, so the other
                // one may never hold it.
                let def = self
                    .program
                    .variant(*variant)
                    .ok_or_else(|| broken("a `make` of a variant the program lacks"))?;
                if def.niche() == Some(*ctor) && fields.first() == Some(&Value::Ptr(0)) {
                    return Err(InterpError::NullInNiche {
                        variant: def.name.clone(),
                    });
                }
                Value::Variant {
                    variant: *variant,
                    ctor: *ctor,
                    fields,
                }
            }
            Op::Slot(lay) => {
                let whole = self
                    .layouts
                    .of_lay(lay)
                    .ok_or_else(|| broken("a `slot` of nothing the program has"))?;
                Value::Ptr(self.stack_block(frame, (whole.size, whole.align), true)?)
            }
            Op::Alloca { of, count } => {
                let whole = self
                    .layouts
                    .of_lay(of)
                    .ok_or_else(|| broken("an `alloca` of nothing the program has"))?;
                let bytes = whole
                    .size
                    .checked_mul(self.word(base, *count)?)
                    .ok_or(InterpError::StackFull)?;
                Value::Ptr(self.stack_block(frame, (bytes, whole.align), false)?)
            }
            Op::FieldAddr {
                base: at,
                of,
                field,
            } => {
                let offset = self
                    .layouts
                    .of_struct(*of)
                    .and_then(|layout| layout.offset(*field))
                    .ok_or_else(|| broken("`fieldaddr` of a field no struct has"))?;
                Value::Ptr(self.address(base, *at)?.wrapping_add(offset))
            }
            Op::ElemAddr {
                base: at,
                of,
                index,
                in_bounds,
            } => {
                let size = self
                    .layouts
                    .of_lay(of)
                    .ok_or_else(|| broken("`elemaddr` of nothing the program has"))?
                    .size;
                let index = self.word(base, *index)?;
                let start = self.address(base, *at)?;
                if *in_bounds && self.strict == Strict::Yes && !self.stays(start, index, size) {
                    return Err(self.wrong(
                        frame,
                        format!("`elemaddr inbounds` of {start:#x} at {index} leaves its block"),
                    ));
                }
                Value::Ptr(start.wrapping_add(index.wrapping_mul(size)))
            }
            Op::Load {
                from,
                ty,
                unaligned,
                ..
            } => {
                let address = self.address(base, *from)?;
                self.aligned(frame, "load", address, *ty, *unaligned)?;
                self.load(address, *ty)?
            }
            Op::Store {
                to,
                value,
                unaligned,
                ..
            } => {
                let address = self.address(base, *to)?;
                let value = self.get(base, *value)?.clone();
                self.aligned(frame, "store", address, value.ty(), *unaligned)?;
                self.store(address, &value)?;
                return self.results(base, inst, Vec::new());
            }
            Op::AtomicLoad { from, .. } => {
                let address = self.address(base, *from)?;
                Value::I64(self.memory.read_word(address)?)
            }
            Op::AtomicStore { to, value, .. } => {
                let address = self.address(base, *to)?;
                let word = self.word(base, *value)?;
                self.memory.write_word(address, word)?;
                return self.results(base, inst, Vec::new());
            }
            Op::AtomicExchange {
                at,
                expected,
                desired,
                dec,
                ..
            } => {
                let address = self.address(base, *at)?;
                let (expected, desired) = (self.word(base, *expected)?, self.word(base, *desired)?);
                let found = self.memory.read_word(address)?;
                // The cell is written either way on the machine too: a
                // constant is no atomic cell.
                self.memory.range(address, 8, true)?;
                if found == expected {
                    self.memory.write_word(address, desired)?;
                }
                let values = vec![Value::I64(found), decision(*dec, found == expected)];
                return self.results(base, inst, values);
            }
            Op::AtomicRmw { op, at, by, .. } => {
                let address = self.address(base, *at)?;
                let found = self.memory.read_word(address)?;
                let updated = op.apply(found, self.word(base, *by)?);
                self.memory.write_word(address, updated)?;
                Value::I64(found)
            }
            Op::Fence { .. } => return self.results(base, inst, Vec::new()),
            Op::Assume { value, facts } => {
                if self.strict == Strict::Yes {
                    let held = self.get(base, *value)?;
                    let wrong = match held {
                        Value::I64(bits) => facts.power_of_two && bits.count_ones() != 1,
                        Value::I32(bits) => facts.power_of_two && bits.count_ones() != 1,
                        Value::I16(bits) => facts.power_of_two && bits.count_ones() != 1,
                        Value::I8(bits) => facts.power_of_two && bits.count_ones() != 1,
                        Value::Ptr(0) => facts.nonnull,
                        _ => false,
                    };
                    if wrong {
                        let fact = format!("an assume says {held:?} is {facts:?}");
                        return Err(self.wrong(self.top()?, fact));
                    }
                }
                return self.results(base, inst, Vec::new());
            }
            Op::ByteOf { number } => match self.get(base, *number)? {
                Value::I8(number) => Value::Byte(*number),
                _ => return Err(broken("an `i8` was expected")),
            },
            Op::NumberOf { byte } => match self.get(base, *byte)? {
                Value::Byte(bits) => Value::I8(*bits),
                _ => return Err(broken("a `byte` was expected")),
            },
            Op::Freeze { byte } => match self.get(base, *byte)? {
                Value::Byte(bits) => Value::Byte(*bits),
                _ => return Err(broken("a `byte` was expected")),
            },
            Op::Address { of } => Value::I64(self.address(base, *of)?),
            Op::Expose { of } => {
                let address = self.address(base, *of)?;
                self.memory.exposed.insert(address);
                Value::I64(address)
            }
            Op::Offset { base: from, by } => Value::Ptr(
                self.address(base, *from)?
                    .wrapping_add(self.word(base, *by)?),
            ),
            Op::FromExposed { number } => {
                Value::Ptr(self.memory.exposed_at(self.word(base, *number)?)?)
            }
            Op::ThreadCreate { handle, entry, arg } => {
                if self.ended.len() >= self.most_threads {
                    return self.results(base, inst, vec![Value::I64(NO_ROOM)]);
                }
                let at = self.address(base, *handle)?;
                let arg = self.get(base, *arg)?.clone();
                self.threads += 1;
                self.memory.write_word(at, self.threads)?;
                // The thread has ended once control is back here.
                self.ended.push(self.threads);
                return Ok(Flow::Call(*entry, vec![arg]));
            }
            Op::ThreadJoin { thread } => {
                let handle = self.word(base, *thread)?;
                let Some(found) = self.ended.iter().position(|ended| *ended == handle) else {
                    return Err(InterpError::NoThread { handle });
                };
                self.ended.swap_remove(found);
                return self.results(base, inst, Vec::new());
            }
            Op::Call { func, args } => {
                return Ok(Flow::Call(*func, self.gets(base, args)?));
            }
            Op::CallCode {
                code,
                params,
                results,
                args,
            } => {
                let Value::Code(func) = self.get(base, *code)? else {
                    return Err(broken("`callcode` of a value that is no code address"));
                };
                let func = *func;
                let callee = self.function(func)?;
                let takes: Vec<Ty> = callee.params().iter().map(|(_, ty)| *ty).collect();
                if &takes != params || &callee.results != results {
                    return Err(InterpError::CodeMismatch {
                        function: callee.name.clone(),
                    });
                }
                return Ok(Flow::Call(func, self.gets(base, args)?));
            }
            Op::CallSymbol { symbol, args } => {
                let symbol = self
                    .program
                    .symbol(*symbol)
                    .ok_or_else(|| broken("a call names no symbol"))?;
                let known = Known::of(&symbol.name)
                    .ok_or_else(|| InterpError::UnknownSymbol(symbol.name.clone()))?;
                let (params, result) = known.signature();
                let fits = symbol.params.len() == params.len()
                    && symbol.params.iter().zip(params).all(|(ctype, param)| {
                        matches!(
                            (param, ctype.crossing()),
                            (Param::Word, CType::Leaf(Ty::I64))
                                | (Param::Address, CType::Leaf(Ty::Ptr))
                                | (Param::Int, CType::Int | CType::Leaf(Ty::I64))
                        )
                    })
                    && (symbol.result.is_none() || symbol.result == result);
                if !fits {
                    return Err(InterpError::SymbolSignature(symbol.name.clone()));
                }
                let mut words = Vec::with_capacity(args.len());
                for arg in args {
                    let CArg::Leaf(id) = arg else {
                        return Err(InterpError::SymbolSignature(symbol.name.clone()));
                    };
                    words.push(match self.get(base, *id)? {
                        Value::I64(word) | Value::Ptr(word) => *word,
                        _ => return Err(broken("a C argument that is not a word")),
                    });
                }
                let answer = match self.call_known(known, &words)? {
                    Answer::Value(value) => value,
                    Answer::Exit(status) => return Ok(Flow::Exit(status)),
                };
                let values = match symbol.result {
                    None => Vec::new(),
                    Some(_) => vec![answer],
                };
                return self.results(base, inst, values);
            }
            // No C function the interpreter knows gives back a struct.
            Op::CallSymbolInto { symbol, .. } => {
                let symbol = self
                    .program
                    .symbol(*symbol)
                    .ok_or_else(|| broken("a call names no symbol"))?;
                return Err(match Known::of(&symbol.name) {
                    Some(_) => InterpError::SymbolSignature(symbol.name.clone()),
                    None => InterpError::UnknownSymbol(symbol.name.clone()),
                });
            }
        };
        self.results(base, inst, vec![value])
    }

    /// Under [`Strict::Yes`], says that the address of a `load` or a
    /// `store` that is not marked `unaligned` is one the alignment of its
    /// leaf divides: the emitter tells LLVM so.
    fn aligned(
        &self,
        frame: Frame,
        what: &str,
        address: u64,
        ty: Ty,
        unaligned: bool,
    ) -> Result<(), InterpError> {
        if unaligned || self.strict != Strict::Yes {
            return Ok(());
        }
        let align = self.layouts.of_ty(ty).map_or(1, |found| found.align.max(1));
        if address.is_multiple_of(align) {
            return Ok(());
        }
        Err(self.wrong(
            frame,
            format!("a `{what}` at {address:#x}, which {align} does not divide"),
        ))
    }

    /// The error of a fact that does not hold where the frame is.
    fn wrong(&self, frame: Frame, fact: String) -> InterpError {
        match self.function(frame.func) {
            Ok(function) => InterpError::FactWasWrong {
                function: function.name.clone(),
                block: frame.block.index(),
                fact,
            },
            Err(error) => error,
        }
    }

    /// True when element `index`, of `size` bytes each, from `start` is inside
    /// the block `start` is in or one past its end, which is what
    /// `getelementptr inbounds` asks. A step of no byte never leaves.
    fn stays(&self, start: u64, index: u64, size: u64) -> bool {
        let Some(offset) = index.checked_mul(size) else {
            return false;
        };
        if offset == 0 {
            return true;
        }
        let Some((&block, region)) = self.memory.blocks.range(..=start).next_back() else {
            return false;
        };
        let Some(end) = block.checked_add(region.size) else {
            return false;
        };
        start <= end
            && start
                .checked_add(offset)
                .is_some_and(|address| address <= end)
    }

    fn results(
        &mut self,
        base: usize,
        inst: &Inst,
        values: Vec<Value>,
    ) -> Result<Flow, InterpError> {
        self.put_all(base, &inst.results, values)?;
        Ok(Flow::Next)
    }

    /// Runs a C function the interpreter knows, on its arguments as words.
    fn call_known(&mut self, known: Known, words: &[u64]) -> Result<Answer, InterpError> {
        let arg = |index: usize| {
            words
                .get(index)
                .copied()
                .ok_or_else(|| broken("a C call is short of an argument"))
        };
        Ok(Answer::Value(match known {
            Known::Malloc => Value::Ptr(self.memory.alloc(arg(0)?, Kind::Live).unwrap_or(0)),
            Known::Realloc => Value::Ptr(self.memory.realloc(arg(0)?, arg(1)?)?),
            Known::Free => {
                self.memory.free(arg(0)?)?;
                Value::I64(0)
            }
            Known::Memmove => {
                let (to, from, size) = (arg(0)?, arg(1)?, arg(2)?);
                self.memory.copy(to, from, size)?;
                Value::Ptr(to)
            }
            Known::Memcpy => {
                let (to, from, size) = (arg(0)?, arg(1)?, arg(2)?);
                // C leaves a copy between two ranges that overlap undefined.
                let apart = to.checked_add(size).is_some_and(|end| end <= from)
                    || from.checked_add(size).is_some_and(|end| end <= to);
                if size != 0 && !apart {
                    return Err(InterpError::Overlap { to, from, size });
                }
                self.memory.copy(to, from, size)?;
                Value::Ptr(to)
            }
            Known::Memset => {
                let (to, byte, size) = (arg(0)?, arg(1)?, arg(2)?);
                if size > MEMORY_LIMIT {
                    return Err(broken("a `memset` of more bytes than the memory holds"));
                }
                // C converts the `int` to an `unsigned char`.
                let bytes = vec![byte as u8; usize::try_from(size).unwrap_or(usize::MAX)];
                self.memory.write(to, &bytes)?;
                Value::Ptr(to)
            }
            Known::Puts => {
                let mut at = arg(0)?;
                loop {
                    let byte = self.memory.read(at, 1)?.first().copied().unwrap_or(0);
                    if byte == 0 {
                        break;
                    }
                    self.output.push(byte);
                    at = at.wrapping_add(1);
                }
                self.output.push(b'\n');
                Value::I64(0)
            }
            Known::Putchar => {
                // C converts the `int` to an `unsigned char`, writes it, and
                // gives that back.
                let byte = arg(0)? as u8;
                self.output.push(byte);
                Value::I64(u64::from(byte))
            }
            Known::Exit => {
                // The parent sees only the low eight bits of the status.
                return Ok(Answer::Exit(i32::from(arg(0)? as u8)));
            }
        }))
    }

    /// Reads a leaf of a type at an address, as the emitter lays it out.
    fn load(&self, address: u64, ty: Ty) -> Result<Value, InterpError> {
        match ty {
            Ty::I64 => Ok(Value::I64(self.memory.read_word(address)?)),
            Ty::F64 => Ok(Value::F64(self.memory.read_word(address)?)),
            Ty::F32 => {
                let mut word = [0u8; 4];
                for (into, from) in word.iter_mut().zip(self.memory.read(address, 4)?) {
                    *into = *from;
                }
                Ok(Value::F32(u32::from_le_bytes(word)))
            }
            Ty::I8 => Ok(Value::I8(self.memory.read_byte(address)?)),
            Ty::I16 | Ty::I32 => {
                let size = u64::from(int::width(ty) / 8);
                let mut word = [0u8; 8];
                for (into, from) in word.iter_mut().zip(self.memory.read(address, size)?) {
                    *into = *from;
                }
                Self::made(ty, u64::from_le_bytes(word))
            }
            Ty::Vector(vector) => {
                // Lane 0 is at the lowest address, each lane's bytes the
                // lowest first, with no space between lanes (`lang.md` 5).
                let bytes = (vector.lane_bits() / 8) as usize;
                let held = self.memory.read(address, vector.size())?;
                let lanes = held
                    .chunks(bytes)
                    .map(|lane| {
                        let mut word = [0u8; 8];
                        for (into, from) in word.iter_mut().zip(lane) {
                            *into = *from;
                        }
                        u64::from_le_bytes(word)
                    })
                    .collect();
                Self::vector(vector, lanes)
            }
            Ty::Byte => Ok(Value::Byte(self.memory.read_byte(address)?)),
            Ty::Ptr => Ok(Value::Ptr(self.memory.read_word(address)?)),
            Ty::Code => {
                let word = self.memory.read_word(address)?;
                let bad = InterpError::BadCode { word };
                let index = word.checked_sub(1).ok_or(bad.clone())?;
                let index = u32::try_from(index).map_err(|_| bad.clone())?;
                let func = FuncId::new(index);
                if self.program.function(func).is_none() {
                    return Err(bad);
                }
                Ok(Value::Code(func))
            }
            Ty::Variant(id) => {
                let layout = self
                    .layouts
                    .of_variant(id)
                    .ok_or_else(|| broken("a `load` of a variant with no layout"))?;
                let def = self
                    .program
                    .variant(id)
                    .ok_or_else(|| broken("a `load` of a variant the program lacks"))?;
                // No byte of a variant with no tag tells its constructor, so
                // no value of the program is one (`lang.md` 5).
                if def.untagged {
                    return Err(broken("a `load` of a variant with no tag"));
                }
                // The whole variant is checked, as the emitter may read every
                // byte of it whatever the tag says.
                self.memory.read(address, layout.size)?;
                if let Some(niche) = layout.niche {
                    let word = self.memory.read_word(address)?;
                    return Ok(match word {
                        0 => Value::Variant {
                            variant: id,
                            ctor: 1 - niche.min(1),
                            fields: Vec::new(),
                        },
                        _ => Value::Variant {
                            variant: id,
                            ctor: niche,
                            fields: vec![Value::Ptr(word)],
                        },
                    });
                }
                // The tag shape reads its tag at its width; the niche shape
                // reads its niche, and a value no other constructor takes is
                // the one held (`lang.md` 5).
                let (tag, ctor) = match layout.held {
                    Some(held) => {
                        let value = self
                            .read_number(address.wrapping_add(held.niche.at), held.niche.width)?;
                        let count = u32::try_from(def.ctors.len()).unwrap_or(u32::MAX);
                        let ctor = (0..count)
                            .find(|ctor| held.taken(*ctor) == Some(u128::from(value)))
                            .unwrap_or(held.ctor);
                        (value, Some(ctor))
                    }
                    None => {
                        let tag = self.read_number(
                            address.wrapping_add(layout.tag_offset),
                            layout.tag_size,
                        )?;
                        (tag, u32::try_from(tag).ok())
                    }
                };
                let bad = || InterpError::BadTag {
                    variant: def.name.clone(),
                    tag,
                };
                let ctor = ctor.ok_or_else(bad)?;
                let (Some(fields), Some(payload)) = (def.ctor(ctor), layout.ctor(ctor)) else {
                    return Err(bad());
                };
                let mut values = Vec::with_capacity(fields.fields.len());
                for (field, &ty) in fields.fields.iter().enumerate() {
                    let offset = payload
                        .offsets
                        .get(field)
                        .copied()
                        .ok_or_else(|| broken("a constructor with no offset for a field"))?;
                    let at = address
                        .wrapping_add(layout.payload_offset)
                        .wrapping_add(offset);
                    values.push(self.load(at, ty)?);
                }
                Ok(Value::Variant {
                    variant: id,
                    ctor,
                    fields: values,
                })
            }
        }
    }

    /// The number of `bytes` bytes at an address, the lowest first.
    fn read_number(&self, address: u64, bytes: u64) -> Result<u64, InterpError> {
        let found = self.memory.read(address, bytes.min(8))?;
        let mut word = [0u8; 8];
        for (into, byte) in word.iter_mut().zip(found) {
            *into = *byte;
        }
        Ok(u64::from_le_bytes(word))
    }

    /// Writes a value at an address, as the emitter lays it out. A variant
    /// writes its tag and the fields of its own constructor, and leaves the
    /// other bytes as they were.
    fn store(&mut self, address: u64, value: &Value) -> Result<(), InterpError> {
        match value {
            Value::I64(word) | Value::Ptr(word) | Value::F64(word) => {
                self.memory.write_word(address, *word)
            }
            Value::I8(bits) | Value::Byte(bits) => self.memory.write(address, &[*bits]),
            Value::I16(bits) => self.memory.write(address, &bits.to_le_bytes()),
            Value::I32(bits) | Value::F32(bits) => self.memory.write(address, &bits.to_le_bytes()),
            Value::Vector(ty, lanes) => {
                let bytes = (ty.lane_bits() / 8) as usize;
                let held: Vec<u8> = lanes
                    .iter()
                    .flat_map(|lane| lane.to_le_bytes().into_iter().take(bytes))
                    .collect();
                self.memory.write(address, &held)
            }
            Value::Code(func) => self.memory.write_word(address, u64::from(func.index()) + 1),
            Value::Variant {
                variant,
                ctor,
                fields,
            } => {
                let layout = self
                    .layouts
                    .of_variant(*variant)
                    .ok_or_else(|| broken("a `store` of a variant with no layout"))?;
                if layout.niche.is_some() {
                    // The address, or null for the empty constructor.
                    let word = match fields.first() {
                        Some(Value::Ptr(word)) => *word,
                        _ => 0,
                    };
                    return self.memory.write_word(address, word);
                }
                let (size, tag_offset, payload_offset) =
                    (layout.size, layout.tag_offset, layout.payload_offset);
                let offsets = layout
                    .ctor(*ctor)
                    .ok_or_else(|| broken("a variant value of a constructor it lacks"))?
                    .offsets
                    .clone();
                self.memory.range(address, size, true)?;
                match layout.held {
                    // A constructor other than the one held is its value in
                    // the niche, and no other byte.
                    Some(held) => {
                        if let Some(value) = held.taken(*ctor) {
                            let bytes = u64::try_from(value).unwrap_or(u64::MAX).to_le_bytes();
                            let width = usize::try_from(held.niche.width).unwrap_or(8).min(8);
                            return self
                                .memory
                                .write(address.wrapping_add(held.niche.at), &bytes[..width]);
                        }
                    }
                    None if !layout.untagged => {
                        let bytes = u64::from(*ctor).to_le_bytes();
                        let width = usize::try_from(layout.tag_size).unwrap_or(8).min(8);
                        self.memory
                            .write(address.wrapping_add(tag_offset), &bytes[..width])?;
                    }
                    None => {}
                }
                if offsets.len() != fields.len() {
                    return Err(broken("a variant value with the wrong number of fields"));
                }
                for (offset, field) in offsets.iter().zip(fields) {
                    let at = address.wrapping_add(payload_offset).wrapping_add(*offset);
                    self.store(at, field)?;
                }
                Ok(())
            }
        }
    }
}

/// What a known C function gives back.
enum Answer {
    Value(Value),
    Exit(i32),
}

/// How many value slots a function needs: one more than the highest number
/// of a value it defines.
fn slot_count(function: &Function) -> usize {
    let mut most = 0usize;
    for block in &function.blocks {
        let ids = block.params.iter().map(|(id, _)| *id).chain(
            block
                .insts
                .iter()
                .flat_map(|inst| inst.results.iter().copied()),
        );
        for id in ids {
            most = most.max(id.index() as usize + 1);
        }
    }
    most
}

fn broken(what: &str) -> InterpError {
    InterpError::Broken(what.to_string())
}
