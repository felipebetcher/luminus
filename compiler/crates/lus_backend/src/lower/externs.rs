//! The externs the backend knows: each one that `lang.md` 5 calls an
//! instruction is written in place with the size of its type filled in, and
//! every other extern reached at runtime is a C symbol that receives the
//! leaves of its runtime arguments.
//!
//! **Two steps.** A call of an extern is lowered in two steps, one on each
//! side of its arguments: what the call needs of the program is read off its
//! types, and its instructions need the leaves of its arguments.
//!
//! 1. [`Externs::plan`], before the arguments are lowered, asks the table of
//!    leaves about every type the call needs and declares every symbol,
//!    variant and function it uses. It gives a [`Plan`], which holds ids
//!    only.
//! 2. [`Plan::emit`], once they are, writes the instructions into the body
//!    of the function and gives the leaves of the result as a [`Lowered`].
//!
//! The signatures the lowering of a body calls:
//!
//! ```text
//! Externs::new(cx: &Cx) -> Externs
//! Externs::plan(&mut self, cx: &mut Cx, levels: &mut LevelGraph,
//!               names: &dyn Fn(Name) -> String, leaves: &mut Leaves,
//!               call: &ExternCall<'_>) -> Result<Plan, LowerError>
//! Plan::emit(&self, program: &Program, body: &mut Body, at: BlockId,
//!            args: &[Vec<ValueId>]) -> Result<Lowered, LowerError>
//! ```
//!
//! **Recognition.** An extern is in the table when it is the one of the
//! library: the name of the table of the library a row stands for, which
//! the signature holds by its `GlobalId`. An extern that a program declares
//! in a module of its own is a symbol, whatever its name: `read` of another
//! module, even one of a file named `memory.lus`, is a C function called
//! `read`.
//!
//! **Arguments.** A call gives one [`ExternArg`] for each binder of the
//! extern, erased ones included, and at `emit` one list of leaves for each,
//! empty for an argument that is `Erased` or `Empty`. A `Type` argument is
//! given as a value, since `T` in `allocate(T, ..)` decides how many bytes are
//! asked for, and so is a key, which chooses the instruction.
//!
//! **Operands.** A row reads its runtime arguments as the binders of the
//! extern that are in the program, those not `Erased`, in the order they are
//! written: `free(T, state, at, access, alloc)` has one, `at`, and so have
//! `deallocate_array` and `deallocate_libc`, which are the same row. A proof or a token
//! added to an extern moves no operand. A row checks that the call has as
//! many operands as it takes. The state of `spawn` is an operand only when
//! its type is in the program, so the function the thread runs is the last
//! one.
//!
//! **Memory** (`lang.md` 2.10 and 5). An address is a `Pointer`, and the right
//! to use it is a token, which is no argument at all. `allocate` and
//! `allocate_array` are `malloc` of the size, checked against overflow for an
//! array, and give one word, the address or zero; `resize_array` is
//! `realloc`, and gives nothing back on failure: the caller holds the
//! address still; an allocation of zero bytes, a resize to zero included,
//! is `malloc(0)`; `deallocate`, `deallocate_array` and `deallocate_libc` are `free`;
//! `move_array` is `memmove` of the count times the size; `alloca` is an
//! array on the stack. The heap and the host are tokens.
//!
//! `read` and `move_out` are a load of each leaf of `T`, `write` a store of
//! each, and their forms at an index the same at the address of
//! cell `i`, marked in bounds since the call owes `NaturalLess(natural(i), n)`. A leaf
//! of a cell of `Unaligned(T)`, or under a field of that type, is loaded and
//! stored as one whose address may be any. A leaf that is the address of an
//! array held in memory is a `memcpy` of the array: into a new slot, which is
//! the value read, or out of its block into the cell (`lang.md` 5). `index`
//! and `slice` are that address alone. The one of `index` is in bounds, and
//! the one of `slice` may be one past the end.
//!
//! **Variants.** A decision (`Decision`), an `Option` and a `Result` are the
//! variants that the table of leaves makes for the result type at this call,
//! so a value of the result is the same variant everywhere in the program.
//! The overflow of `checked_sum` and `checked_product`, and the test of an
//! address against null, need variants of their own shape (constructor 0 is
//! the sum or the equality). The table declares those two once per program
//! and turns their answer into the program's variant with a switch.
//!
//! **C prototypes.** An extern that is no row is a C symbol whose prototype
//! reads `T *` for a `Pointer(T)`, and nothing for an erased binder or a token
//! (`lang.md` 5). An integer crosses at its width, a signed one as the
//! signed integer of C of that width, and a `Byte` as an `unsigned char`. C
//! has one prototype for a name, so two of one symbol are refused.
//!
//! **Atomics** (`lang.md` 4.10 and 5). `load`, `store`, `compare_exchange`,
//! `rmw` and `fence` of `atomic.lus` are one instruction each on the cell
//! of a `u64` at `at`. The order is a key: nothing is passed, and its value
//! at the call, closed at every instance, is the order of the instruction;
//! `compare_exchange` has two, in the order they are written. The
//! operation of `rmw` is a key too, and chooses the add or the subtract.
//! The cell, the part of the `Seen`, the turn and the mask are tokens, and
//! the views and the facts are erased, so `load` gives one word and
//! `compare_exchange` the word that was there and the tag of its `Decision`.
//! `sequential_load`, `sequential_store`, `sequential_compare_exchange` and `sequential_read_modify_write` are the
//! same instructions over a sequential cell: they take no order, and each
//! is at `seq_cst` in the one order of the accesses of sequential cells,
//! `seqcell` in the runtime IR.
//!
//! **Devices** (`lang.md` 4.2 and 5). `read` and `write` of `device.lus` are
//! a load and a store of each leaf of `T` at `at`, each volatile: the
//! hardware changes the cell, so none is dropped, merged with another or
//! moved over another. The part and the `Device` are not in the program. An
//! array held in memory is copied between its slot and the register by a
//! loop of one load and one store for each leaf, in order, those on the
//! register volatile: `memcpy` is no volatile access.
//!
//! **Prophecies** (`lang.md` 4.9 and 5). `resolve` of `prophecy.lus` is a
//! row that writes nothing. Its `value` is an argument in the program, so
//! the body computed it before the call, and nothing reads it.
//!
//! **The number of an address** (`lang.md` 2.10 and 5). `address` is the
//! number of an address, which exposes nothing. `with_address` is the
//! address of the same allocation at another number: the address it is
//! given, moved by the difference of the two numbers in bytes. `expose` is
//! the number, exposed, and `from_exposed` the address of a number: the
//! erased address, its `Exposed` and the proofs are not passed. `decide_address_equal`
//! compares the numbers of two addresses.
//!
//! **Bytes** (`lang.md` 2.10 and 5). `number` and `value` of `bytes.lus`
//! go between a `u8` and a `Byte`, and are nothing on the machine. `retype`
//! of `memory.lus`, which `bytes_of` and `value_at` are, gives the address
//! it is given, at another type: a read or a write through it is a load or a
//! store of the same bytes at that type. `copy_bytes` is `memcpy`, which copies a byte that nothing defined
//! and a piece of an address as they are. `freeze_bytes` is a loop over its
//! `count` bytes: a load, a `Freeze` and a store of each.
//!
//! **Threads** (`lang.md` 4.2 and 5). `spawn` and `join` of `threads.lus`
//! are lowered per state and result, over `pthread_create` and
//! `pthread_join`. A thread has one block from `malloc`: the word of its
//! handle, then its result, the code address it runs and its state. A
//! `Thread(R)` is the address of that block, and where the result sits in it
//! depends on `R` alone, which is all `join` knows. `spawn` writes the code
//! address and the state into the block and makes a thread on an entry the
//! table builds once for each layout of state and result: it loads the
//! state, calls the code address with it, and stores what it gave. The
//! thread, its `Host` and its `Mask` are not in the program. Where
//! `malloc` gives null or no thread is made, the block is freed and the
//! state comes back as the error. `join` waits, loads the result and frees
//! the block. A held array of the result is written by the code address
//! into its place in the block, which the entry passes as the slot of the
//! result, and `join` copies it into a new slot before it frees the block.
//! A held array of the state is copied into the block, and the entry reads
//! it there; the `Result` that gives such a state back is held whole in
//! memory, made in a new slot.
//!
//! **Integers** (`lang.md` 2.11, 2.12 and 5). Each operation of
//! `fixed_integers.lus` is declared once, generic in the sign and the width of its
//! operands, and is one row here, found by its name. Its two keys are
//! nothing at the call, and their values, closed at every instance, choose
//! the instruction: `fixed_integer_sum` at `.Signed` and `.Bits16` is an add of two
//! `i16` marked as one that does not wrap as signed numbers. Each operand is
//! an integer. The exact forms carry the fact their erased argument proves; the wrapping
//! forms carry none; a checked form gives the variant of its result type,
//! made from the tag and the value its instruction gives. A conversion
//! reads the type it goes from off its operand and the one it goes to off
//! its result, and of its keys the sign of the type it goes to.
//!
//! **Vectors** (`lang.md` 2.11 and 5). Each operation of `simd.lus` is one
//! row, generic in the sign, the width and the count of lanes, which are
//! keys and nothing at the call. The vector type is read off the width and
//! the count, and the sign chooses `min`, `max`, `shift_right`, `lt` and the folds of
//! the order; `select` has two signs and reads neither. The operands are
//! checked against that type, and the result is not read: what it states of
//! each lane is erased, and costly to compare. A lane index is the `u64` the
//! call gives. The indices of `shuffle` are its key of type `Array(u32, _)`,
//! read off the value form the checker computed (`lang.md` 2.15), and the
//! loads and stores of lanes reach cell `i` as `read_at` and `write_at` do.
//!
//! **Facts.** The product of `move_array` is not marked.

use std::collections::BTreeMap;

use lus_core::eval::{Cx, apply, close_body, eval, force};
use lus_core::level::LevelGraph;
use lus_core::value::{Env, Value};
use lus_term::error::CoreError;
use lus_term::float::FloatOp;
use lus_term::ids::{GlobalId, Lvl, Name, Origin};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::Term;

use super::body::memory::{
    Access, HeldParts, LeafPaths, held_at, held_parts, holds_held, is_unaligned, leaf_paths,
};
use super::elide::Role;
use super::erase::{Presence, core_error, open_fields};
use super::leaves::{IntegerKey, LeafError, Leaves, integer_key};
use super::{LowerError, NoLayout, VariadicWrong, no_layout};
use crate::layout::Target;
use crate::rir::build::{Body, BuildError, Builder, is_name};
use crate::rir::verify::{crosses, holds_code, holds_vector};
use crate::rir::{
    BlockId, CArg, CType, CheckedOp, Compare, CtorDef, End, Export, FloatArith, FloatCompare,
    FloatTest, FuncId, IntOp, Lay, LayoutId, Op, Order, Program, ReduceOp, Rmw, SignOp, SymbolId,
    Ty, UnaryOp, ValueId, VariantId, VectorTy, WideOp, Wrap, is_c_scalar, passes_unpromoted,
};

/// What an extern of the table lowers to: an instruction of `lang.md` 5, or
/// one of the symbols of the library that the backend declares itself.
/// Externs that lower alike share a row. The operands of a row are the
/// binders of the extern that are in the program, in order: what the row
/// says of each below names those alone.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Row {
    /// `allocate(T, state)`: `malloc` of the size of `T`, and the test of the
    /// address against null.
    Alloc,
    /// `allocate_array(T, state, count)`: `malloc` of the checked product.
    AllocArray,
    /// `resize_array(T, n, state, at, _, count, ..)`: `realloc` of the
    /// checked product, or `malloc(0)` and `free(at)` for zero bytes.
    Resize,
    /// `deallocate`, `deallocate_array` and `deallocate_libc`, of `at`: `free`.
    Free,
    /// `move_array(T, n, count, .., source, target, ..)`: `memmove` of the
    /// product.
    MoveArray,
    /// `alloca(T, count)`: an array on the stack.
    Alloca,
    /// `read` and `move_out`, of `at`: a load of each leaf of `T`.
    Read,
    /// `write`, of `at` and `value`: a store of each leaf of `T`.
    Write,
    /// `read_at` and `move_out_at`, of `at` and `i`: a load at the address
    /// of cell `i`.
    ReadAt,
    /// `write_at`, of `at`, `i` and `value`: a store at the address of
    /// cell `i`.
    WriteAt,
    /// `index(T, n, at, i, _)`: the address of cell `i`.
    Index,
    /// `slice(T, n, at, from, count, _)`: the address of cell `from`.
    Slice,
    /// `puts(host, text, ..)`: the C symbol `puts`.
    Puts,
    /// `exit(host, status)`: the C symbol `exit`, and the block ends.
    Exit,
    /// `load(at, order, ..)` of `atomic.lus`: `AtomicLoad`.
    AtomicLoad,
    /// `store(at, value, order, ..)` of `atomic.lus`: `AtomicStore`.
    AtomicStore,
    /// `compare_exchange(at, expected, desired, success, failure, ..)` of
    /// `atomic.lus`: `AtomicExchange`.
    AtomicCompareExchange,
    /// `rmw(at, by, op, order, ..)` of `atomic.lus`: `AtomicRmw` by the
    /// operation the key `op` names.
    AtomicRmw,
    /// `fence(order, ..)` of `atomic.lus`: `Fence`.
    AtomicFence,
    /// `sequential_load(at, ..)` of `atomic.lus`: `AtomicLoad` at `seqcell`.
    SeqLoad,
    /// `sequential_store(at, value, ..)` of `atomic.lus`: `AtomicStore` at
    /// `seqcell`.
    SeqStore,
    /// `sequential_compare_exchange(at, expected, desired, ..)` of `atomic.lus`:
    /// `AtomicExchange` at `seqcell` for both outcomes.
    SeqCompareExchange,
    /// `sequential_read_modify_write(at, by, op, ..)` of `atomic.lus`: `AtomicRmw` at `seqcell`,
    /// by the operation the key `op` names.
    SeqRmw,
    /// `rise_store(at, value, order, ..)` of `atomic.lus`: `AtomicStore` at
    /// `release` or `seqcst`, the orders it admits.
    RiseStore,
    /// `read(T, at, part, device, plain)` of `device.lus`: a volatile load of
    /// each leaf of `T`.
    DeviceRead,
    /// `write(T, at, part, device, value)` of `device.lus`: a volatile store
    /// of each leaf of `T`.
    DeviceWrite,
    /// `resolve(V, name, values, value, prophecy)` of `prophecy.lus`:
    /// nothing.
    ProphecyResolve,
    /// `address(T, at)` of `memory.lus`: `Address`.
    Address,
    /// `with_address(T, at, a, _, _)` of `memory.lus`: `Offset` by the
    /// difference of `a` and the number of `at`.
    WithAddress,
    /// `expose(T, at, ..)` of `memory.lus`: `Expose`.
    Expose,
    /// `from_exposed(T, a, ..)` of `memory.lus`: `FromExposed`.
    FromExposed,
    /// `decide_address_equal(T, a, b)` of `memory.lus`: `Equal` on two addresses.
    EqRef,
    /// `decide_address_not_equal(T, a, b)` of `memory.lus`: `Unequal` on two addresses.
    NeRef,
    /// `number(n)` of `bytes.lus`: `ByteOf`.
    ByteNumber,
    /// `value(b)` of `bytes.lus`: `NumberOf`.
    ByteValue,
    /// `retype(T, U, at)` of `memory.lus`: the address given.
    Same,
    /// `size_word(T)` of `memory.lus`: the size of `T` in bytes, a constant
    /// of the instance.
    SizeWord,
    /// `align_word(T)` of `memory.lus`: the alignment of `T`, a constant of
    /// the instance.
    AlignWord,
    /// `pack(T, item)` and `unpack(T, item)` of `bytes.lus`: `item`, leaf by
    /// leaf.
    Whole,
    /// `copy_bytes(n, count, .., source, target, ..)` of `bytes.lus`:
    /// `memcpy`.
    CopyBytes,
    /// `freeze_bytes(n, count, .., at, _)` of `bytes.lus`: a load, a
    /// `Freeze` and a store of each byte.
    FreezeBytes,
    /// `spawn(S, R, state, run)` of `threads.lus`: a block from `malloc`
    /// and `ThreadCreate`.
    ThreadSpawn,
    /// `join(R, thread)` of `threads.lus`: `ThreadJoin`, a load of the
    /// result, and `free` of the block.
    ThreadJoin,
    /// An operation of `fixed_integers.lus` on integers of any sign and width.
    Integer(IntegerRow),
    /// An operation of `floats.lus` on floats of either precision.
    Float(FloatOp),
    /// An operation of `simd.lus` on vectors of any sign, width and count.
    Vector(VectorRow),
}

/// The operations of `simd.lus`, each generic in the sign, the width and
/// the count of lanes of its vectors (`lang.md` 2.15).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum VectorRow {
    Splat,
    Extract,
    Insert,
    Shuffle,
    AddWrap,
    SubWrap,
    MulWrap,
    Min,
    Max,
    And,
    Or,
    Xor,
    Not,
    Shl,
    Shr,
    RotateLeft,
    RotateRight,
    Popcount,
    Clz,
    Ctz,
    Bswap,
    Bitreverse,
    Lt,
    Eq,
    Select,
    ReduceAdd,
    ReduceAnd,
    ReduceOr,
    ReduceXor,
    ReduceMin,
    ReduceMax,
    LoadLanes,
    LoadLanesAligned,
    StoreLanes,
    StoreLanesAligned,
}

impl VectorRow {
    /// Every operation, in the order of [`Known::SIMD`].
    pub const ALL: [VectorRow; 35] = [
        VectorRow::Splat,
        VectorRow::Extract,
        VectorRow::Insert,
        VectorRow::Shuffle,
        VectorRow::AddWrap,
        VectorRow::SubWrap,
        VectorRow::MulWrap,
        VectorRow::Min,
        VectorRow::Max,
        VectorRow::And,
        VectorRow::Or,
        VectorRow::Xor,
        VectorRow::Not,
        VectorRow::Shl,
        VectorRow::Shr,
        VectorRow::RotateLeft,
        VectorRow::RotateRight,
        VectorRow::Popcount,
        VectorRow::Clz,
        VectorRow::Ctz,
        VectorRow::Bswap,
        VectorRow::Bitreverse,
        VectorRow::Lt,
        VectorRow::Eq,
        VectorRow::Select,
        VectorRow::ReduceAdd,
        VectorRow::ReduceAnd,
        VectorRow::ReduceOr,
        VectorRow::ReduceXor,
        VectorRow::ReduceMin,
        VectorRow::ReduceMax,
        VectorRow::LoadLanes,
        VectorRow::LoadLanesAligned,
        VectorRow::StoreLanes,
        VectorRow::StoreLanesAligned,
    ];

    /// The extern of `simd.lus` it is.
    pub fn known(self) -> Known {
        let at = VectorRow::ALL.iter().position(|row| *row == self);
        at.and_then(|at| Known::SIMD.get(at).copied())
            .unwrap_or(Known::SimdSplat)
    }

    /// What it computes, given whether its lanes are read signed.
    fn shape(self, signed: bool) -> VectorShape {
        fn pick<T>(signed: bool, unsigned: T, signed_op: T) -> T {
            if signed { signed_op } else { unsigned }
        }
        match self {
            VectorRow::Splat => VectorShape::Splat,
            VectorRow::Extract => VectorShape::Extract,
            VectorRow::Insert => VectorShape::Insert,
            VectorRow::Shuffle => VectorShape::Shuffle,
            VectorRow::AddWrap => VectorShape::Int(IntOp::Add(Wrap::May)),
            VectorRow::SubWrap => VectorShape::Int(IntOp::Sub(Wrap::May)),
            VectorRow::MulWrap => VectorShape::Int(IntOp::Mul(Wrap::May)),
            VectorRow::Min => VectorShape::Int(pick(signed, IntOp::MinUnsigned, IntOp::MinSigned)),
            VectorRow::Max => VectorShape::Int(pick(signed, IntOp::MaxUnsigned, IntOp::MaxSigned)),
            VectorRow::And => VectorShape::Int(IntOp::And),
            VectorRow::Or => VectorShape::Int(IntOp::Or),
            VectorRow::Xor => VectorShape::Int(IntOp::Xor),
            VectorRow::Shl => VectorShape::Int(IntOp::ShiftLeft),
            VectorRow::Shr => VectorShape::Int(pick(
                signed,
                IntOp::ShiftRightLogical,
                IntOp::ShiftRightArithmetic,
            )),
            VectorRow::RotateLeft => VectorShape::Int(IntOp::RotateLeft),
            VectorRow::RotateRight => VectorShape::Int(IntOp::RotateRight),
            VectorRow::Not => VectorShape::Unary(UnaryOp::Not),
            VectorRow::Popcount => VectorShape::Unary(UnaryOp::Popcount),
            VectorRow::Clz => VectorShape::Unary(UnaryOp::LeadingZeros),
            VectorRow::Ctz => VectorShape::Unary(UnaryOp::TrailingZeros),
            VectorRow::Bswap => VectorShape::Unary(UnaryOp::SwapBytes),
            VectorRow::Bitreverse => VectorShape::Unary(UnaryOp::ReverseBits),
            VectorRow::Lt => {
                VectorShape::Compare(pick(signed, Compare::LessUnsigned, Compare::LessSigned))
            }
            VectorRow::Eq => VectorShape::Compare(Compare::Equal),
            VectorRow::Select => VectorShape::Select,
            VectorRow::ReduceAdd => VectorShape::Reduce(ReduceOp::Add),
            VectorRow::ReduceAnd => VectorShape::Reduce(ReduceOp::And),
            VectorRow::ReduceOr => VectorShape::Reduce(ReduceOp::Or),
            VectorRow::ReduceXor => VectorShape::Reduce(ReduceOp::Xor),
            VectorRow::ReduceMin => {
                VectorShape::Reduce(pick(signed, ReduceOp::MinUnsigned, ReduceOp::MinSigned))
            }
            VectorRow::ReduceMax => {
                VectorShape::Reduce(pick(signed, ReduceOp::MaxUnsigned, ReduceOp::MaxSigned))
            }
            VectorRow::LoadLanes => VectorShape::Load { unaligned: true },
            VectorRow::LoadLanesAligned => VectorShape::Load { unaligned: false },
            VectorRow::StoreLanes => VectorShape::Store { unaligned: true },
            VectorRow::StoreLanesAligned => VectorShape::Store { unaligned: false },
        }
    }
}

/// The kind of instruction an operation of `simd.lus` is, with the sign
/// read into it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum VectorShape {
    Splat,
    Extract,
    Insert,
    Shuffle,
    Int(IntOp),
    Unary(UnaryOp),
    Compare(Compare),
    Select,
    Reduce(ReduceOp),
    /// A load of the lanes from cell `i` of an array of integers.
    Load {
        unaligned: bool,
    },
    /// A store of the lanes into cell `i` of an array of integers.
    Store {
        unaligned: bool,
    },
}

/// The operations of `fixed_integers.lus` that are generic in the sign and the
/// width of their operands (`lang.md` 2.12): each is one instruction, which
/// its keys choose.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum IntegerRow {
    /// `fixed_integer_sum(a, b)`: an add marked as one that does not wrap.
    AddExact,
    /// `fixed_integer_difference(a, b)`: a subtract marked as one that does not wrap.
    SubExact,
    /// `fixed_integer_product(a, b)`: a multiply marked as one that does not wrap.
    MulExact,
    /// `fixed_integer_quotient(a, b)`: a divide, unsigned or signed.
    DivExact,
    /// `fixed_integer_remainder(a, b)`: a remainder, unsigned or signed.
    RemExact,
    /// `and(a, b)`.
    And,
    /// `or(a, b)`.
    Or,
    /// `xor(a, b)`.
    Xor,
    /// `shift_left(a, b)`: a shift left.
    Shl,
    /// `shift_right(a, b)`: a shift right, logical or arithmetic.
    Shr,
    /// `lt(a, b)`: a compare, unsigned or signed.
    Lt,
    /// `le(a, b)`: a compare, unsigned or signed.
    Le,
    /// `eq(a, b)`: a compare.
    Eq,
    /// `ne(a, b)`: a compare.
    Ne,
    /// `wrapping_sum(a, b)`: an add.
    AddWrap,
    /// `wrapping_difference(a, b)`: a subtract.
    SubWrap,
    /// `wrapping_product(a, b)`: a multiply.
    MulWrap,
    /// `checked_sum(a, b)`: an add with its overflow flag.
    AddChecked,
    /// `checked_difference(a, b)`: a subtract with its overflow flag.
    SubChecked,
    /// `checked_product(a, b)`: a multiply with its overflow flag.
    MulChecked,
    /// `checked_quotient(a, b)`: the compares of the divisor, and a divide.
    DivChecked,
    /// `checked_remainder(a, b)`: the same compares, and a remainder.
    RemChecked,
    /// `checked_shift_left(a, b)`: a compare of the count, and a shift left.
    ShlChecked,
    /// `checked_shift_right(a, b)`: a compare of the count, and a shift right.
    ShrChecked,
    /// `convert(x)`: the bits at the other width, of a value that fits.
    Convert,
    /// `wrapping_convert(x)`: the bits at the other width, cut or extended by
    /// the sign of the source.
    ConvertWrap,
    /// `checked_convert(x)`: the number at the other type, when it has it.
    ConvertChecked,
    /// `not(a)`: an `xor` with all ones.
    Not,
    /// `count_ones(a)`.
    Popcount,
    /// `count_leading_zeros(a)`: the width at zero.
    Clz,
    /// `count_trailing_zeros(a)`: the width at zero.
    Ctz,
    /// `swap_bytes(a)`.
    Bswap,
    /// `reverse_bits(a)`.
    Bitreverse,
    /// `min(a, b)`, unsigned or signed.
    Min,
    /// `max(a, b)`, unsigned or signed.
    Max,
    /// `rotate_left(a, b)`.
    RotateLeft,
    /// `rotate_right(a, b)`.
    RotateRight,
    /// `wide_product(a, b)`: a multiply at twice the width, in two words.
    MulWide,
    /// `sum_with_carry(a, b, carry)`: two adds with their overflow bits.
    AddCarry,
    /// `difference_with_borrow(a, b, borrow)`: two subtracts with their overflow bits.
    SubBorrow,
}

impl IntegerRow {
    /// Every row, in order.
    pub const ALL: [IntegerRow; 40] = [
        IntegerRow::AddExact,
        IntegerRow::SubExact,
        IntegerRow::MulExact,
        IntegerRow::DivExact,
        IntegerRow::RemExact,
        IntegerRow::And,
        IntegerRow::Or,
        IntegerRow::Xor,
        IntegerRow::Shl,
        IntegerRow::Shr,
        IntegerRow::Lt,
        IntegerRow::Le,
        IntegerRow::Eq,
        IntegerRow::Ne,
        IntegerRow::AddWrap,
        IntegerRow::SubWrap,
        IntegerRow::MulWrap,
        IntegerRow::AddChecked,
        IntegerRow::SubChecked,
        IntegerRow::MulChecked,
        IntegerRow::DivChecked,
        IntegerRow::RemChecked,
        IntegerRow::ShlChecked,
        IntegerRow::ShrChecked,
        IntegerRow::Convert,
        IntegerRow::ConvertWrap,
        IntegerRow::ConvertChecked,
        IntegerRow::Not,
        IntegerRow::Popcount,
        IntegerRow::Clz,
        IntegerRow::Ctz,
        IntegerRow::Bswap,
        IntegerRow::Bitreverse,
        IntegerRow::Min,
        IntegerRow::Max,
        IntegerRow::RotateLeft,
        IntegerRow::RotateRight,
        IntegerRow::MulWide,
        IntegerRow::AddCarry,
        IntegerRow::SubBorrow,
    ];

    /// The extern of the library it is.
    pub fn known(self) -> Known {
        match self {
            IntegerRow::AddExact => Known::FixedIntegersFixedIntegerSum,
            IntegerRow::SubExact => Known::FixedIntegersFixedIntegerDifference,
            IntegerRow::MulExact => Known::FixedIntegersFixedIntegerProduct,
            IntegerRow::DivExact => Known::FixedIntegersFixedIntegerQuotient,
            IntegerRow::RemExact => Known::FixedIntegersFixedIntegerRemainder,
            IntegerRow::And => Known::FixedIntegersAnd,
            IntegerRow::Or => Known::FixedIntegersOr,
            IntegerRow::Xor => Known::FixedIntegersXor,
            IntegerRow::Shl => Known::FixedIntegersShiftLeft,
            IntegerRow::Shr => Known::FixedIntegersShiftRight,
            IntegerRow::Lt => Known::FixedIntegersDecideFixedIntegerLess,
            IntegerRow::Le => Known::FixedIntegersDecideFixedIntegerLessOrEqual,
            IntegerRow::Eq => Known::FixedIntegersDecideFixedIntegerEqual,
            IntegerRow::Ne => Known::FixedIntegersDecideFixedIntegerNotEqual,
            IntegerRow::AddWrap => Known::FixedIntegersWrappingSum,
            IntegerRow::SubWrap => Known::FixedIntegersWrappingDifference,
            IntegerRow::MulWrap => Known::FixedIntegersWrappingProduct,
            IntegerRow::AddChecked => Known::FixedIntegersCheckedSum,
            IntegerRow::SubChecked => Known::FixedIntegersCheckedDifference,
            IntegerRow::MulChecked => Known::FixedIntegersCheckedProduct,
            IntegerRow::DivChecked => Known::FixedIntegersCheckedQuotient,
            IntegerRow::RemChecked => Known::FixedIntegersCheckedRemainder,
            IntegerRow::ShlChecked => Known::FixedIntegersCheckedShiftLeft,
            IntegerRow::ShrChecked => Known::FixedIntegersCheckedShiftRight,
            IntegerRow::Convert => Known::FixedIntegersConvert,
            IntegerRow::ConvertWrap => Known::FixedIntegersWrappingConvert,
            IntegerRow::ConvertChecked => Known::FixedIntegersCheckedConvert,
            IntegerRow::Not => Known::FixedIntegersNot,
            IntegerRow::Popcount => Known::FixedIntegersCountOnes,
            IntegerRow::Clz => Known::FixedIntegersCountLeadingZeros,
            IntegerRow::Ctz => Known::FixedIntegersCountTrailingZeros,
            IntegerRow::Bswap => Known::FixedIntegersSwapBytes,
            IntegerRow::Bitreverse => Known::FixedIntegersReverseBits,
            IntegerRow::Min => Known::FixedIntegersFixedIntegerMinimum,
            IntegerRow::Max => Known::FixedIntegersFixedIntegerMaximum,
            IntegerRow::RotateLeft => Known::FixedIntegersRotateLeft,
            IntegerRow::RotateRight => Known::FixedIntegersRotateRight,
            IntegerRow::MulWide => Known::FixedIntegersWideProduct,
            IntegerRow::AddCarry => Known::FixedIntegersSumWithCarry,
            IntegerRow::SubBorrow => Known::FixedIntegersDifferenceWithBorrow,
        }
    }

    /// What the row is at a sign.
    fn shape(self, signed: bool) -> IntegerShape {
        let exact = match signed {
            true => Wrap::NotSigned,
            false => Wrap::NotUnsigned,
        };
        match self {
            IntegerRow::AddExact => IntegerShape::Op(IntOp::Add(exact)),
            IntegerRow::SubExact => IntegerShape::Op(IntOp::Sub(exact)),
            IntegerRow::MulExact => IntegerShape::Op(IntOp::Mul(exact)),
            IntegerRow::DivExact if signed => IntegerShape::Op(IntOp::DivSigned),
            IntegerRow::DivExact => IntegerShape::Op(IntOp::DivUnsigned),
            IntegerRow::RemExact if signed => IntegerShape::Op(IntOp::RemSigned),
            IntegerRow::RemExact => IntegerShape::Op(IntOp::RemUnsigned),
            IntegerRow::And => IntegerShape::Op(IntOp::And),
            IntegerRow::Or => IntegerShape::Op(IntOp::Or),
            IntegerRow::Xor => IntegerShape::Op(IntOp::Xor),
            IntegerRow::Shl => IntegerShape::Op(IntOp::ShiftLeft),
            IntegerRow::Shr if signed => IntegerShape::Op(IntOp::ShiftRightArithmetic),
            IntegerRow::Shr => IntegerShape::Op(IntOp::ShiftRightLogical),
            IntegerRow::Lt if signed => IntegerShape::Compare(Compare::LessSigned),
            IntegerRow::Lt => IntegerShape::Compare(Compare::LessUnsigned),
            IntegerRow::Le if signed => IntegerShape::Compare(Compare::LessEqualSigned),
            IntegerRow::Le => IntegerShape::Compare(Compare::LessEqualUnsigned),
            IntegerRow::Eq => IntegerShape::Compare(Compare::Equal),
            IntegerRow::Ne => IntegerShape::Compare(Compare::NotEqual),
            IntegerRow::AddWrap => IntegerShape::Op(IntOp::Add(Wrap::May)),
            IntegerRow::SubWrap => IntegerShape::Op(IntOp::Sub(Wrap::May)),
            IntegerRow::MulWrap => IntegerShape::Op(IntOp::Mul(Wrap::May)),
            IntegerRow::AddChecked => IntegerShape::Checked(CheckedOp::Add),
            IntegerRow::SubChecked => IntegerShape::Checked(CheckedOp::Sub),
            IntegerRow::MulChecked => IntegerShape::Checked(CheckedOp::Mul),
            IntegerRow::DivChecked => IntegerShape::Checked(CheckedOp::Div),
            IntegerRow::RemChecked => IntegerShape::Checked(CheckedOp::Rem),
            IntegerRow::ShlChecked => IntegerShape::Checked(CheckedOp::ShiftLeft),
            IntegerRow::ShrChecked => IntegerShape::Checked(CheckedOp::ShiftRight),
            IntegerRow::Convert | IntegerRow::ConvertWrap => IntegerShape::Convert,
            IntegerRow::ConvertChecked => IntegerShape::ConvertChecked,
            IntegerRow::Not => IntegerShape::Unary(UnaryOp::Not),
            IntegerRow::Popcount => IntegerShape::Unary(UnaryOp::Popcount),
            IntegerRow::Clz => IntegerShape::Unary(UnaryOp::LeadingZeros),
            IntegerRow::Ctz => IntegerShape::Unary(UnaryOp::TrailingZeros),
            IntegerRow::Bswap => IntegerShape::Unary(UnaryOp::SwapBytes),
            IntegerRow::Bitreverse => IntegerShape::Unary(UnaryOp::ReverseBits),
            IntegerRow::Min if signed => IntegerShape::Op(IntOp::MinSigned),
            IntegerRow::Min => IntegerShape::Op(IntOp::MinUnsigned),
            IntegerRow::Max if signed => IntegerShape::Op(IntOp::MaxSigned),
            IntegerRow::Max => IntegerShape::Op(IntOp::MaxUnsigned),
            IntegerRow::RotateLeft => IntegerShape::Op(IntOp::RotateLeft),
            IntegerRow::RotateRight => IntegerShape::Op(IntOp::RotateRight),
            IntegerRow::MulWide => IntegerShape::Wide(WideOp::MulWide),
            IntegerRow::AddCarry => IntegerShape::Wide(WideOp::AddCarry),
            IntegerRow::SubBorrow => IntegerShape::Wide(WideOp::SubBorrow),
        }
    }
}

/// What a row of the integers lowers to, at a sign.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum IntegerShape {
    /// Two operands of one type, and a result of it.
    Op(IntOp),
    /// Two operands of one type, and a decision.
    Compare(Compare),
    /// Two operands of one type, and the variant of the result type.
    Checked(CheckedOp),
    /// One operand, and its bits at the type of the result.
    Convert,
    /// One operand, and the variant of the result type.
    ConvertChecked,
    /// One operand, and a result of its type.
    Unary(UnaryOp),
    /// Two or three unsigned operands of one type, and two results of it.
    Wide(WideOp),
}

/// Each extern of the library that is not of the integers, and its row.
const FIXED: [(Known, Row); 49] = [
    (Known::MemoryAllocate, Row::Alloc),
    (Known::MemoryAllocateArray, Row::AllocArray),
    (Known::MemoryResizeArray, Row::Resize),
    (Known::MemoryDeallocate, Row::Free),
    (Known::MemoryDeallocateArray, Row::Free),
    (Known::MemoryDeallocateLibc, Row::Free),
    (Known::MemoryMoveArray, Row::MoveArray),
    (Known::MemoryAlloca, Row::Alloca),
    (Known::MemoryRead, Row::Read),
    (Known::MemoryMoveOut, Row::Read),
    (Known::MemoryWrite, Row::Write),
    (Known::MemoryReadAt, Row::ReadAt),
    (Known::MemoryMoveOutAt, Row::ReadAt),
    (Known::MemoryWriteAt, Row::WriteAt),
    (Known::MemoryIndex, Row::Index),
    (Known::MemorySlice, Row::Slice),
    (Known::EffectsPuts, Row::Puts),
    (Known::EffectsExit, Row::Exit),
    (Known::AtomicLoad, Row::AtomicLoad),
    (Known::AtomicStore, Row::AtomicStore),
    (Known::AtomicCompareExchange, Row::AtomicCompareExchange),
    (Known::AtomicReadModifyWrite, Row::AtomicRmw),
    (Known::AtomicFence, Row::AtomicFence),
    (Known::AtomicSequentialLoad, Row::SeqLoad),
    (Known::AtomicSequentialStore, Row::SeqStore),
    (
        Known::AtomicSequentialCompareExchange,
        Row::SeqCompareExchange,
    ),
    (Known::AtomicSequentialReadModifyWrite, Row::SeqRmw),
    (Known::AtomicRiseLoad, Row::AtomicLoad),
    (Known::AtomicRiseStore, Row::RiseStore),
    (Known::DeviceRead, Row::DeviceRead),
    (Known::DeviceWrite, Row::DeviceWrite),
    (Known::ProphecyResolve, Row::ProphecyResolve),
    (Known::MemoryAddress, Row::Address),
    (Known::MemoryWithAddress, Row::WithAddress),
    (Known::MemoryExpose, Row::Expose),
    (Known::MemoryFromExposed, Row::FromExposed),
    (Known::MemoryDecideAddressEqual, Row::EqRef),
    (Known::MemoryDecideAddressNotEqual, Row::NeRef),
    (Known::MemoryRetype, Row::Same),
    (Known::MemorySizeWord, Row::SizeWord),
    (Known::MemoryAlignWord, Row::AlignWord),
    (Known::BytesNumber, Row::ByteNumber),
    (Known::BytesValue, Row::ByteValue),
    (Known::BytesPack, Row::Whole),
    (Known::BytesUnpack, Row::Whole),
    (Known::BytesCopyBytes, Row::CopyBytes),
    (Known::BytesFreezeBytes, Row::FreezeBytes),
    (Known::ThreadsSpawn, Row::ThreadSpawn),
    (Known::ThreadsJoin, Row::ThreadJoin),
];

impl Row {
    /// Every extern of the table and its row, in order: the fixed ones, then
    /// those of the integers.
    pub fn table() -> impl Iterator<Item = (Known, Row)> {
        FIXED
            .into_iter()
            .chain(
                IntegerRow::ALL
                    .into_iter()
                    .map(|row| (row.known(), Row::Integer(row))),
            )
            .chain(
                FloatOp::ALL
                    .into_iter()
                    .map(|op| (op.known(), Row::Float(op))),
            )
            .chain(
                VectorRow::ALL
                    .into_iter()
                    .map(|row| (row.known(), Row::Vector(row))),
            )
    }
}

/// The C prototype of a definition C calls (`lang.md` 5): the C type of
/// each binder that holds a leaf, and the one of the result. A part that
/// holds a value held in memory crosses through a block, and says where
/// each of its leaves sits there.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Prototype {
    params: Vec<CPart>,
    result: Option<CPart>,
}

/// One part of a C prototype: its C type, and where its leaves sit in its
/// block when it crosses through one.
type CPart = (CType, Option<InMemory>);

impl Prototype {
    /// The export of `func` under `name`, with these C types.
    pub fn export(&self, name: String, func: FuncId) -> Export {
        Export {
            name,
            func,
            params: self.params.iter().map(|(ctype, _)| *ctype).collect(),
            result: self.result.as_ref().map(|(ctype, _)| *ctype),
            at: self.params.iter().map(|(_, held)| held.is_some()).collect(),
            into: self.result.as_ref().is_some_and(|(_, held)| held.is_some()),
        }
    }

    /// True when a part crosses through a block, so that C calls an entry
    /// made for it ([`Externs::export_entry`]).
    fn through_a_block(&self) -> bool {
        self.params
            .iter()
            .chain(self.result.iter())
            .any(|(_, held)| held.is_some())
    }
}

/// One argument of a call of an extern, as the lowering of a body has it.
#[derive(Clone, Debug)]
pub struct ExternArg<'r> {
    /// What the binder is at runtime at this call.
    pub presence: Presence,
    /// The binder's type at this call, evaluated under the instance.
    pub ty: Value<'r>,
    /// The argument itself, when it is a type: `T` of `allocate(T, ..)`. The table
    /// reads nothing else of it, so `None` is fine for any other argument.
    pub value: Option<Value<'r>>,
}

/// A call of an extern in a runtime position, with what the table needs to
/// know of it before any instruction is written.
#[derive(Clone, Copy, Debug)]
pub struct ExternCall<'a, 'r> {
    /// The extern.
    pub extern_id: GlobalId,
    /// Where the call is written, for the errors.
    pub origin: Origin,
    /// How many variables are in scope at the call, for printing a type.
    pub depth: Lvl,
    /// Their names, outermost first, for printing a type.
    pub scope: &'a [Name],
    /// One entry for each binder of the extern, in order.
    pub args: &'a [ExternArg<'r>],
    /// The result type at this call.
    pub result: &'a Value<'r>,
}

/// What a call of an extern lowered to.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Lowered {
    /// The leaves of the result, in order.
    pub leaves: Vec<ValueId>,
    /// The block that is open after the call: the one the call stood in, or
    /// the block where the branches of an allocation meet again.
    pub block: BlockId,
    /// True when the call ended its block, as `exit` does, so nothing may
    /// follow it.
    pub ended: bool,
}

/// A value that crosses to C as the bytes of its struct, since it holds a
/// value held in memory (`lang.md` 5): what a cell of it holds, and where
/// each of its leaves sits there.
#[derive(Clone, PartialEq, Eq, Debug)]
struct InMemory {
    lay: Lay,
    paths: LeafPaths,
}

/// How one operand of a C symbol crosses (`lang.md` 5).
#[derive(Clone, PartialEq, Eq, Debug)]
enum Crosses {
    /// As its leaves, in its C type.
    Leaves(CType),
    /// The value is the address of a block that holds the whole struct,
    /// and C gets a copy of it.
    Block,
    /// The struct is written into a new slot of the frame, each leaf at its
    /// place and a held part copied in, and C gets a copy of the slot.
    Written { lay: Lay, paths: LeafPaths },
}

/// True when the leaves of a value are one address, of a block that holds
/// the whole value: a record or a variant held whole in memory.
fn is_one_block(paths: &LeafPaths) -> bool {
    matches!(paths.as_slice(), [(path, _)] if matches!(path.as_slice(), [Access::Held(_)]))
}

/// How an array held in memory moves in and out of a cell (`lang.md` 5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mover {
    /// Nothing is declared: the value holds none.
    None,
    /// `memcpy`.
    Memcpy(SymbolId),
    /// A loop of volatile accesses, ended by a test whose `Yes` is first.
    Volatile(VariantId),
}

/// What a copy in order carries down a layout.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Walked {
    /// The test that ends each loop.
    test: VariantId,
    /// The cells are at alignment 1.
    unaligned: bool,
    /// The register is where the copy reads, and not where it writes.
    reads_register: bool,
}

/// The table of externs of one program: which extern is which row, and the
/// symbols and variants the table declared in the program.
#[derive(Clone, Default, Debug)]
pub struct Externs {
    /// The externs of the library, by their global.
    rows: BTreeMap<GlobalId, Row>,
    /// Every C symbol declared, by its name.
    symbols: BTreeMap<String, SymbolId>,
    /// The result of a checked operation at each integer type: constructor
    /// 0 holds the value, constructor 1 is the overflow.
    checked: BTreeMap<Ty, VariantId>,
    /// The result of the test of two words or two addresses: constructor 0
    /// when they are equal.
    test: Option<VariantId>,
    /// The block and the entry of the threads of each shape.
    threads: BTreeMap<ThreadShape, (LayoutId, FuncId)>,
    /// The head of the block of a thread, by what its result holds.
    heads: BTreeMap<Lay, LayoutId>,
    /// The machine the program is for, where a type held whole in memory
    /// is laid out.
    target: Option<Target>,
}

/// What the block and the entry of a thread are made of: the fields of the
/// block, and what the code address the thread runs takes and gives back.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct ThreadShape {
    fields: Vec<Lay>,
    params: Vec<Ty>,
    results: Vec<Ty>,
}

/// What a loop that fills a cell needs: see [`Externs::fill`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fill {
    /// The two constructors of a test of two words, `equal` first.
    pub test: VariantId,
    /// `memset`, when it is asked for.
    pub memset: Option<SymbolId>,
}

/// One of the fixed C symbols the table calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fixed {
    Malloc,
    Realloc,
    Free,
    Memmove,
    Memcpy,
    Memset,
    Puts,
    Exit,
}

impl Fixed {
    /// The name and the C types: `malloc(size_t) -> void *`,
    /// `realloc(void *, size_t) -> void *`, `free(void *)`,
    /// `memmove(void *, const void *, size_t) -> void *`, `memcpy` the same,
    /// `memset(void *, int, size_t) -> void *`, `puts(const char *) -> int`,
    /// `exit(int)`.
    fn signature(self) -> (&'static str, Vec<CType>, Option<CType>) {
        let word = CType::Leaf(Ty::I64);
        let address = CType::Leaf(Ty::Ptr);
        let reader = CType::ConstPtr;
        match self {
            Fixed::Malloc => ("malloc", vec![word], Some(address)),
            Fixed::Realloc => ("realloc", vec![address, word], Some(address)),
            Fixed::Free => ("free", vec![address], None),
            Fixed::Memmove => ("memmove", vec![address, reader, word], Some(address)),
            Fixed::Memcpy => ("memcpy", vec![address, reader, word], Some(address)),
            Fixed::Memset => ("memset", vec![address, CType::Int, word], Some(address)),
            Fixed::Puts => ("puts", vec![reader], Some(CType::Int)),
            Fixed::Exit => ("exit", vec![CType::Int], None),
        }
    }
}

impl Externs {
    /// Finds the externs of the library among the globals of the signature,
    /// by the names of the table of the library the signature holds: an
    /// extern of a module of the program is never a row, whatever its name.
    pub fn new<'r>(cx: &Cx<'r>) -> Externs {
        let signature = cx.signature();
        let mut rows = BTreeMap::new();
        for (known, row) in Row::table() {
            let Some(id) = signature.builtins().global(known) else {
                continue;
            };
            let is_extern = signature
                .global(id)
                .is_some_and(|decl| decl.kind == GlobalKind::Extern);
            if is_extern {
                rows.insert(id, row);
            }
        }
        Externs {
            rows,
            ..Externs::default()
        }
    }

    /// Says which machine the program is for.
    pub fn set_target(&mut self, target: Target) {
        self.target = Some(target);
    }

    /// True when the extern is `write` of `memory.lus`: a store of
    /// a whole value into a cell, which a value `[e; n]` may be written by
    /// a loop of stores (`lang.md` 5).
    pub fn is_write(&self, id: GlobalId) -> bool {
        self.row(id) == Some(Row::Write)
    }

    /// What a loop that fills a cell with `[e; n]` needs of the program: the
    /// variant of the test that ends it, and `memset` when the bytes of `e`
    /// are one. `declared` is the extern or the definition that fills it,
    /// at `origin`.
    pub fn fill<'r>(
        &mut self,
        leaves: &mut Leaves<'r>,
        origin: Origin,
        declared: GlobalId,
        memset: bool,
    ) -> Result<Fill, LowerError> {
        let test = self.test_in(leaves, origin)?;
        let memset = match memset {
            true => {
                let (name, params, result) = Fixed::Memset.signature();
                Some(self.declare_in(leaves, (origin, declared), name, params, result)?)
            }
            false => None,
        };
        Ok(Fill { test, memset })
    }

    /// The row of an extern, or `None` when it is a symbol.
    fn row(&self, id: GlobalId) -> Option<Row> {
        self.rows.get(&id).copied()
    }

    /// True when a declared function is a C symbol, and no instruction of
    /// the table.
    pub fn is_symbol(&self, id: GlobalId) -> bool {
        self.row(id).is_none()
    }

    /// The symbol a C name was declared as, if the table declared it.
    pub fn symbol(&self, name: &str) -> Option<SymbolId> {
        self.symbols.get(name).copied()
    }

    /// Decides what a call of an extern lowers to, asking the table of leaves
    /// about its types and declaring the symbols and variants it uses.
    pub fn plan<'r>(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        leaves: &mut Leaves<'r>,
        call: &ExternCall<'_, 'r>,
    ) -> Result<Plan, LowerError> {
        let mut ask = Ask {
            cx,
            levels,
            names,
            leaves,
            call,
        };
        let kind = match self.row(call.extern_id) {
            Some(row) => self.plan_row(&mut ask, row)?,
            None => self.plan_symbol(&mut ask)?,
        };
        Ok(Plan {
            kind,
            origin: call.origin,
            args: call.args.len(),
            operands: in_program(call.args).map(|(index, _)| index).collect(),
        })
    }

    /// The plan of a row of the table.
    fn plan_row<'r>(&mut self, ask: &mut Ask<'_, '_, 'r>, row: Row) -> Result<Kind, LowerError> {
        Ok(match row {
            Row::Read | Row::ReadAt | Row::DeviceRead => {
                let load = ask.load(row == Row::ReadAt, row == Row::DeviceRead)?;
                self.moves(ask, load)?
            }
            Row::Write | Row::WriteAt | Row::DeviceWrite => {
                let store = ask.store(row == Row::WriteAt, row == Row::DeviceWrite)?;
                self.moves(ask, store)?
            }
            Row::ProphecyResolve => Kind::Nothing,
            Row::Index | Row::Slice => Kind::Cell {
                of: ask.cell_lay()?,
                range: row == Row::Slice,
            },
            Row::Alloc | Row::AllocArray => {
                let answer = ask.answer(Ty::Ptr)?;
                let lay = ask.element_lay()?;
                let malloc = self.fixed(ask, Fixed::Malloc)?;
                let test = self.test(ask)?;
                let checked = match row {
                    Row::AllocArray => Some(self.checked_of(ask, Ty::I64)?),
                    _ => None,
                };
                Kind::Alloc(Alloc {
                    lay,
                    malloc,
                    test,
                    checked,
                    answer,
                })
            }
            Row::Resize => Kind::Resize(Resize {
                lay: ask.element_lay()?,
                malloc: self.fixed(ask, Fixed::Malloc)?,
                realloc: self.fixed(ask, Fixed::Realloc)?,
                free: self.fixed(ask, Fixed::Free)?,
                test: self.test(ask)?,
                checked: self.checked_of(ask, Ty::I64)?,
                // The error holds the tokens of the block that stays and no
                // address.
                answer: ask.answer(Ty::Ptr)?,
            }),
            Row::Free => Kind::Free {
                free: self.fixed(ask, Fixed::Free)?,
            },
            Row::MoveArray => Kind::MoveArray {
                lay: ask.element_lay()?,
                memmove: self.fixed(ask, Fixed::Memmove)?,
            },
            Row::Alloca => Kind::Alloca {
                of: ask.element_lay()?,
            },
            Row::Puts => Kind::Puts {
                puts: self.fixed(ask, Fixed::Puts)?,
            },
            Row::Exit => Kind::Exit {
                exit: self.fixed(ask, Fixed::Exit)?,
            },
            Row::AtomicLoad => match ask.orders()?[..] {
                [order] if order.of_a_read() => Kind::AtomicLoad { order },
                _ => return Err(ask.not_admitted()),
            },
            Row::AtomicStore => match ask.orders()?[..] {
                [order] if order.of_a_write() => Kind::AtomicStore { order },
                _ => return Err(ask.not_admitted()),
            },
            Row::AtomicCompareExchange => match ask.orders()?[..] {
                [success, failure] if failure.of_a_read() => Kind::AtomicExchange {
                    success,
                    failure,
                    dec: ask.found_and_decision()?,
                },
                _ => return Err(ask.not_admitted()),
            },
            Row::AtomicRmw => match ask.orders()?[..] {
                [order] => Kind::AtomicArith {
                    op: ask.rmw_op()?,
                    order,
                },
                _ => return Err(ask.not_admitted()),
            },
            Row::AtomicFence => match ask.orders()?[..] {
                [order] if order.of_a_fence() => Kind::Fence { order },
                _ => return Err(ask.not_admitted()),
            },
            // An instruction over a sequential cell takes no order: it is
            // the instruction at `seq_cst`, in the order of the accesses of
            // sequential cells (`lang.md` 4.10 and 5).
            Row::SeqLoad => Kind::AtomicLoad {
                order: Order::SequentialCell,
            },
            Row::SeqStore => Kind::AtomicStore {
                order: Order::SequentialCell,
            },
            Row::SeqCompareExchange => Kind::AtomicExchange {
                success: Order::SequentialCell,
                failure: Order::SequentialCell,
                dec: ask.found_and_decision()?,
            },
            Row::SeqRmw => Kind::AtomicArith {
                op: ask.rmw_op()?,
                order: Order::SequentialCell,
            },
            Row::RiseStore => match ask.orders()?[..] {
                [order @ (Order::Release | Order::Sequential)] => Kind::AtomicStore { order },
                _ => return Err(ask.not_admitted()),
            },
            Row::Address => Kind::Address,
            Row::WithAddress => Kind::WithAddress,
            Row::Expose => Kind::Expose,
            Row::FromExposed => Kind::FromExposed,
            Row::EqRef => Kind::Equal {
                dec: ask.decision()?,
                same: true,
            },
            Row::NeRef => Kind::Equal {
                dec: ask.decision()?,
                same: false,
            },
            Row::ByteNumber => Kind::ByteOf,
            Row::ByteValue => Kind::NumberOf,
            Row::Same => Kind::Same,
            Row::SizeWord => Kind::Word(ask.layout_number(Known::MemorySize)?),
            Row::AlignWord => Kind::Word(ask.layout_number(Known::MemoryAlign)?),
            Row::Whole => Kind::Whole,
            Row::CopyBytes => Kind::CopyBytes {
                memcpy: self.fixed(ask, Fixed::Memcpy)?,
            },
            Row::FreezeBytes => Kind::FreezeBytes {
                test: self.test(ask)?,
            },
            Row::Integer(row) => self.plan_integer(ask, row)?,
            Row::Float(op) => Kind::Float(self.plan_float(ask, op)?),
            Row::Vector(row) => Kind::Vector(plan_vector(ask, row)?),
            Row::ThreadSpawn => Kind::Spawn(self.plan_spawn(ask)?),
            Row::ThreadJoin => {
                let result = ask.element()?;
                let lay = ask.sized_lay(ask.call.depth, &result)?;
                let paths = ask.cell_paths(lay.as_ref())?;
                // A held array of the result is copied out of the block into
                // a new slot of the joining frame, since the block is freed.
                let copy = match holds_held(&paths) {
                    true => Mover::Memcpy(self.fixed(ask, Fixed::Memcpy)?),
                    false => Mover::None,
                };
                let head = match lay {
                    Some(lay) => Some(self.thread_head(ask, lay)?),
                    None => None,
                };
                Kind::Join {
                    head,
                    paths,
                    free: self.fixed(ask, Fixed::Free)?,
                    copy,
                }
            }
        })
    }

    /// A load or a store with what moves an array held in memory in the
    /// value declared (`lang.md` 5): `memcpy`, or for a register of the
    /// hardware a loop of one volatile access for each leaf, in order, since
    /// `memcpy` is no volatile access.
    fn moves<'r>(&mut self, ask: &mut Ask<'_, '_, 'r>, mut kind: Kind) -> Result<Kind, LowerError> {
        if let Kind::Load {
            paths,
            volatile,
            copy,
            ..
        }
        | Kind::Store {
            paths,
            volatile,
            copy,
            ..
        } = &mut kind
            && holds_held(paths)
        {
            *copy = match volatile {
                true => Mover::Volatile(self.test(ask)?),
                false => Mover::Memcpy(self.fixed(ask, Fixed::Memcpy)?),
            };
        }
        Ok(kind)
    }

    /// The plan of a row of the integers: the instruction its keys choose,
    /// on the arguments in the program that are integers.
    fn plan_integer<'r>(
        &mut self,
        ask: &mut Ask<'_, '_, 'r>,
        row: IntegerRow,
    ) -> Result<Kind, LowerError> {
        let operands = ask.integer_operands()?;
        let (signs, widths) = ask.integer_keys()?;
        let agree = |found: bool| match found {
            true => Ok(()),
            false => Err(LowerError::Internal {
                origin: ask.call.origin,
                what: "the keys of an operation on integers are not those of its operands",
            }),
        };
        let &[(signed, ty), ref rest @ ..] = operands.as_slice() else {
            return Err(ask.internal("an operation on integers with no integer in the program"));
        };
        let shape = row.shape(signed);
        if let IntegerShape::Convert | IntegerShape::ConvertChecked = shape {
            agree(rest.is_empty() && signs.contains(&signed) && widths.contains(&ty))?;
            // The sign of the type it goes to is the other one, when the
            // call names two.
            let to_signed = signs.iter().copied().find(|sign| *sign != signed);
            let to_signed = to_signed.unwrap_or(signed);
            if shape == IntegerShape::Convert {
                let result = *ask.call.result;
                let &[to] = ask.leaves_of(&result)?.as_slice() else {
                    return Err(ask.internal("the result of a conversion is not one integer"));
                };
                agree(to.is_integer() && widths.contains(&to))?;
                return Ok(Kind::Convert {
                    from: ty,
                    signed,
                    to,
                });
            }
            let (answer, to) = ask.answer_of_an_integer()?;
            agree(widths.contains(&to))?;
            return Ok(Kind::ConvertChecked {
                from: (ty, signed),
                to: (to, to_signed),
                checked: self.checked_of(ask, to)?,
                answer,
            });
        }
        if let IntegerShape::Unary(op) = shape {
            agree(rest.is_empty() && signs == [signed] && widths == [ty])?;
            return Ok(Kind::IntUnary { op, ty });
        }
        if let IntegerShape::Wide(op) = shape {
            // Unsigned only: the width is the one key.
            let count = if op.carries() { 2 } else { 1 };
            let same = rest.iter().all(|other| *other == (false, ty));
            agree(!signed && rest.len() == count && same && signs.is_empty() && widths == [ty])?;
            return Ok(Kind::IntWide { op, ty });
        }
        let &[second] = rest else {
            return Err(ask.internal("an operation on integers that does not take two of them"));
        };
        agree(second == (signed, ty) && signs == [signed] && widths == [ty])?;
        Ok(match shape {
            IntegerShape::Op(op) => Kind::Int { op, ty },
            IntegerShape::Compare(op) => Kind::IntCompare {
                op,
                ty,
                dec: ask.decision()?,
            },
            IntegerShape::Checked(op) => Kind::IntChecked {
                op,
                signed,
                ty,
                checked: self.checked_of(ask, ty)?,
                answer: ask.answer(ty)?,
            },
            IntegerShape::Convert
            | IntegerShape::ConvertChecked
            | IntegerShape::Unary(_)
            | IntegerShape::Wide(_) => {
                return Err(ask.internal("an operation that was not planned as one"));
            }
        })
    }

    /// The plan of a row of the floats: the instruction its operation and the
    /// types of its operands choose. A float type is its precision, which
    /// is a key, and the integer type of a conversion is named by its sign
    /// and its width, which are keys too (`lang.md` 2.15).
    fn plan_float<'r>(
        &mut self,
        ask: &mut Ask<'_, '_, 'r>,
        op: FloatOp,
    ) -> Result<FloatPlan, LowerError> {
        let mut operands = Vec::new();
        for (_, arg) in in_program(ask.call.args) {
            let ty = arg.ty;
            match ask.leaves_of(&ty)?.as_slice() {
                [one] => operands.push(*one),
                _ => {
                    return Err(
                        ask.internal("an operand of an operation on floats is not one leaf")
                    );
                }
            }
        }
        let result = *ask.call.result;
        let results = ask.leaves_of(&result)?;
        let (signs, widths) = ask.integer_keys()?;
        let float = |ty: &Ty| ty.is_float();
        let wrong =
            |ask: &Ask<'_, '_, '_>| ask.internal("an operation on floats of other operands");
        Ok(match (op, operands.as_slice(), results.as_slice()) {
            (FloatOp::ToBits, [from], [to]) if from.float_bits() == Some(*to) => {
                FloatPlan::Bitcast {
                    from: *from,
                    to: *to,
                }
            }
            (FloatOp::FromBits, [from], [to]) if to.float_bits() == Some(*from) => {
                FloatPlan::Bitcast {
                    from: *from,
                    to: *to,
                }
            }
            (FloatOp::Negate | FloatOp::Abs, [ty], [out]) if float(ty) && out == ty => {
                let op = match op {
                    FloatOp::Negate => SignOp::Negate,
                    _ => SignOp::Abs,
                };
                FloatPlan::Sign { op, ty: *ty }
            }
            (
                FloatOp::Sum
                | FloatOp::Difference
                | FloatOp::Product
                | FloatOp::Quotient
                | FloatOp::SquareRoot
                | FloatOp::FusedMultiplyAdd,
                _,
                [out],
            ) if float(out) && operands.iter().all(|operand| operand == out) => {
                let op = match op {
                    FloatOp::Sum => FloatArith::Add,
                    FloatOp::Difference => FloatArith::Sub,
                    FloatOp::Product => FloatArith::Mul,
                    FloatOp::Quotient => FloatArith::Div,
                    FloatOp::SquareRoot => FloatArith::Sqrt,
                    _ => FloatArith::Fma,
                };
                if operands.len() != op.operands() {
                    return Err(wrong(ask));
                }
                FloatPlan::Arith { op, ty: *out }
            }
            (FloatOp::Copysign, [ty, other], [out]) if float(ty) && other == ty && out == ty => {
                FloatPlan::Sign {
                    op: SignOp::CopySign,
                    ty: *ty,
                }
            }
            (
                FloatOp::IsNegative
                | FloatOp::IsNan
                | FloatOp::IsInfinite
                | FloatOp::IsZero
                | FloatOp::IsSubnormal,
                [ty],
                _,
            ) if float(ty) => {
                let test = match op {
                    FloatOp::IsNegative => FloatTest::Negative,
                    FloatOp::IsNan => FloatTest::Nan,
                    FloatOp::IsInfinite => FloatTest::Infinite,
                    FloatOp::IsZero => FloatTest::Zero,
                    _ => FloatTest::Subnormal,
                };
                FloatPlan::Test {
                    test,
                    ty: *ty,
                    dec: ask.decision()?,
                }
            }
            (
                FloatOp::Less | FloatOp::LessEqual | FloatOp::Equal | FloatOp::NotEqual,
                [ty, other],
                _,
            ) if float(ty) && other == ty => {
                let op = match op {
                    FloatOp::Less => FloatCompare::Less,
                    FloatOp::LessEqual => FloatCompare::LessEqual,
                    FloatOp::NotEqual => FloatCompare::NotEqual,
                    _ => FloatCompare::Equal,
                };
                FloatPlan::Compare {
                    op,
                    ty: *ty,
                    dec: ask.decision()?,
                }
            }
            (FloatOp::ToInteger, [from], [to])
                if float(from) && to.is_integer() && widths.as_slice() == [*to] =>
            {
                let &[signed] = signs.as_slice() else {
                    return Err(wrong(ask));
                };
                FloatPlan::ToInt {
                    from: *from,
                    to: *to,
                    signed,
                }
            }
            (FloatOp::FromInteger, [from], [to])
                if from.is_integer() && float(to) && widths.as_slice() == [*from] =>
            {
                let &[signed] = signs.as_slice() else {
                    return Err(wrong(ask));
                };
                FloatPlan::ToFloat {
                    from: *from,
                    signed,
                    to: *to,
                }
            }
            (FloatOp::ToPrecision, [from], [to]) if float(from) && float(to) => {
                FloatPlan::Precision {
                    from: *from,
                    to: *to,
                }
            }
            _ => return Err(wrong(ask)),
        })
    }

    /// The plan of `spawn(S, R, state, run)`: the layout of the block of the
    /// thread, the entry the thread starts at, and the `Result` of the call.
    fn plan_spawn<'r>(&mut self, ask: &mut Ask<'_, '_, 'r>) -> Result<Spawn, LowerError> {
        let state_ty = ask.element()?;
        let state = ask.leaves_of(&state_ty)?;
        let state_lay = ask.sized_lay(ask.call.depth, &state_ty)?;
        let state_paths = ask.cell_paths(state_lay.as_ref())?;
        let code = ask.code_of_run()?;
        // What `run` takes in the program is the state: its thread is
        // erased, and its `Host` and its `Mask` are tokens.
        if code.params != state {
            return Err(ask.internal("what a thread runs does not take its state alone"));
        }
        let result_paths = ask.cell_paths(code.result_lay.as_ref())?;
        // A `Result` that gives back a state holding a held array is held
        // whole: it is made in a new slot (`lang.md` 5).
        let answered = *ask.call.result;
        let held_answer = match ask.leaves_of(&answered)?.as_slice() {
            [Ty::Ptr] => {
                let lay = ask.lay_of(&answered)?;
                let target = self
                    .target
                    .ok_or_else(|| ask.internal("a thread spawned for no machine"))?;
                held_parts(ask.leaves, lay, target, ask.call.origin)?
            }
            _ => None,
        };
        let (ok, error) =
            match &held_answer {
                Some(parts)
                    if parts.ctors.len() == 2
                        && parts.ctors.first().is_some_and(|ok| {
                            ok.iter().map(|(_, ty, _)| *ty).collect::<Vec<_>>() == [Ty::Ptr]
                        }) =>
                {
                    let error = parts
                        .ctors
                        .get(1)
                        .map(|fields| fields.iter().map(|(_, ty, _)| *ty).collect::<Vec<_>>())
                        .unwrap_or_default();
                    if error.len() != state.len() {
                        return Err(ask
                            .internal("the result of an external is not the variant it declares"));
                    }
                    let answer = Answer {
                        variant: parts.memory,
                        held: 0,
                        empty: 1,
                    };
                    (answer, state.clone())
                }
                Some(_) => {
                    return Err(
                        ask.internal("the result of an external is not the variant it declares")
                    );
                }
                None => match ask.result_ctors()? {
                    (id, ctors)
                        if ctors.len() == 2
                            && ctors.first().is_some_and(|ok| ok.as_slice() == [Ty::Ptr])
                            && ctors.get(1) == Some(&state) =>
                    {
                        (
                            Answer {
                                variant: id,
                                held: 0,
                                empty: 1,
                            },
                            state.clone(),
                        )
                    }
                    _ => {
                        return Err(ask
                            .internal("the result of an external is not the variant it declares"));
                    }
                },
            };
        // A held array of the state is copied into the block, and out of
        // the operand into the `Result` where no thread is made.
        let copy = match holds_held(&state_paths) {
            true => Mover::Memcpy(self.fixed(ask, Fixed::Memcpy)?),
            false => Mover::None,
        };
        if error.len() != state_paths.len() {
            return Err(ask.internal("a state with other leaves than its cell holds"));
        }
        // The handle, then the result, which `join` finds knowing `R` alone,
        // then the code address and the state.
        let mut fields = vec![Lay::Leaf(Ty::I64)];
        let mut next = 1u32;
        let mut place = |fields: &mut Vec<Lay>, lay: Option<Lay>| {
            lay.map(|lay| {
                fields.push(lay);
                let number = next;
                next = next.saturating_add(1);
                number
            })
        };
        let result_field = place(&mut fields, code.result_lay.clone());
        let run_field = place(&mut fields, Some(Lay::Leaf(Ty::Code))).unwrap_or(0);
        let state_field = place(&mut fields, state_lay);
        let shape = ThreadShape {
            fields,
            params: code.params.clone(),
            results: code.results.clone(),
        };
        let (block, entry) = match self.threads.get(&shape) {
            Some(found) => *found,
            None => {
                let block = declare_struct(ask, "thread", &shape.fields)?;
                let entry = build_entry(
                    ask,
                    &Entry {
                        block,
                        run_field,
                        state: state_field.map(|field| (field, state_paths.clone())),
                        result: result_field.map(|field| (field, result_paths)),
                        params: code.params,
                        results: code.results,
                    },
                )?;
                self.threads.insert(shape, (block, entry));
                (block, entry)
            }
        };
        Ok(Spawn {
            block,
            run_field,
            state_field,
            state_paths,
            entry,
            malloc: self.fixed(ask, Fixed::Malloc)?,
            free: self.fixed(ask, Fixed::Free)?,
            test: self.test(ask)?,
            answer: ok,
            held_answer,
            copy,
        })
    }

    /// The head of the block of a thread as `join` reads it: the handle,
    /// then the result.
    fn thread_head<'r>(
        &mut self,
        ask: &mut Ask<'_, '_, 'r>,
        result: Lay,
    ) -> Result<LayoutId, LowerError> {
        if let Some(id) = self.heads.get(&result) {
            return Ok(*id);
        }
        let fields = [Lay::Leaf(Ty::I64), result.clone()];
        let id = declare_struct(ask, "thread_head", &fields)?;
        self.heads.insert(result, id);
        Ok(id)
    }

    /// The plan of an extern that is not in the table: a C symbol named as
    /// the extern is declared, taking one C type for each argument that
    /// holds a leaf and giving back the C type of the result (`lang.md` 5).
    /// One that holds a code address is LUS6011, and one that holds a
    /// vector LUS6015.
    /// An erased argument and a token cross as nothing. A struct that holds
    /// a value held in memory crosses as its bytes in a block, and comes
    /// back into a new slot of the frame.
    fn plan_symbol<'r>(&mut self, ask: &mut Ask<'_, '_, 'r>) -> Result<Kind, LowerError> {
        let (name, kind) = ask
            .cx
            .signature()
            .global(ask.call.extern_id)
            .map(|decl| (decl.name, decl.kind))
            .ok_or_else(|| ask.internal("a call names an external the signature does not have"))?;
        if kind != GlobalKind::Extern {
            return Err(
                ask.internal("the table of externals was asked about a global that is no external")
            );
        }
        // The symbol written after `=`, or the name (`lang.md` 2.2).
        let symbol = ask.cx.signature().c_symbol(ask.call.extern_id);
        let name = (ask.names)(symbol.unwrap_or(name));
        let variadic = ask.cx.signature().variadic(ask.call.extern_id);
        let wrong = |wrong| LowerError::Variadic {
            origin: ask.call.origin,
            declared: ask.call.extern_id,
            wrong,
        };
        // What is written after `...` is passed to C, all of it. A binder
        // the checker added for a `_` there is not written, and is erased.
        if let Some(fixed) = variadic {
            let implicit = added_binders(ask.cx, ask.names, ask.call.extern_id);
            let nothing = ask
                .call
                .args
                .iter()
                .enumerate()
                .skip(fixed as usize)
                .filter(|(index, _)| !implicit.get(*index).copied().unwrap_or(false))
                .find(|(_, arg)| !arg.presence.exists());
            if let Some((index, _)) = nothing {
                return Err(wrong(VariadicWrong::Nothing(index)));
            }
        }
        let mut params = Vec::new();
        let mut ctypes = Vec::new();
        let mut fixed_count = None;
        let mut copy = Mover::None;
        for (operand, (index, arg)) in in_program(ask.call.args).enumerate() {
            let tail = variadic.is_some_and(|fixed| index >= fixed as usize);
            if tail && fixed_count.is_none() {
                fixed_count = Some(u32::try_from(ctypes.len()).unwrap_or(u32::MAX));
            }
            if !arg.presence.exists() {
                continue;
            }
            let Some(ctype) = ask.ctype(&arg.ty)? else {
                if tail {
                    return Err(wrong(VariadicWrong::Nothing(index)));
                }
                continue;
            };
            let program = ask.leaves.builder().program();
            if tail && !passes_unpromoted(ctype) {
                return Err(wrong(match ctype {
                    CType::Struct(_) => VariadicWrong::Struct(index),
                    CType::Leaf(Ty::F32) => VariadicWrong::Single(index),
                    _ => VariadicWrong::Promoted(index),
                }));
            }
            if variadic.is_some() && !tail && !is_c_scalar(program, ctype) {
                return Err(wrong(VariadicWrong::FixedStruct));
            }
            let crosses = match ask.in_memory(&arg.ty)? {
                Some(InMemory { lay, paths }) if !is_one_block(&paths) => {
                    copy = Mover::Memcpy(self.fixed(ask, Fixed::Memcpy)?);
                    Crosses::Written { lay, paths }
                }
                Some(_) => Crosses::Block,
                None => Crosses::Leaves(ctype),
            };
            ctypes.push(ctype);
            params.push((operand, crosses));
        }
        // A call that passes nothing after `...` has every C type fixed.
        if variadic.is_some() && fixed_count.is_none() {
            fixed_count = Some(u32::try_from(ctypes.len()).unwrap_or(u32::MAX));
        }
        let result = ask.ctype(ask.call.result)?;
        let into = match result {
            Some(_) => ask.in_memory(ask.call.result)?,
            None => None,
        };
        let program = ask.leaves.builder().program();
        if variadic.is_some() {
            if fixed_count.unwrap_or(0) == 0 {
                return Err(wrong(VariadicWrong::NoFixed));
            }
            if result.is_some_and(|ctype| !is_c_scalar(program, ctype)) {
                return Err(wrong(VariadicWrong::FixedStruct));
            }
        }
        if ctypes
            .iter()
            .chain(result.iter())
            .any(|ctype| holds_code(program, *ctype))
        {
            return Err(LowerError::CodeToC {
                origin: ask.call.origin,
                declared: ask.call.extern_id,
            });
        }
        if ctypes
            .iter()
            .chain(result.iter())
            .any(|ctype| holds_vector(program, *ctype))
        {
            return Err(LowerError::VectorToC {
                origin: ask.call.origin,
                declared: ask.call.extern_id,
            });
        }
        // The symbol is declared with what stands before `...`; each call
        // passes its own after it (`lang.md` 5).
        if let Some(fixed) = fixed_count {
            ctypes.truncate(fixed as usize);
        }
        let symbol = self.declare(ask, &name, ctypes, variadic.is_some(), result)?;
        Ok(Kind::Symbol {
            symbol,
            params,
            into,
            copy,
        })
    }

    /// The C prototype of a definition C calls, read as the prototype of a
    /// symbol is: one C type for each binder that holds a leaf, and the C
    /// type of the result (`lang.md` 5). `call` holds the binders and the
    /// result of the definition, and names it where an extern stands.
    ///
    /// `None` when the definition has no C type: it takes or gives back an
    /// array by value, which C passes none of, or a code address, which C
    /// would call with its own convention, or a struct of more leaves than
    /// cross that holds no value held in memory.
    pub fn prototype<'r>(
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        leaves: &mut Leaves<'r>,
        call: &ExternCall<'_, 'r>,
    ) -> Result<Option<Prototype>, LowerError> {
        let mut ask = Ask {
            cx,
            levels,
            names,
            leaves,
            call,
        };
        let mut params = Vec::new();
        for arg in call.args {
            if arg.presence != Presence::Leaves {
                continue;
            }
            match ask.crossing(&arg.ty)? {
                Some(Some(part)) => params.push(part),
                Some(None) => {}
                None => return Ok(None),
            }
        }
        let Some(result) = ask.crossing(call.result)? else {
            return Ok(None);
        };
        Ok(Some(Prototype { params, result }))
    }

    /// The function an export calls: `func` itself, or, where a part of the
    /// prototype crosses through a block, an entry that reads the struct C
    /// handed over in its block, a held part being its place there, calls
    /// `func`, and writes the result into the block C passed for it, a held
    /// part of it copied there by `func` as into the slot of any caller
    /// (`lang.md` 5). Gives the role of each parameter of the function.
    pub fn export_entry<'r>(
        leaves: &mut Leaves<'r>,
        origin: Origin,
        func: FuncId,
        prototype: &Prototype,
    ) -> Result<(FuncId, Vec<Role>), LowerError> {
        if !prototype.through_a_block() {
            return Ok((func, Vec::new()));
        }
        let internal = |what: &'static str| LowerError::Internal { origin, what };
        let refused = |_: BuildError| internal("the runtime IR refused the entry of an export");
        let builder = leaves.builder_mut();
        let program = builder.program();
        let function = program
            .function(func)
            .ok_or_else(|| internal("an export of a function the program does not hold"))?;
        let name = format!("{}_dexport", function.name);
        // `func` is declared and not yet lowered: what it takes is read off
        // the prototype, as the verifier checks the export of it.
        let gives = function.results.clone();
        // What the entry takes for each part of the prototype: the leaves
        // `func` takes for it, or the address of its block.
        let mut params = Vec::new();
        let mut roles = Vec::new();
        for (ctype, held) in &prototype.params {
            match held {
                Some(_) => {
                    params.push(Ty::Ptr);
                    roles.push(Role::Held);
                }
                None => {
                    let own = program
                        .ctype_leaves(*ctype)
                        .ok_or_else(|| internal("a C type of an export has no leaves"))?;
                    roles.extend(std::iter::repeat_n(Role::Other, own.len()));
                    params.extend(own);
                }
            }
        }
        // The block C passes for the result. `func` takes a slot for each
        // held part of its result after its arguments, and gives back the
        // other leaves.
        let into = match &prototype.result {
            Some((_, Some(InMemory { paths, .. }))) => {
                params.push(Ty::Ptr);
                roles.push(Role::Other);
                Some(paths)
            }
            _ => None,
        };
        let results = match into {
            Some(_) => Vec::new(),
            None => gives,
        };
        let entry = builder.declare_function(&name, results).map_err(refused)?;
        let mut body = builder.open(entry).map_err(refused)?;
        let (_, values) = body.block(builder.program(), &params).map_err(refused)?;
        let mut out = Emit {
            program: builder.program(),
            body: &mut body,
            operands: Vec::new(),
            origin,
        };
        let mut values = values.as_slice();
        let mut args = Vec::new();
        for (ctype, held) in &prototype.params {
            let taken = match held {
                Some(_) => 1,
                None => out.program.ctype_leaves(*ctype).map_or(0, |own| own.len()),
            };
            let (own, after) = values
                .split_at_checked(taken)
                .ok_or_else(|| internal("an entry has fewer parameters than it was given"))?;
            values = after;
            match (held, own) {
                (Some(InMemory { paths, .. }), [block]) => {
                    args.extend(out.load_leaves(*block, paths)?);
                }
                (Some(_), _) => return Err(internal("a block that is not one address")),
                (None, _) => args.extend_from_slice(own),
            }
        }
        match (into, values) {
            (Some(paths), [block]) => {
                let mut kept = Vec::new();
                for (path, ty) in paths {
                    match held_at(path) {
                        Some(_) => args.push(out.leaf_address(*block, path)?),
                        None => kept.push((path.clone(), *ty)),
                    }
                }
                let returned = out.op(Op::Call { func, args })?;
                out.store_leaves(*block, &kept, &returned, Mover::None)?;
                out.end(End::Return(Vec::new()))?;
            }
            (None, []) => {
                let returned = out.op(Op::Call { func, args })?;
                out.end(End::Return(returned))?;
            }
            _ => return Err(internal("an entry has other parameters than it was given")),
        }
        builder.define(body).map_err(refused)?;
        Ok((entry, roles))
    }

    /// The symbol of one of the fixed C functions, declared the first time.
    fn fixed<'r>(
        &mut self,
        ask: &mut Ask<'_, '_, 'r>,
        which: Fixed,
    ) -> Result<SymbolId, LowerError> {
        let (name, params, result) = which.signature();
        self.declare(ask, name, params, false, result)
    }

    /// Declares a C symbol once for the program. A second declaration with
    /// other C types is refused, even when they differ by a `const` alone, or
    /// by `...`: C has one prototype for a name. What a call passes after
    /// `...` is no part of it.
    fn declare<'r>(
        &mut self,
        ask: &mut Ask<'_, '_, 'r>,
        name: &str,
        params: Vec<CType>,
        variadic: bool,
        result: Option<CType>,
    ) -> Result<SymbolId, LowerError> {
        let at = (ask.call.origin, ask.call.extern_id);
        self.declare_with(ask.leaves, at, name, (params, variadic), result)
    }

    /// The same, for the extern `declared` called at `origin`, or the
    /// definition whose body asks for the symbol.
    fn declare_in<'r>(
        &mut self,
        leaves: &mut Leaves<'r>,
        at: (Origin, GlobalId),
        name: &str,
        params: Vec<CType>,
        result: Option<CType>,
    ) -> Result<SymbolId, LowerError> {
        self.declare_with(leaves, at, name, (params, false), result)
    }

    /// The same, with where `...` stands among the parameters, if anywhere.
    fn declare_with<'r>(
        &mut self,
        leaves: &mut Leaves<'r>,
        (origin, declared): (Origin, GlobalId),
        name: &str,
        (params, variadic): (Vec<CType>, bool),
        result: Option<CType>,
    ) -> Result<SymbolId, LowerError> {
        if let Some(id) = self.symbols.get(name).copied() {
            let found = leaves.builder().program().symbol(id);
            let same = |symbol: &crate::rir::Symbol| {
                symbol.params == params && symbol.variadic == variadic && symbol.result == result
            };
            if found.is_some_and(same) {
                return Ok(id);
            }
            let first = found
                .map(|symbol| (symbol.params.clone(), symbol.result))
                .unwrap_or_default();
            let was = found.is_some_and(|symbol| symbol.variadic);
            return Err(LowerError::SymbolHasTwoTypes {
                origin,
                declared,
                symbol: name.to_string(),
                first,
                second: (params, result),
                variadic: [was, variadic],
            });
        }
        let internal = |what| LowerError::Internal { origin, what };
        if !is_name(name) {
            return Err(internal("an external has a name that is no C symbol"));
        }
        let id = leaves
            .builder_mut()
            .symbol_with(name, params, variadic, result)
            .map_err(|_| internal("the runtime IR refused what the table of externals declared"))?;
        self.symbols.insert(name.to_string(), id);
        Ok(id)
    }

    /// `memmove`, which writes an array held in memory into a slot it may
    /// come from (`lang.md` 5), declared once for the program. `declared` is
    /// the definition whose body writes one, at `origin`.
    pub fn memmove<'r>(
        &mut self,
        leaves: &mut Leaves<'r>,
        origin: Origin,
        declared: GlobalId,
    ) -> Result<SymbolId, LowerError> {
        let (name, params, result) = Fixed::Memmove.signature();
        self.declare_in(leaves, (origin, declared), name, params, result)
    }

    /// `memcpy`, which moves an array held in memory (`lang.md` 5),
    /// declared once for the program. `declared` is the definition whose
    /// body moves one, at `origin`.
    pub fn memcpy<'r>(
        &mut self,
        leaves: &mut Leaves<'r>,
        origin: Origin,
        declared: GlobalId,
    ) -> Result<SymbolId, LowerError> {
        let (name, params, result) = Fixed::Memcpy.signature();
        self.declare_in(leaves, (origin, declared), name, params, result)
    }

    /// The variant a checked operation at an integer type gives back. The
    /// sign is in the instruction, so the two signs of one width share it.
    fn checked_of<'r>(
        &mut self,
        ask: &mut Ask<'_, '_, 'r>,
        ty: Ty,
    ) -> Result<VariantId, LowerError> {
        if let Some(id) = self.checked.get(&ty) {
            return Ok(*id);
        }
        let name = match ty {
            Ty::I8 => "i8_checked",
            Ty::I16 => "i16_checked",
            Ty::I32 => "i32_checked",
            _ => "u64_checked",
        };
        let ctors = vec![
            CtorDef {
                name: "value".to_string(),
                fields: vec![ty],
                memory: None,
            },
            CtorDef {
                name: "overflow".to_string(),
                fields: Vec::new(),
                memory: None,
            },
        ];
        let id = declare_variant(ask, name, ctors)?;
        self.checked.insert(ty, id);
        Ok(id)
    }

    /// The variant the test of two words or two addresses gives back.
    fn test<'r>(&mut self, ask: &mut Ask<'_, '_, 'r>) -> Result<VariantId, LowerError> {
        self.test_in(ask.leaves, ask.call.origin)
    }

    /// The same, asked at `origin`.
    fn test_in<'r>(
        &mut self,
        leaves: &mut Leaves<'r>,
        origin: Origin,
    ) -> Result<VariantId, LowerError> {
        if let Some(id) = self.test {
            return Ok(id);
        }
        let ctors = vec![
            CtorDef {
                name: "equal".to_string(),
                fields: Vec::new(),
                memory: None,
            },
            CtorDef {
                name: "differ".to_string(),
                fields: Vec::new(),
                memory: None,
            },
        ];
        let id = declare_variant_in(leaves, origin, "ptr_test", ctors)?;
        self.test = Some(id);
        Ok(id)
    }
}

/// Declares a variant of the table's own under a name that no variant or
/// struct of the program has, appending `_N` while it is taken.
fn declare_variant<'r>(
    ask: &mut Ask<'_, '_, 'r>,
    base: &str,
    ctors: Vec<CtorDef>,
) -> Result<VariantId, LowerError> {
    declare_variant_in(ask.leaves, ask.call.origin, base, ctors)
}

/// The same, asked at `origin`.
fn declare_variant_in<'r>(
    leaves: &mut Leaves<'r>,
    origin: Origin,
    base: &str,
    ctors: Vec<CtorDef>,
) -> Result<VariantId, LowerError> {
    let builder = leaves.builder_mut();
    let number = builder.program().variants.len();
    let mut name = base.to_string();
    while type_name_taken(builder, &name) {
        name = format!("{name}_{number}");
    }
    builder
        .variant(&name, ctors)
        .map_err(|_| LowerError::Internal {
            origin,
            what: "the runtime IR refused what the table of externals declared",
        })
}

/// Declares a struct of the table's own under a name that no variant or
/// struct of the program has: `base`, or `base_N`. A name the lowering gives
/// a record is rewritten so that no `_` of it stands before a digit.
fn declare_struct<'r>(
    ask: &mut Ask<'_, '_, 'r>,
    base: &str,
    fields: &[Lay],
) -> Result<LayoutId, LowerError> {
    let builder = ask.leaves.builder_mut();
    let mut name = base.to_string();
    let mut number = 0u32;
    while type_name_taken(builder, &name) {
        number = number.saturating_add(1);
        name = format!("{base}_{number}");
    }
    builder
        .struct_layout(&name, fields)
        .map_err(|error| ask.built(&error))
}

/// What the entry of a thread reads of its block.
struct Entry {
    /// The struct of the block.
    block: LayoutId,
    /// The field that holds the code address.
    run_field: u32,
    /// The field that holds the state, and where each leaf of it sits.
    state: Option<(u32, LeafPaths)>,
    /// The field that holds the result, and where each leaf of it sits.
    result: Option<(u32, LeafPaths)>,
    /// What the code address takes.
    params: Vec<Ty>,
    /// What it gives back.
    results: Vec<Ty>,
}

/// Builds the function a thread starts at: it takes the address of its
/// block, loads the state, calls the code address the block holds with it,
/// and stores what that gave where `join` reads it (`lang.md` 5).
fn build_entry<'r>(ask: &mut Ask<'_, '_, 'r>, entry: &Entry) -> Result<FuncId, LowerError> {
    let origin = ask.call.origin;
    let internal = |what: &'static str| LowerError::Internal { origin, what };
    let refused = |_: BuildError| internal("the runtime IR refused the entry of a thread");
    let builder = ask.leaves.builder_mut();
    // No function the lowering names has a `_` before a letter other than
    // `d`: its names are rewritten.
    let mut name = "thread_entry".to_string();
    let mut number = 0u32;
    while builder
        .program()
        .functions
        .iter()
        .any(|function| function.name == name)
    {
        number = number.saturating_add(1);
        name = format!("thread_entry_{number}");
    }
    let func = builder
        .declare_function(&name, Vec::new())
        .map_err(refused)?;
    let mut body = builder.open(func).map_err(refused)?;
    let (_, params) = body.block(builder.program(), &[Ty::Ptr]).map_err(refused)?;
    let [block] = params.as_slice() else {
        return Err(internal("a block has other parameters than it was given"));
    };
    let mut out = Emit {
        program: builder.program(),
        body: &mut body,
        operands: Vec::new(),
        origin,
    };
    let run_at = out.value(Op::FieldAddr {
        base: *block,
        of: entry.block,
        field: entry.run_field,
    })?;
    let run = out.value(Op::Load {
        from: run_at,
        ty: Ty::Code,
        volatile: false,
        unaligned: false,
    })?;
    let mut state = Vec::new();
    if let Some((field, paths)) = &entry.state {
        let at = out.value(Op::FieldAddr {
            base: *block,
            of: entry.block,
            field: *field,
        })?;
        state = out.load_leaves(at, paths)?;
    }
    // A held array of the result goes back in a slot the caller passes
    // after the arguments (`lang.md` 5): here its place in the block, where
    // `join` reads it.
    let mut params = entry.params.clone();
    let mut results = entry.results.clone();
    let mut args = state;
    let mut kept = Vec::new();
    let mut result_at = None;
    if let Some((field, paths)) = &entry.result
        && holds_held(paths)
    {
        let at = out.value(Op::FieldAddr {
            base: *block,
            of: entry.block,
            field: *field,
        })?;
        result_at = Some(at);
        let mut left = Vec::with_capacity(results.len());
        for ((path, ty), leaf) in paths.iter().zip(&results) {
            match held_at(path) {
                Some(_) => {
                    params.push(Ty::Ptr);
                    args.push(out.leaf_address(at, path)?);
                }
                None => {
                    left.push(*leaf);
                    kept.push((path.clone(), *ty));
                }
            }
        }
        results = left;
    }
    let returned = out.op(Op::CallCode {
        code: run,
        params,
        results,
        args,
    })?;
    match (result_at, &entry.result) {
        (Some(at), _) => out.store_leaves(at, &kept, &returned, Mover::None)?,
        (None, Some((field, paths))) => {
            let at = out.value(Op::FieldAddr {
                base: *block,
                of: entry.block,
                field: *field,
            })?;
            out.store_leaves(at, paths, &returned, Mover::None)?;
        }
        (None, None) => {}
    }
    out.end(End::Return(Vec::new()))?;
    builder.define(body).map_err(refused)?;
    Ok(func)
}

/// True when a variant or a struct of the program has this name: the two
/// share one namespace in the text form.
fn type_name_taken(builder: &Builder, name: &str) -> bool {
    let program = builder.program();
    program.variants.iter().any(|variant| variant.name == name)
        || program.layouts.iter().any(|layout| layout.name == name)
}

/// The binders of a call that are in the program, with the number of each
/// among all its binders: the operands of a row, in order.
/// For each binder of the type of a global, whether the checker added it
/// for a `_` and the program did not write it: such a binder is named `_`.
fn added_binders<'r>(cx: &Cx<'r>, names: &dyn Fn(Name) -> String, global: GlobalId) -> Vec<bool> {
    let store = cx.store();
    cx.signature()
        .global(global)
        .and_then(|decl| store.term(decl.ty))
        .and_then(|ty| match ty {
            lus_term::term::Term::Pi(binders, _, _) => store.telescope(binders),
            _ => None,
        })
        .map(|binders| {
            binders
                .iter()
                .map(|binder| names(binder.name) == "_")
                .collect()
        })
        .unwrap_or_default()
}

fn in_program<'a, 'r>(
    args: &'a [ExternArg<'r>],
) -> impl Iterator<Item = (usize, &'a ExternArg<'r>)> {
    args.iter()
        .enumerate()
        .filter(|(_, arg)| arg.presence != Presence::Erased)
}

/// What planning one call reads.
struct Ask<'a, 'c, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    names: &'a dyn Fn(Name) -> String,
    leaves: &'a mut Leaves<'r>,
    call: &'a ExternCall<'c, 'r>,
}

impl<'r> Ask<'_, '_, 'r> {
    /// An error that only a defect of the compiler can give.
    fn internal(&self, what: &'static str) -> LowerError {
        LowerError::Internal {
            origin: self.call.origin,
            what,
        }
    }

    /// The error of the builder refusing what the table asked of it.
    fn built(&self, _error: &BuildError) -> LowerError {
        self.internal("the runtime IR refused what the table of externals declared")
    }

    /// The error of the table of leaves about a type: LUS6002 when the type
    /// has no layout, and a defect of the compiler otherwise.
    fn leaf_error(&mut self, error: LeafError, ty: &Value<'r>) -> LowerError {
        match error {
            LeafError::NoLayout(why) => no_layout(
                self.cx,
                self.names,
                (self.call.depth, self.call.scope),
                self.call.origin,
                ty,
                why,
            ),
            LeafError::Core(_) => self.internal("the core refused a type an external names"),
            LeafError::Build(_) => self.internal("the runtime IR refused the layout of a type"),
            LeafError::Internal(what) => self.internal(what),
            // A type deeper than the walk goes is a limit of the compiler
            // (`lang.md` section 8, LUS9002), not a defect of it.
            LeafError::TooDeep => LowerError::TooDeep {
                origin: self.call.origin,
            },
            // No value lists more leaves than a value lists: an array or a
            // record past it is held in memory (`lang.md` 5).
            LeafError::TooMany => self
                .internal("a value of more leaves than a value lists that is not held in memory"),
        }
    }

    fn leaves_of(&mut self, ty: &Value<'r>) -> Result<Vec<Ty>, LowerError> {
        let found = self
            .leaves
            .leaves_of(self.cx, self.levels, self.names, self.call.depth, ty);
        found.map_err(|error| self.leaf_error(error, ty))
    }

    /// Where a value of a type that crosses to C sits in memory, when it
    /// holds a value held in memory (`lang.md` 5): C reads and writes the
    /// bytes of the struct, and such a value is not its bytes. `None` when
    /// it crosses as its leaves.
    fn in_memory(&mut self, ty: &Value<'r>) -> Result<Option<InMemory>, LowerError> {
        let lay = self.lay_of(ty)?;
        let paths = leaf_paths(self.leaves, &lay, self.call.origin)?;
        Ok(holds_held(&paths).then_some(InMemory { lay, paths }))
    }

    fn lay_of(&mut self, ty: &Value<'r>) -> Result<Lay, LowerError> {
        let found = self
            .leaves
            .lay_of(self.cx, self.levels, self.names, self.call.depth, ty);
        found.map_err(|error| self.leaf_error(error, ty))
    }

    /// The leaves of a type that stands under `depth` variables.
    fn leaves_under(&mut self, depth: Lvl, ty: &Value<'r>) -> Result<Vec<Ty>, LowerError> {
        let found = self
            .leaves
            .leaves_of(self.cx, self.levels, self.names, depth, ty);
        found.map_err(|error| self.leaf_error(error, ty))
    }

    /// What a cell of a type under `depth` variables holds, or `None` when
    /// the type has no size and a cell of it takes no byte.
    fn sized_lay(&mut self, depth: Lvl, ty: &Value<'r>) -> Result<Option<Lay>, LowerError> {
        let found = self
            .leaves
            .lay_of(self.cx, self.levels, self.names, depth, ty);
        match found {
            Ok(lay) => Ok(Some(lay)),
            Err(LeafError::NoLayout(NoLayout::NoSize)) => Ok(None),
            Err(error) => Err(self.leaf_error(error, ty)),
        }
    }

    /// What the function a thread runs, the last operand of `spawn`, takes
    /// and gives back in the program, as a call through it is lowered, and
    /// what a cell of its result holds.
    fn code_of_run(&mut self) -> Result<Code, LowerError> {
        let ty = in_program(self.call.args)
            .last()
            .map(|(_, arg)| arg.ty)
            .ok_or_else(|| self.internal("an argument of an external is missing"))?;
        let forced = force(self.cx, ty)
            .map_err(|_| self.internal("an argument of an external whose type is no type"))?;
        let Value::Pi(pi, _) = forced else {
            return Err(self.internal("a thread runs a value that is no function"));
        };
        let origin = self.call.origin;
        let depth = self.call.depth;
        let fields = open_fields(self.cx, self.levels, pi.telescope, pi.env, depth)
            .map_err(|error| super::erase::core_error(origin, error))?;
        let above = fields
            .last()
            .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)));
        let fresh: Vec<Value> = fields.iter().map(|field| Value::var(field.level)).collect();
        let mut params = Vec::new();
        for field in &fields {
            if field.presence == Presence::Leaves {
                params.extend(self.leaves_under(above, &field.ty)?);
            }
        }
        let result = close_body(self.cx, &pi, &fresh, 0)
            .map_err(|error| super::erase::core_error(origin, error))?;
        let results = self.leaves_under(above, &result)?;
        let result_lay = self.sized_lay(above, &result)?;
        Ok(Code {
            params,
            results,
            result_lay,
        })
    }

    /// The `T` of the call: its first argument, given as a value.
    fn element(&self) -> Result<Value<'r>, LowerError> {
        self.call
            .args
            .first()
            .and_then(|arg| arg.value)
            .ok_or_else(|| self.internal("the type argument of an external is not given"))
    }

    /// `size(T)` or `align(T)` of `memory.lus`, by `known`, at the type
    /// argument of the call, as the checker computes it from the table of
    /// layouts (`lang.md` 5): the number `size_word` and `align_word` owe by
    /// their equation. The type is closed at an instance, so it computes
    /// where it has a layout. One that has none at the instance, as
    /// `Array(u64, natural(count))` with `count` a value that runs, is LUS6002
    /// at the call, as it is wherever the build lays a type out.
    fn layout_number(&mut self, known: Known) -> Result<u64, LowerError> {
        let element = self.element()?;
        self.sized_lay(self.call.depth, &element)
            .map_err(|error| match error {
                LowerError::NoLayout {
                    origin,
                    ty,
                    why: NoLayout::LengthRuns(length),
                    ty_text,
                    why_text,
                } => LowerError::NoLayout {
                    origin,
                    ty,
                    why: NoLayout::SizeRuns(length),
                    ty_text,
                    why_text,
                },
                other => other,
            })?;
        let origin = self.call.origin;
        let fail = |error| core_error(origin, error);
        let Some(id) = self.cx.signature().builtins().global(known) else {
            return Err(self.internal("the size or the alignment of a type is not declared"));
        };
        let head = self.cx.store_mut().add(Term::own_global(id), origin);
        let head = eval(self.cx, &Env::empty(), head).map_err(fail)?;
        let applied = apply(self.cx, head, self.cx.region().run(vec![element])).map_err(fail)?;
        match force(self.cx, applied).map_err(fail)? {
            Value::Nat(number) => u64::try_from(&*number)
                .map_err(|_| self.internal("a size or an alignment past 64 bits")),
            _ => Err(self.internal("the size or the alignment of a closed type does not compute")),
        }
    }

    /// What a place of `T` holds in memory, or `None` when `T` has no size and
    /// a place of it takes no byte.
    fn element_lay(&mut self) -> Result<Option<Lay>, LowerError> {
        let element = self.element()?;
        if self.leaves_of(&element)?.is_empty() {
            return Ok(None);
        }
        self.lay_of(&element).map(Some)
    }

    /// What a cell of `T` holds in memory, read from the shape of `T` alone,
    /// or `None` when `T` has no size and a cell of it takes no byte.
    fn cell_lay(&mut self) -> Result<Option<Lay>, LowerError> {
        let element = self.element()?;
        let found = self
            .leaves
            .lay_of(self.cx, self.levels, self.names, self.call.depth, &element);
        match found {
            Ok(lay) => Ok(Some(lay)),
            Err(LeafError::NoLayout(NoLayout::NoSize)) => Ok(None),
            Err(error) => Err(self.leaf_error(error, &element)),
        }
    }

    /// Where each leaf of a value of `T` sits in a cell of it: none when
    /// `T` has no size.
    fn cell_paths(&mut self, lay: Option<&Lay>) -> Result<LeafPaths, LowerError> {
        match lay {
            Some(lay) => leaf_paths(self.leaves, lay, self.call.origin),
            None => Ok(Vec::new()),
        }
    }

    /// A read of a cell of `T` at the address of the first operand, or,
    /// when `indexed`, at the cell of the array there that the second
    /// operand names. `volatile` says the cell is a register of the
    /// hardware.
    fn load(&mut self, indexed: bool, volatile: bool) -> Result<Kind, LowerError> {
        let of = self.cell_lay()?;
        let paths = self.cell_paths(of.as_ref())?;
        Ok(Kind::Load {
            indexed,
            of,
            paths,
            volatile,
            copy: Mover::None,
        })
    }

    /// A write of the last operand into a cell of `T`, found as a read
    /// finds it.
    fn store(&mut self, indexed: bool, volatile: bool) -> Result<Kind, LowerError> {
        let of = self.cell_lay()?;
        let paths = self.cell_paths(of.as_ref())?;
        Ok(Kind::Store {
            indexed,
            of,
            paths,
            volatile,
            copy: Mover::None,
        })
    }

    /// The decision variant of the call's result: a `Decision` is one leaf.
    fn decision(&mut self) -> Result<VariantId, LowerError> {
        let result = *self.call.result;
        match self.leaves_of(&result)?.as_slice() {
            [Ty::Variant(id)] => Ok(*id),
            _ => Err(self.internal("the result of a comparison is not one variant")),
        }
    }

    /// The result of `compare_exchange`: the word found, then its `Decision`,
    /// which is one tag.
    fn found_and_decision(&mut self) -> Result<VariantId, LowerError> {
        let result = *self.call.result;
        match self.leaves_of(&result)?.as_slice() {
            [Ty::I64, Ty::Variant(id)] => Ok(*id),
            _ => {
                Err(self
                    .internal("the result of a compare and exchange is not a word and one variant"))
            }
        }
    }

    /// The orders the keys of the call name, in order: each a constructor
    /// of `MemoryOrder` of `atomic.lus`, closed at every instance (`lang.md` 2.15
    /// and 4.10). A key is erased, so no other binder is read.
    fn orders(&mut self) -> Result<Vec<Order>, LowerError> {
        let mut orders = Vec::new();
        for arg in self.call.args {
            let (Presence::Erased, Some(value)) = (arg.presence, &arg.value) else {
                continue;
            };
            let forced = force(self.cx, *value)
                .map_err(|_| self.internal("a key of an atomic instruction is no value"))?;
            let Value::Ctor(ctor, fields, ..) = forced else {
                continue;
            };
            let name = self
                .cx
                .signature()
                .ctor(ctor)
                .map(|decl| (self.names)(decl.name))
                .ok_or_else(|| self.internal("a key names a constructor the signature lacks"))?;
            let order = match name.as_str() {
                "Relaxed" => Order::Relaxed,
                "Acquire" => Order::Acquire,
                "Release" => Order::Release,
                "AcquireRelease" => Order::AcquireRelease,
                "Sequential" => Order::Sequential,
                _ => continue,
            };
            if !fields.is_empty() {
                return Err(self.internal("an order with fields"));
            }
            orders.push(order);
        }
        Ok(orders)
    }

    /// The operation the key `op` of an update in place names: a
    /// constructor of `ReadModifyWrite` of `atomic.lus`, closed at every instance
    /// (`lang.md` 2.15 and 4.10), and the one key of the call that is no
    /// order.
    fn rmw_op(&mut self) -> Result<Rmw, LowerError> {
        for arg in self.call.args {
            let (Presence::Erased, Some(value)) = (arg.presence, &arg.value) else {
                continue;
            };
            let forced = force(self.cx, *value)
                .map_err(|_| self.internal("a key of an atomic instruction is no value"))?;
            let Value::Ctor(ctor, fields, ..) = forced else {
                continue;
            };
            let name = self
                .cx
                .signature()
                .ctor(ctor)
                .map(|decl| (self.names)(decl.name))
                .ok_or_else(|| self.internal("a key names a constructor the signature lacks"))?;
            let Some(op) = Rmw::ALL.into_iter().find(|op| name == op.constructor()) else {
                continue;
            };
            if !fields.is_empty() {
                return Err(self.internal("an operation with fields"));
            }
            return Ok(op);
        }
        Err(self.internal("an update in place with no operation"))
    }

    /// The error of an atomic instruction whose orders are not those it
    /// admits. The checker refuses an order its instruction does not
    /// admit, so one that reaches here is a defect.
    fn not_admitted(&self) -> LowerError {
        self.internal("an atomic instruction at an order it does not admit")
    }

    /// The operands of the call, each an integer: whether its type is
    /// signed, and its width.
    fn integer_operands(&mut self) -> Result<Vec<(bool, Ty)>, LowerError> {
        let mut found = Vec::new();
        for (_, arg) in in_program(self.call.args) {
            let integer = self
                .leaves
                .integer_of(self.cx, self.levels, self.names, &arg.ty);
            match integer {
                Ok(Some(integer)) => found.push(integer),
                Ok(None) => {
                    return Err(self.internal("an operation on integers takes other than integers"));
                }
                Err(error) => return Err(self.leaf_error(error, &arg.ty)),
            }
        }
        Ok(found)
    }

    /// The keys of the call that are a sign or a width of `fixed_integers.lus`,
    /// each list in the order the call gives them. A key is closed at every
    /// instance (`lang.md` 2.15).
    fn integer_keys(&mut self) -> Result<(Vec<bool>, Vec<Ty>), LowerError> {
        let (mut signs, mut widths) = (Vec::new(), Vec::new());
        for arg in self.call.args {
            let Some(value) = &arg.value else {
                continue;
            };
            let key = integer_key(self.cx, self.names, value)
                .map_err(|_| self.internal("a key of an operation on integers is no value"))?;
            match key {
                Some(IntegerKey::Sign(signed)) => signs.push(signed),
                Some(IntegerKey::Width(ty)) => widths.push(ty),
                None => {}
            }
        }
        Ok((signs, widths))
    }

    /// The variant of the call's result that holds one integer in one
    /// constructor and nothing in the other, and the type of that integer.
    fn answer_of_an_integer(&mut self) -> Result<(Answer, Ty), LowerError> {
        let (_, ctors) = self.result_ctors()?;
        let held = ctors.iter().find_map(|fields| match fields.as_slice() {
            [ty] if ty.is_integer() => Some(*ty),
            _ => None,
        });
        match held {
            Some(ty) => Ok((self.answer(ty)?, ty)),
            None => Err(self.internal("the result of an external is not the variant it declares")),
        }
    }

    /// The variant of the call's result that holds one leaf of type `held`
    /// in one constructor and nothing in the other: the `some` of an
    /// `Option`, the `Ok` of a `Result` whose error is a proof.
    fn answer(&mut self, held: Ty) -> Result<Answer, LowerError> {
        let (id, ctors) = self.result_ctors()?;
        let find = |fields: &[Ty]| {
            ctors
                .iter()
                .position(|found| found.as_slice() == fields)
                .and_then(|place| u32::try_from(place).ok())
        };
        match (ctors.len(), find(&[held]), find(&[])) {
            (2, Some(held), Some(empty)) => Ok(Answer {
                variant: id,
                held,
                empty,
            }),
            _ => Err(self.internal("the result of an external is not the variant it declares")),
        }
    }

    /// The variant of the call's result and the leaves of each constructor.
    fn result_ctors(&mut self) -> Result<(VariantId, Vec<Vec<Ty>>), LowerError> {
        let result = *self.call.result;
        let [Ty::Variant(id)] = self.leaves_of(&result)?[..] else {
            return Err(self.internal("the result of an external is not the variant it declares"));
        };
        let program = self.leaves.builder().program();
        let def = program
            .variant(id)
            .ok_or_else(|| self.internal("a variant the program does not have"))?;
        Ok((
            id,
            def.ctors.iter().map(|ctor| ctor.fields.clone()).collect(),
        ))
    }

    /// The C type a value of a type crosses as when C calls the program,
    /// with where its leaves sit in its block when it holds a value held in
    /// memory: `Some(None)` when it has no leaf and nothing crosses, and
    /// `None` when it has no C type.
    fn crossing(&mut self, ty: &Value<'r>) -> Result<Option<Option<CPart>>, LowerError> {
        if self.leaves_of(ty)?.is_empty() {
            return Ok(Some(None));
        }
        let lay = self.lay_of(ty)?;
        let mut held = &lay;
        while let Lay::Unaligned(of) = held {
            held = of;
        }
        if matches!(held, Lay::Array { .. }) {
            return Ok(None);
        }
        let Some(ctype) = self.ctype(ty)? else {
            return Ok(Some(None));
        };
        let held = self.in_memory(ty)?;
        let program = self.leaves.builder().program();
        // A struct that crosses through a block is never taken apart into
        // its leaves, so it may have more than a struct lists.
        let fits = match held {
            Some(_) => !holds_code(program, ctype) && !holds_vector(program, ctype),
            None => crosses(program, ctype),
        };
        Ok(fits.then_some(Some((ctype, held))))
    }

    /// The C type of a value of a type, or `None` when it has no leaf.
    fn ctype(&mut self, ty: &Value<'r>) -> Result<Option<CType>, LowerError> {
        if self.leaves_of(ty)?.is_empty() {
            return Ok(None);
        }
        // A signed integer crosses with its sign: the C ABI extends one
        // narrower than a register by it.
        let integer = self.leaves.integer_of(self.cx, self.levels, self.names, ty);
        if let Some((true, width)) = integer.map_err(|error| self.leaf_error(error, ty))? {
            return Ok(Some(CType::Signed(width)));
        }
        // A value at alignment 1 is the same value: C takes it as it takes
        // any other of its type.
        let lay = self.lay_of(ty)?;
        let mut held = &lay;
        while let Lay::Unaligned(of) = held {
            held = of;
        }
        Ok(Some(match held {
            Lay::Leaf(leaf) | Lay::Bounded { of: leaf, .. } => CType::Leaf(*leaf),
            Lay::Struct(id) => CType::Struct(*id),
            Lay::Array { .. } | Lay::Unaligned(_) => {
                return Err(LowerError::ArrayToC {
                    origin: self.call.origin,
                    declared: self.call.extern_id,
                });
            }
        }))
    }
}

/// A function value as a call through it sees it.
struct Code {
    /// The leaves it takes.
    params: Vec<Ty>,
    /// The leaves it gives back.
    results: Vec<Ty>,
    /// What a cell of its result holds, or `None` when it has no size.
    result_lay: Option<Lay>,
}

/// The plan of `spawn`. Its operands are the state, when it is in the
/// program, and the function the thread runs.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Spawn {
    /// The struct of the block of the thread.
    block: LayoutId,
    /// The field of the block that holds the code address.
    run_field: u32,
    /// The field that holds the state, or `None` when it has no size.
    state_field: Option<u32>,
    /// Where each leaf of the state sits in its field.
    state_paths: LeafPaths,
    /// The function the thread starts at.
    entry: FuncId,
    malloc: SymbolId,
    free: SymbolId,
    /// The variant of the test of an address against null and of a status
    /// against zero.
    test: VariantId,
    /// The `Result`: `held` is `Ok` with the handle, `empty` is `Error`
    /// with the state.
    answer: Answer,
    /// The `Result` when it is held whole in memory, for a state that holds
    /// a held array (`lang.md` 5).
    held_answer: Option<HeldParts>,
    /// How a held array of the state is copied.
    copy: Mover,
}

/// A variant of two constructors, one that holds the value and one that
/// holds nothing or the fallback, with the numbers of both.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Answer {
    variant: VariantId,
    held: u32,
    empty: u32,
}

/// The plan of `allocate` and `allocate_array`.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Alloc {
    /// What one cell holds, or `None` when it has no size.
    lay: Option<Lay>,
    malloc: SymbolId,
    /// The variant of the test of the address against null.
    test: VariantId,
    /// The variant of the checked product, for an array, whose one operand
    /// counts its cells.
    checked: Option<VariantId>,
    answer: Answer,
}

/// The plan of `resize_array`, whose operands are the block to resize and
/// the count of the cells it is to hold.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Resize {
    /// What one cell holds, or `None` when it has no size.
    lay: Option<Lay>,
    /// `malloc`, for a new size of zero bytes.
    malloc: SymbolId,
    realloc: SymbolId,
    /// `free`, for the old block once a block of zero bytes replaced it.
    free: SymbolId,
    test: VariantId,
    checked: VariantId,
    /// The `Result`: `Ok` with the new address, `Error` with nothing.
    answer: Answer,
}

/// What a call of an extern lowers to, decided with every id it needs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Plan {
    kind: Kind,
    origin: Origin,
    /// How many arguments the call has, binders of every mark counted.
    args: usize,
    /// The binders of the call that are in the program, in order: its
    /// operands.
    operands: Vec<usize>,
}

/// The instruction an operation on floats lowers to, with every type it
/// names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FloatPlan {
    /// `to_bits` and `from_bits`: the same bits at the other type.
    Bitcast { from: Ty, to: Ty },
    /// `negate`, `absolute` and `copy_sign`.
    Sign { op: SignOp, ty: Ty },
    /// `sum`, `difference`, `product`, `quotient`, `square_root` and
    /// `fused_multiply_add`.
    Arith { op: FloatArith, ty: Ty },
    /// A test of the class or of the sign.
    Test {
        test: FloatTest,
        ty: Ty,
        dec: VariantId,
    },
    /// A comparison of two floats.
    Compare {
        op: FloatCompare,
        ty: Ty,
        dec: VariantId,
    },
    /// `to_integer`.
    ToInt { from: Ty, to: Ty, signed: bool },
    /// `from_integer`.
    ToFloat { from: Ty, signed: bool, to: Ty },
    /// `to_precision`: `fpext` or `fptrunc`, or nothing to the type of the
    /// operand.
    Precision { from: Ty, to: Ty },
}

/// The plan of a row of `simd.lus`: the instruction its operation, the sign
/// among its keys and the types of its operands choose. The width and the
/// count are in the vector type of an operand or of the result, and the sign
/// is the key of type `Sign`; `select` has two, the mask's and its
/// operands', and reads neither (`lang.md` 2.15). `shuffle` has two counts,
/// of its operands and of its result, and its indices are a key.
fn plan_vector(ask: &mut Ask<'_, '_, '_>, row: VectorRow) -> Result<VectorShapePlan, LowerError> {
    let wrong = |ask: &Ask<'_, '_, '_>| ask.internal("an operation on vectors of other operands");
    // The vector type is read off the keys and not off the result, whose
    // statement of each lane is costly to compare and says nothing of it.
    let (signs, widths) = ask.integer_keys()?;
    let mut counts = Vec::new();
    let mut masks = Vec::new();
    for arg in ask.call.args {
        let Some(value) = &arg.value else {
            continue;
        };
        if let Some(lanes) = lus_core::simd::lanes_at(ask.cx, value, 0)
            .map_err(|_| ask.internal("a key of an operation on vectors is no value"))?
        {
            counts.push(lanes.count());
        } else if row == VectorRow::Shuffle
            && let Some(mask) = indices_of(ask.cx, value)
                .map_err(|_| ask.internal("the indices of a shuffle are no value"))?
        {
            masks.push(mask);
        }
    }
    let lane = match widths.as_slice() {
        [lane] => *lane,
        _ => return Err(wrong(ask)),
    };
    let (count, result_count, mask) = match (row, counts.as_slice(), masks.as_mut_slice()) {
        (VectorRow::Shuffle, [count, out], [mask]) => (*count, *out, std::mem::take(mask)),
        (VectorRow::Shuffle, _, _) => return Err(wrong(ask)),
        (_, [count], []) => (*count, *count, Vec::new()),
        _ => return Err(wrong(ask)),
    };
    let (Some(ty), Some(out)) = (
        VectorTy::new(lane, count),
        VectorTy::new(lane, result_count),
    ) else {
        return Err(wrong(ask));
    };
    let signed = match (row, signs.as_slice()) {
        (VectorRow::Select, [_, _]) => false,
        (_, [signed]) => *signed,
        _ => return Err(wrong(ask)),
    };
    let shape = row.shape(signed);
    let mut operands = Vec::new();
    for (_, arg) in in_program(ask.call.args) {
        let arg_ty = arg.ty;
        match ask.leaves_of(&arg_ty)?.as_slice() {
            [one] => operands.push(*one),
            _ => return Err(ask.internal("an operand of an operation on vectors is not one leaf")),
        }
    }
    let whole = Ty::Vector(ty);
    let takes: &[Ty] = match shape {
        VectorShape::Splat => &[lane],
        VectorShape::Extract => &[whole, Ty::I64],
        VectorShape::Insert => &[whole, Ty::I64, lane],
        VectorShape::Shuffle | VectorShape::Int(_) | VectorShape::Compare(_) => &[whole, whole],
        VectorShape::Unary(_) | VectorShape::Reduce(_) => &[whole],
        VectorShape::Select => &[whole, whole, whole],
        VectorShape::Load { .. } => &[Ty::Ptr, Ty::I64],
        VectorShape::Store { .. } => &[Ty::Ptr, Ty::I64, whole],
    };
    if operands != takes {
        return Err(wrong(ask));
    }
    let fits = mask.len() == out.count() as usize && mask.iter().all(|at| *at < 2 * count);
    if shape == VectorShape::Shuffle && !fits {
        return Err(ask.internal("the indices of a shuffle do not fit its vectors"));
    }
    Ok(VectorShapePlan {
        shape,
        ty,
        out,
        mask,
    })
}

/// The indices of a shuffle: the closed array of `u32` its key holds, as a
/// list of literals or of full cells, or `[e; n]`; `None` for any other
/// value.
fn indices_of<'r>(cx: &Cx<'r>, value: &Value<'r>) -> Result<Option<Vec<u32>>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(cons), Some(nil), Some(init)) = (
        builtins.ctor(Known::PreludeListPrepend),
        builtins.ctor(Known::PreludeListNil),
        builtins.ctor(Known::PreludeContentInitialized),
    ) else {
        return Ok(None);
    };
    let index = |item: &Value<'r>| -> Result<Option<u32>, CoreError> {
        let item = match force(cx, *item)? {
            Value::Ctor(found, held, ..) if found == init => match held.as_ref() {
                [_, inner] | [inner] => force(cx, *inner)?,
                _ => return Ok(None),
            },
            other => other,
        };
        Ok(item
            .as_integer()
            .and_then(|(_, bits)| u32::try_from(bits).ok()))
    };
    let seen = force(cx, *value)?;
    if let Some((id, args)) = seen.call()
        && builtins.global(Known::PreludeReplicate) == Some(id)
        && let [_, Value::Nat(count), item] = args
    {
        let (Ok(count), Some(item)) = (usize::try_from(&**count), index(item)?) else {
            return Ok(None);
        };
        return Ok(Some(vec![item; count]));
    }
    let mut indices = Vec::new();
    let mut at = seen;
    // A key holds at most 64 indices, one for each lane of the result.
    for _ in 0..=64 {
        let (ctor, args) = match at {
            Value::Ctor(ctor, args, ..) => (ctor, args),
            _ => return Ok(None),
        };
        if ctor == nil {
            return Ok(Some(indices));
        }
        if ctor != cons {
            return Ok(None);
        }
        let (item, rest) = match args.as_ref() {
            [_, item, rest] | [item, rest] => (*item, *rest),
            _ => return Ok(None),
        };
        match index(&item)? {
            Some(found) => indices.push(found),
            None => return Ok(None),
        }
        at = force(cx, rest)?;
    }
    Ok(None)
}

/// The instruction an operation on vectors lowers to, its vector type, and
/// for a shuffle the type of its result and its mask.
#[derive(Clone, PartialEq, Eq, Debug)]
struct VectorShapePlan {
    shape: VectorShape,
    ty: VectorTy,
    out: VectorTy,
    mask: Vec<u32>,
}

/// The shapes of the plans. Each takes the binders in the program as its
/// operands, in order, as its row says.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Kind {
    /// One instruction on vectors.
    Vector(VectorShapePlan),
    /// One instruction on floats.
    Float(FloatPlan),
    /// Whether two addresses are one, or with `same` false whether they
    /// are not.
    Equal {
        dec: VariantId,
        same: bool,
    },
    /// One operation on two integers of a type.
    Int {
        op: IntOp,
        ty: Ty,
    },
    /// One operation on one integer of a type.
    IntUnary {
        op: UnaryOp,
        ty: Ty,
    },
    /// One operation on unsigned integers of a type that gives two.
    IntWide {
        op: WideOp,
        ty: Ty,
    },
    /// One comparison of two integers of a type.
    IntCompare {
        op: Compare,
        ty: Ty,
        dec: VariantId,
    },
    /// One checked operation on two integers of a type, then the variant
    /// of the result type.
    IntChecked {
        op: CheckedOp,
        signed: bool,
        ty: Ty,
        checked: VariantId,
        answer: Answer,
    },
    /// The bits of an integer at another width.
    Convert {
        from: Ty,
        signed: bool,
        to: Ty,
    },
    /// The number of an integer at another type, each with its sign, then
    /// the variant of the result type.
    ConvertChecked {
        from: (Ty, bool),
        to: (Ty, bool),
        checked: VariantId,
        answer: Answer,
    },
    /// The address given, moved.
    Same,
    /// A word that is a constant of the instance.
    Word(u64),
    /// The value given, every leaf of it: the same bits at another type.
    Whole,
    Alloc(Alloc),
    Resize(Resize),
    Free {
        free: SymbolId,
    },
    /// `memmove` of the count, the source and the target.
    MoveArray {
        lay: Option<Lay>,
        memmove: SymbolId,
    },
    Alloca {
        of: Option<Lay>,
    },
    Puts {
        puts: SymbolId,
    },
    Exit {
        exit: SymbolId,
    },
    /// A load of each leaf of a cell, at an address or, when `indexed`, at
    /// a cell of the array there.
    Load {
        indexed: bool,
        /// What the cell holds, or `None` when it has no size.
        of: Option<Lay>,
        paths: LeafPaths,
        /// Every load is kept as it is written: the cell is a register.
        volatile: bool,
        /// How a held array in the value is copied into a new slot, which is
        /// its value.
        copy: Mover,
    },
    /// A store of each leaf of the last operand into a cell.
    Store {
        indexed: bool,
        of: Option<Lay>,
        paths: LeafPaths,
        /// Every store is kept as it is written: the cell is a register.
        volatile: bool,
        /// How a held array in the value is copied from its block.
        copy: Mover,
    },
    /// No instruction: the arguments were computed, and none is used.
    Nothing,
    /// The address of a cell of an array. When `range` says so, a third
    /// operand counts the cells of the range that starts there.
    Cell {
        of: Option<Lay>,
        range: bool,
    },
    Symbol {
        symbol: SymbolId,
        /// Each operand that crosses, and how.
        params: Vec<(usize, Crosses)>,
        /// The slot the result comes back into, when it holds a value held
        /// in memory.
        into: Option<InMemory>,
        /// What copies a held part into the slot a struct is written in.
        copy: Mover,
    },
    AtomicLoad {
        order: Order,
    },
    AtomicStore {
        order: Order,
    },
    AtomicExchange {
        success: Order,
        failure: Order,
        dec: VariantId,
    },
    /// `rmw`: the update by the operation `op`.
    AtomicArith {
        op: Rmw,
        order: Order,
    },
    Fence {
        order: Order,
    },
    Address,
    /// The address of the first operand, at the number of the second.
    WithAddress,
    Expose,
    FromExposed,
    ByteOf,
    NumberOf,
    /// `memcpy` of the count, the source and the target.
    CopyBytes {
        memcpy: SymbolId,
    },
    /// `freeze_bytes`: the variant of the test that ends the loop over the
    /// count of bytes at the address.
    FreezeBytes {
        test: VariantId,
    },
    Spawn(Spawn),
    /// `join`: the head of the block when the result has a size, and where
    /// each leaf of the result sits.
    Join {
        head: Option<LayoutId>,
        paths: LeafPaths,
        free: SymbolId,
        /// How a held array of the result is copied out of the block.
        copy: Mover,
    },
}

/// The operation a checked one is where its result fits, with the flag that
/// says it does not wrap; none for a division or a remainder, whose test is
/// of the divisor.
fn exact_of(op: CheckedOp, signed: bool) -> Option<IntOp> {
    let wrap = if signed {
        Wrap::NotSigned
    } else {
        Wrap::NotUnsigned
    };
    match op {
        CheckedOp::Add => Some(IntOp::Add(wrap)),
        CheckedOp::Sub => Some(IntOp::Sub(wrap)),
        CheckedOp::Mul => Some(IntOp::Mul(wrap)),
        _ => None,
    }
}

impl Plan {
    /// Writes the call into the body of a function of `program`, at the end
    /// of the open block `at`, with one list of leaves for each argument
    /// (empty for one that is `Erased` or `Empty`). An allocation adds
    /// blocks and leaves the block where they meet open.
    pub fn emit(
        &self,
        program: &Program,
        body: &mut Body,
        at: BlockId,
        args: &[Vec<ValueId>],
    ) -> Result<Lowered, LowerError> {
        if args.len() != self.args {
            return Err(self.internal("a call of an external with the wrong number of arguments"));
        }
        let mut operands = Vec::with_capacity(self.operands.len());
        for index in &self.operands {
            let leaves = args
                .get(*index)
                .ok_or_else(|| self.internal("an argument of an external is missing"))?;
            operands.push(leaves.as_slice());
        }
        let mut out = Emit {
            program,
            body,
            operands,
            origin: self.origin,
        };
        let value = |leaves: Vec<ValueId>| Lowered {
            leaves,
            block: at,
            ended: false,
        };
        Ok(match &self.kind {
            Kind::Equal { dec, same } => {
                let [a, b] = out.ones()?;
                let dec = *dec;
                value(out.op(match same {
                    true => Op::Equal { a, b, dec },
                    false => Op::Unequal { a, b, dec },
                })?)
            }
            Kind::Vector(VectorShapePlan {
                shape,
                ty,
                out: to,
                mask,
            }) => {
                let ty = *ty;
                let cell = Lay::Leaf(ty.lane());
                let op = match *shape {
                    VectorShape::Shuffle => {
                        let [a, b] = out.ones()?;
                        Op::Shuffle {
                            ty,
                            out: *to,
                            a,
                            b,
                            mask: mask.clone(),
                        }
                    }
                    VectorShape::Load { unaligned } => {
                        let [base, index] = out.ones()?;
                        let from = out.cell(base, index, Some(&cell))?;
                        Op::Load {
                            from,
                            ty: Ty::Vector(ty),
                            volatile: false,
                            unaligned,
                        }
                    }
                    VectorShape::Store { unaligned } => {
                        let [base, index, value] = out.ones()?;
                        let to = out.cell(base, index, Some(&cell))?;
                        out.op(Op::Store {
                            to,
                            value,
                            volatile: false,
                            unaligned,
                        })?;
                        return Ok(Lowered {
                            leaves: Vec::new(),
                            block: at,
                            ended: false,
                        });
                    }
                    VectorShape::Splat => {
                        let [a] = out.ones()?;
                        Op::Splat { ty, a }
                    }
                    VectorShape::Extract => {
                        let [v, index] = out.ones()?;
                        Op::Extract { ty, v, index }
                    }
                    VectorShape::Insert => {
                        let [v, index, a] = out.ones()?;
                        Op::Insert { ty, v, index, a }
                    }
                    VectorShape::Int(op) => {
                        let [a, b] = out.ones()?;
                        Op::VectorInt { op, ty, a, b }
                    }
                    VectorShape::Unary(op) => {
                        let [a] = out.ones()?;
                        Op::VectorUnary { op, ty, a }
                    }
                    VectorShape::Compare(op) => {
                        let [a, b] = out.ones()?;
                        Op::VectorCompare { op, ty, a, b }
                    }
                    VectorShape::Select => {
                        let [mask, a, b] = out.ones()?;
                        Op::VectorSelect { ty, mask, a, b }
                    }
                    VectorShape::Reduce(op) => {
                        let [a] = out.ones()?;
                        Op::VectorReduce { op, ty, a }
                    }
                };
                value(out.op(op)?)
            }
            Kind::Float(plan) => {
                let op = match *plan {
                    FloatPlan::Bitcast { from, to } => {
                        let [a] = out.ones()?;
                        Op::Bitcast { from, to, a }
                    }
                    FloatPlan::Sign { op, ty } if op.binary() => {
                        let [a, b] = out.ones()?;
                        Op::FloatSign {
                            op,
                            ty,
                            a,
                            b: Some(b),
                        }
                    }
                    FloatPlan::Sign { op, ty } => {
                        let [a] = out.ones()?;
                        Op::FloatSign { op, ty, a, b: None }
                    }
                    FloatPlan::Arith { op, ty } => match op.operands() {
                        1 => {
                            let [a] = out.ones()?;
                            Op::FloatArith {
                                op,
                                ty,
                                a,
                                b: None,
                                c: None,
                            }
                        }
                        2 => {
                            let [a, b] = out.ones()?;
                            Op::FloatArith {
                                op,
                                ty,
                                a,
                                b: Some(b),
                                c: None,
                            }
                        }
                        _ => {
                            let [a, b, c] = out.ones()?;
                            Op::FloatArith {
                                op,
                                ty,
                                a,
                                b: Some(b),
                                c: Some(c),
                            }
                        }
                    },
                    FloatPlan::Test { test, ty, dec } => {
                        let [a] = out.ones()?;
                        Op::FloatTest { test, ty, a, dec }
                    }
                    FloatPlan::Compare { op, ty, dec } => {
                        let [a, b] = out.ones()?;
                        Op::FloatCompare { op, ty, a, b, dec }
                    }
                    FloatPlan::ToInt { from, to, signed } => {
                        let [a] = out.ones()?;
                        Op::FloatToInt {
                            from,
                            to,
                            signed,
                            a,
                        }
                    }
                    FloatPlan::ToFloat { from, signed, to } => {
                        let [a] = out.ones()?;
                        Op::IntToFloat {
                            from,
                            signed,
                            to,
                            a,
                        }
                    }
                    // A float at its own precision is itself: no
                    // instruction (`lang.md` 5).
                    FloatPlan::Precision { from, to } if from == to => {
                        let [a] = out.ones()?;
                        return Ok(value(vec![a]));
                    }
                    FloatPlan::Precision { from, to } => {
                        let [a] = out.ones()?;
                        Op::FloatConvert { from, to, a }
                    }
                };
                value(out.op(op)?)
            }
            Kind::Int { op, ty } => {
                let [a, b] = out.ones()?;
                value(out.op(Op::Int {
                    op: *op,
                    ty: *ty,
                    a,
                    b,
                })?)
            }
            Kind::IntUnary { op, ty } => {
                let [a] = out.ones()?;
                value(out.op(Op::IntUnary {
                    op: *op,
                    ty: *ty,
                    a,
                })?)
            }
            Kind::IntWide { op, ty } => {
                let (a, b, carry) = match op.carries() {
                    true => {
                        let [a, b, carry] = out.ones()?;
                        (a, b, Some(carry))
                    }
                    false => {
                        let [a, b] = out.ones()?;
                        (a, b, None)
                    }
                };
                value(out.op(Op::IntWide {
                    op: *op,
                    ty: *ty,
                    a,
                    b,
                    carry,
                })?)
            }
            Kind::IntCompare { op, ty, dec } => {
                let [a, b] = out.ones()?;
                value(out.op(Op::IntCompare {
                    op: *op,
                    ty: *ty,
                    a,
                    b,
                    dec: *dec,
                })?)
            }
            Kind::IntChecked {
                op,
                signed,
                ty,
                checked,
                answer,
            } => {
                let [a, b] = out.ones()?;
                let found = out.value(Op::IntChecked {
                    op: *op,
                    signed: *signed,
                    ty: *ty,
                    a,
                    b,
                    option: *checked,
                })?;
                let exact = exact_of(*op, *signed).map(|op| (op, a, b));
                out.answer_of(at, found, *ty, *answer, exact)?
            }
            Kind::Convert { from, signed, to } => {
                let [a] = out.ones()?;
                value(out.op(Op::Convert {
                    from: *from,
                    signed: *signed,
                    to: *to,
                    a,
                })?)
            }
            Kind::ConvertChecked {
                from,
                to,
                checked,
                answer,
            } => {
                let [a] = out.ones()?;
                let found = out.value(Op::ConvertChecked {
                    from: from.0,
                    from_signed: from.1,
                    to: to.0,
                    to_signed: to.1,
                    a,
                    option: *checked,
                })?;
                out.answer_of(at, found, to.0, *answer, None)?
            }
            Kind::Same => {
                let [from] = out.ones()?;
                value(vec![from])
            }
            Kind::Word(number) => value(out.op(Op::ConstI64(*number))?),
            Kind::Whole => {
                let [from] = out.operands()?;
                value(from.to_vec())
            }
            Kind::Load {
                indexed,
                of,
                paths,
                volatile,
                copy,
            } => {
                let cell = match indexed {
                    true => {
                        let [base, index] = out.ones()?;
                        out.cell(base, index, of.as_ref())?
                    }
                    false => {
                        let [base] = out.ones()?;
                        base
                    }
                };
                let mut leaves = Vec::with_capacity(paths.len());
                let mut block = at;
                for (path, ty) in paths {
                    let from = out.leaf_address(cell, path)?;
                    if let Some(lay) = held_at(path) {
                        let slot = out.value(Op::Slot(lay.clone()))?;
                        let ends = (slot, from);
                        let how = (is_unaligned(path), true);
                        block = out.copy_held(block, *copy, ends, lay, how)?;
                        leaves.push(slot);
                        continue;
                    }
                    leaves.push(out.value(Op::Load {
                        from,
                        ty: *ty,
                        volatile: *volatile,
                        unaligned: is_unaligned(path),
                    })?);
                }
                Lowered {
                    leaves,
                    block,
                    ended: false,
                }
            }
            Kind::Store {
                indexed,
                of,
                paths,
                volatile,
                copy,
            } => {
                let (cell, leaves) = match indexed {
                    true => {
                        let [base, index, written] = out.operands()?;
                        let (base, index) = (out.only(base)?, out.only(index)?);
                        (out.cell(base, index, of.as_ref())?, written)
                    }
                    false => {
                        let [base, written] = out.operands()?;
                        (out.only(base)?, written)
                    }
                };
                if leaves.len() != paths.len() {
                    return Err(
                        out.internal("a value stored with other leaves than its cell holds")
                    );
                }
                let mut block = at;
                for ((path, _), leaf) in paths.iter().zip(leaves) {
                    let to = out.leaf_address(cell, path)?;
                    if let Some(lay) = held_at(path) {
                        let ends = (to, *leaf);
                        let how = (is_unaligned(path), false);
                        block = out.copy_held(block, *copy, ends, lay, how)?;
                        continue;
                    }
                    out.op(Op::Store {
                        to,
                        value: *leaf,
                        volatile: *volatile,
                        unaligned: is_unaligned(path),
                    })?;
                }
                Lowered {
                    leaves: Vec::new(),
                    block,
                    ended: false,
                }
            }
            Kind::Nothing => value(Vec::new()),
            Kind::Cell { of, range } => {
                let [base, index] = match range {
                    true => {
                        let [base, index, _] = out.ones()?;
                        [base, index]
                    }
                    false => out.ones()?,
                };
                value(vec![out.cell(base, index, of.as_ref())?])
            }
            Kind::Alloc(alloc) => out.alloc(at, alloc)?,
            Kind::Resize(resize) => out.resize(at, resize)?,
            Kind::Free { free } => {
                let [ptr] = out.ones()?;
                out.op(Op::CallSymbol {
                    symbol: *free,
                    args: vec![CArg::Leaf(ptr)],
                })?;
                value(Vec::new())
            }
            Kind::MoveArray { lay, memmove } => {
                let [count, src, dst] = out.ones()?;
                // Cells of no size take no byte, and there is nothing to move.
                if let Some(lay) = lay {
                    let size = out.value(Op::SizeOf(lay.clone()))?;
                    let bytes = out.value(Op::Int {
                        op: IntOp::Mul(Wrap::May),
                        ty: Ty::I64,
                        a: size,
                        b: count,
                    })?;
                    out.op(Op::CallSymbol {
                        symbol: *memmove,
                        args: vec![CArg::Leaf(dst), CArg::Leaf(src), CArg::Leaf(bytes)],
                    })?;
                }
                value(Vec::new())
            }
            Kind::Alloca { of } => {
                let [count] = out.ones()?;
                // Cells of no size take no byte: an array of none is an
                // address all the same.
                let (of, count) = match of {
                    Some(of) => (of.clone(), count),
                    None => (Lay::Leaf(Ty::I64), out.value(Op::ConstI64(0))?),
                };
                value(out.op(Op::Alloca { of, count })?)
            }
            Kind::Puts { puts } => {
                let [text] = out.ones()?;
                out.op(Op::CallSymbol {
                    symbol: *puts,
                    args: vec![CArg::Leaf(text)],
                })?;
                value(Vec::new())
            }
            Kind::Exit { exit } => {
                let [status] = out.ones()?;
                out.op(Op::CallSymbol {
                    symbol: *exit,
                    args: vec![CArg::Leaf(status)],
                })?;
                out.end(End::Unreachable)?;
                Lowered {
                    leaves: Vec::new(),
                    block: at,
                    ended: true,
                }
            }
            Kind::Symbol {
                symbol,
                params,
                into,
                copy,
            } => {
                let mut crossing = Vec::with_capacity(params.len());
                for (operand, crosses) in params {
                    let leaves = out.operand(*operand)?;
                    crossing.push(match crosses {
                        Crosses::Leaves(CType::Struct(id)) => CArg::Struct(*id, leaves.to_vec()),
                        Crosses::Leaves(
                            CType::Leaf(_) | CType::Signed(_) | CType::ConstPtr | CType::Int,
                        ) => CArg::Leaf(out.only(leaves)?),
                        Crosses::Block => CArg::Block(out.only(leaves)?),
                        Crosses::Written { lay, paths } => {
                            let slot = out.value(Op::Slot(lay.clone()))?;
                            out.store_leaves(slot, paths, leaves, *copy)?;
                            CArg::Block(slot)
                        }
                    });
                }
                match into {
                    None => value(out.op(Op::CallSymbol {
                        symbol: *symbol,
                        args: crossing,
                    })?),
                    // C writes the struct into a new slot, which nothing
                    // writes after: a held part of the value is its place
                    // there, as the result of a function of the program is
                    // the caller's slot.
                    Some(InMemory { lay, paths }) => {
                        let slot = out.value(Op::Slot(lay.clone()))?;
                        out.op(Op::CallSymbolInto {
                            symbol: *symbol,
                            args: crossing,
                            into: slot,
                        })?;
                        value(out.load_leaves(slot, paths)?)
                    }
                }
            }
            Kind::AtomicLoad { order } => {
                let [from] = out.ones()?;
                value(out.op(Op::AtomicLoad {
                    from,
                    order: *order,
                })?)
            }
            Kind::AtomicStore { order } => {
                let [to, written] = out.ones()?;
                value(out.op(Op::AtomicStore {
                    to,
                    value: written,
                    order: *order,
                })?)
            }
            Kind::AtomicExchange {
                success,
                failure,
                dec,
            } => {
                let [cell, expected, desired] = out.ones()?;
                value(out.op(Op::AtomicExchange {
                    at: cell,
                    expected,
                    desired,
                    success: *success,
                    failure: *failure,
                    dec: *dec,
                })?)
            }
            Kind::AtomicArith { op, order } => {
                let [cell, by] = out.ones()?;
                value(out.op(Op::AtomicRmw {
                    op: *op,
                    at: cell,
                    by,
                    order: *order,
                })?)
            }
            Kind::Fence { order } => {
                let [] = out.ones()?;
                value(out.op(Op::Fence { order: *order })?)
            }
            Kind::Address => {
                let [of] = out.ones()?;
                value(out.op(Op::Address { of })?)
            }
            Kind::WithAddress => {
                let [base, number] = out.ones()?;
                // The difference wraps where the new number is below the old
                // one, and so does the sum that undoes it.
                let old = out.value(Op::Address { of: base })?;
                let by = out.value(Op::Int {
                    op: IntOp::Sub(Wrap::May),
                    ty: Ty::I64,
                    a: number,
                    b: old,
                })?;
                value(out.op(Op::Offset { base, by })?)
            }
            Kind::Expose => {
                let [of] = out.ones()?;
                value(out.op(Op::Expose { of })?)
            }
            Kind::FromExposed => {
                let [number] = out.ones()?;
                value(out.op(Op::FromExposed { number })?)
            }
            Kind::ByteOf => {
                let [number] = out.ones()?;
                value(out.op(Op::ByteOf { number })?)
            }
            Kind::NumberOf => {
                let [byte] = out.ones()?;
                value(out.op(Op::NumberOf { byte })?)
            }
            Kind::CopyBytes { memcpy } => {
                let [count, src, dst] = out.ones()?;
                out.op(Op::CallSymbol {
                    symbol: *memcpy,
                    args: vec![CArg::Leaf(dst), CArg::Leaf(src), CArg::Leaf(count)],
                })?;
                value(Vec::new())
            }
            Kind::FreezeBytes { test } => {
                let [count, bytes] = out.ones()?;
                out.freeze_bytes(at, count, bytes, *test)?
            }
            Kind::Spawn(spawn) => out.spawn(at, spawn)?,
            Kind::Join {
                head,
                paths,
                free,
                copy,
            } => {
                let [block] = out.ones()?;
                // The handle is the first word of the block.
                let handle = out.value(Op::Load {
                    from: block,
                    ty: Ty::I64,
                    volatile: false,
                    unaligned: false,
                })?;
                out.op(Op::ThreadJoin { thread: handle })?;
                let leaves = match head {
                    Some(head) => {
                        let result = out.value(Op::FieldAddr {
                            base: block,
                            of: *head,
                            field: 1,
                        })?;
                        out.load_copies(result, paths, *copy)?
                    }
                    None => Vec::new(),
                };
                out.op(Op::CallSymbol {
                    symbol: *free,
                    args: vec![CArg::Leaf(block)],
                })?;
                value(leaves)
            }
        })
    }

    /// An error that only a defect of the compiler can give.
    fn internal(&self, what: &'static str) -> LowerError {
        LowerError::Internal {
            origin: self.origin,
            what,
        }
    }
}

/// What writing one call works on.
struct Emit<'f, 'a> {
    program: &'a Program,
    body: &'f mut Body,
    /// The leaves of each binder of the call that is in the program.
    operands: Vec<&'a [ValueId]>,
    origin: Origin,
}

impl<'a> Emit<'_, 'a> {
    fn internal(&self, what: &'static str) -> LowerError {
        LowerError::Internal {
            origin: self.origin,
            what,
        }
    }

    fn built(&self, error: BuildError) -> LowerError {
        // A copy of an array nested past the one limit of nesting is a limit
        // of the compiler (LUS9002).
        if error == BuildError::ArrayTooDeep {
            return LowerError::TooDeep {
                origin: self.origin,
            };
        }
        self.internal("the runtime IR refused an instruction of an external")
    }

    /// The leaves of the operand `index`.
    fn operand(&self, index: usize) -> Result<&'a [ValueId], LowerError> {
        self.operands
            .get(index)
            .copied()
            .ok_or_else(|| self.internal("an argument of an external is missing"))
    }

    /// The leaves of each operand, when the call has `N` of them: the
    /// binders in the program are those its row takes.
    fn operands<const N: usize>(&self) -> Result<[&'a [ValueId]; N], LowerError> {
        <[&[ValueId]; N]>::try_from(self.operands.as_slice()).map_err(|_| {
            self.internal("a call of an external with other arguments in the program than its row")
        })
    }

    /// The one leaf of each operand, when the call has `N` of them.
    fn ones<const N: usize>(&self) -> Result<[ValueId; N], LowerError> {
        let mut ones = Vec::with_capacity(N);
        for leaves in self.operands::<N>()? {
            ones.push(self.only(leaves)?);
        }
        <[ValueId; N]>::try_from(ones)
            .map_err(|_| self.internal("an external has other operands than it was given"))
    }

    /// The one leaf of an operand.
    fn only(&self, leaves: &[ValueId]) -> Result<ValueId, LowerError> {
        match leaves {
            [leaf] => Ok(*leaf),
            _ => Err(self.internal("an argument of an external is not one leaf")),
        }
    }

    fn op(&mut self, op: Op) -> Result<Vec<ValueId>, LowerError> {
        self.body
            .op(self.program, op)
            .map_err(|error| self.built(error))
    }

    /// The one value an instruction defines.
    fn value(&mut self, op: Op) -> Result<ValueId, LowerError> {
        match self.op(op)?.as_slice() {
            [one] => Ok(*one),
            _ => Err(self.internal("an instruction gave other than one value")),
        }
    }

    fn block(&mut self, params: &[Ty]) -> Result<(BlockId, Vec<ValueId>), LowerError> {
        self.body
            .block(self.program, params)
            .map_err(|error| self.built(error))
    }

    /// A block that takes one parameter, and that parameter.
    fn block_of_one(&mut self, ty: Ty) -> Result<(BlockId, ValueId), LowerError> {
        let (block, params) = self.block(&[ty])?;
        match params.as_slice() {
            [one] => Ok((block, *one)),
            _ => Err(self.internal("a block has other parameters than it was given")),
        }
    }

    fn at(&mut self, block: BlockId) -> Result<(), LowerError> {
        self.body.at(block).map_err(|error| self.built(error))
    }

    fn end(&mut self, end: End) -> Result<(), LowerError> {
        self.body
            .end(self.program, end)
            .map_err(|error| self.built(error))
    }

    /// The address of cell `index` of the array at `base`. The index is in
    /// bounds, which the call owes; only `slice` may start one past the end
    /// (`lang.md` 2.10).
    fn cell(
        &mut self,
        base: ValueId,
        index: ValueId,
        of: Option<&Lay>,
    ) -> Result<ValueId, LowerError> {
        match of {
            Some(of) => self.value(Op::ElemAddr {
                base,
                of: of.clone(),
                index,
                in_bounds: true,
            }),
            // A cell of no size takes no byte, so every cell of the array
            // is at its base.
            None => Ok(base),
        }
    }

    /// The address of one leaf of a cell, from the address of the cell.
    fn leaf_address(&mut self, cell: ValueId, path: &[Access]) -> Result<ValueId, LowerError> {
        let mut at = cell;
        for access in path {
            at = match access {
                Access::Field(of, field) => self.value(Op::FieldAddr {
                    base: at,
                    of: *of,
                    field: *field,
                })?,
                Access::Elem(of, index) => {
                    let index = self.value(Op::ConstI64(*index))?;
                    self.value(Op::ElemAddr {
                        base: at,
                        of: of.clone(),
                        index,
                        in_bounds: true,
                    })?
                }
                Access::Unaligned | Access::Held(_) => at,
            };
        }
        Ok(at)
    }

    /// A copy of a held array of this layout from one block to another
    /// (`lang.md` 5), from the open block `at`: a `memcpy`, or a loop of one
    /// load and one store for each leaf, in order, where a cell is a register
    /// of the hardware, whose side is volatile: `reads_register` says which.
    /// Gives the block left open.
    fn copy_held(
        &mut self,
        at: BlockId,
        mover: Mover,
        (to, from): (ValueId, ValueId),
        lay: &Lay,
        (unaligned, reads_register): (bool, bool),
    ) -> Result<BlockId, LowerError> {
        match mover {
            Mover::Memcpy(memcpy) => {
                let size = self.value(Op::SizeOf(lay.clone()))?;
                self.op(Op::CallSymbol {
                    symbol: memcpy,
                    args: vec![CArg::Leaf(to), CArg::Leaf(from), CArg::Leaf(size)],
                })?;
                Ok(at)
            }
            Mover::Volatile(test) => {
                let walk = Walked {
                    test,
                    unaligned,
                    reads_register,
                };
                self.copy_in_order(at, (to, from), lay, walk, 0)
            }
            Mover::None => {
                Err(self.internal("a held array moved with nothing declared to move it"))
            }
        }
    }

    /// One load and one store for each leaf of what this layout holds, from
    /// `from` to `to`, in the order of the leaves, those of the register
    /// volatile: an array is a loop over its cells (`lang.md` 4.2 and 5).
    /// Gives the block left open.
    fn copy_in_order(
        &mut self,
        at: BlockId,
        (to, from): (ValueId, ValueId),
        lay: &Lay,
        walk: Walked,
        rec: u32,
    ) -> Result<BlockId, LowerError> {
        if rec >= lus_term::error::MAX_DEPTH {
            return Err(LowerError::TooDeep {
                origin: self.origin,
            });
        }
        let next = rec.saturating_add(1);
        match lay {
            Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => {
                let value = self.value(Op::Load {
                    from,
                    ty: *ty,
                    volatile: walk.reads_register,
                    unaligned: walk.unaligned,
                })?;
                self.op(Op::Store {
                    to,
                    value,
                    volatile: !walk.reads_register,
                    unaligned: walk.unaligned,
                })?;
                Ok(at)
            }
            Lay::Unaligned(of) => {
                let walk = Walked {
                    unaligned: true,
                    ..walk
                };
                self.copy_in_order(at, (to, from), of, walk, next)
            }
            Lay::Struct(id) => {
                let fields = self
                    .program
                    .layout(*id)
                    .map(|def| def.fields.clone())
                    .ok_or_else(|| self.internal("a struct the program does not hold"))?;
                let mut block = at;
                for (number, field) in (0u32..).zip(fields.iter()) {
                    let into = self.value(Op::FieldAddr {
                        base: to,
                        of: *id,
                        field: number,
                    })?;
                    let out_of = self.value(Op::FieldAddr {
                        base: from,
                        of: *id,
                        field: number,
                    })?;
                    block = self.copy_in_order(block, (into, out_of), field, walk, next)?;
                }
                Ok(block)
            }
            Lay::Array { of, count } => {
                if *count == 0 {
                    return Ok(at);
                }
                // Making a block opens it, so the three are made first.
                let (header, index) = self.block_of_one(Ty::I64)?;
                let (again, _) = self.block(&[])?;
                let (done, _) = self.block(&[])?;
                self.at(at)?;
                let zero = self.value(Op::ConstI64(0))?;
                self.end(End::Jump {
                    to: header,
                    args: vec![zero],
                })?;
                self.at(header)?;
                let element = |out: &mut Self, base| {
                    out.value(Op::ElemAddr {
                        base,
                        of: (**of).clone(),
                        index,
                        in_bounds: true,
                    })
                };
                let into = element(self, to)?;
                let out_of = element(self, from)?;
                let last = self.copy_in_order(header, (into, out_of), of, walk, next)?;
                self.at(last)?;
                let one = self.value(Op::ConstI64(1))?;
                let after = self.value(Op::Int {
                    op: IntOp::Add(Wrap::NotUnsigned),
                    ty: Ty::I64,
                    a: index,
                    b: one,
                })?;
                let end = self.value(Op::ConstI64(*count))?;
                let below = self.value(Op::IntCompare {
                    op: Compare::LessUnsigned,
                    ty: Ty::I64,
                    a: after,
                    b: end,
                    dec: walk.test,
                })?;
                self.end(End::Switch {
                    on: below,
                    arms: vec![(0, again), (1, done)],
                })?;
                self.at(again)?;
                self.end(End::Jump {
                    to: header,
                    args: vec![after],
                })?;
                self.at(done)?;
                Ok(done)
            }
        }
    }

    /// The same, where a held array is copied into a new slot by `copy`.
    fn load_copies(
        &mut self,
        cell: ValueId,
        paths: &LeafPaths,
        copy: Mover,
    ) -> Result<Vec<ValueId>, LowerError> {
        let mut leaves = Vec::with_capacity(paths.len());
        for (path, ty) in paths {
            let from = self.leaf_address(cell, path)?;
            if let Some(lay) = held_at(path) {
                let slot = self.value(Op::Slot(lay.clone()))?;
                let Mover::Memcpy(memcpy) = copy else {
                    return Err(self.internal("a held array moved with no `memcpy` declared"));
                };
                let size = self.value(Op::SizeOf(lay.clone()))?;
                self.op(Op::CallSymbol {
                    symbol: memcpy,
                    args: vec![CArg::Leaf(slot), CArg::Leaf(from), CArg::Leaf(size)],
                })?;
                leaves.push(slot);
                continue;
            }
            leaves.push(self.value(Op::Load {
                from,
                ty: *ty,
                volatile: false,
                unaligned: is_unaligned(path),
            })?);
        }
        Ok(leaves)
    }

    /// A load of each leaf of a cell, in order. A held array is its place in
    /// the cell: only the block of a thread is read so, which nothing writes
    /// while the thread runs, and the slot C gives a struct back in, which
    /// nothing writes after.
    fn load_leaves(
        &mut self,
        cell: ValueId,
        paths: &LeafPaths,
    ) -> Result<Vec<ValueId>, LowerError> {
        let mut leaves = Vec::with_capacity(paths.len());
        for (path, ty) in paths {
            let from = self.leaf_address(cell, path)?;
            if held_at(path).is_some() {
                leaves.push(from);
                continue;
            }
            leaves.push(self.value(Op::Load {
                from,
                ty: *ty,
                volatile: false,
                unaligned: is_unaligned(path),
            })?);
        }
        Ok(leaves)
    }

    /// A store of each leaf of a value into a cell, in order.
    fn store_leaves(
        &mut self,
        cell: ValueId,
        paths: &LeafPaths,
        leaves: &[ValueId],
        copy: Mover,
    ) -> Result<(), LowerError> {
        if leaves.len() != paths.len() {
            return Err(self.internal("a value stored with other leaves than its cell holds"));
        }
        for ((path, _), leaf) in paths.iter().zip(leaves) {
            let to = self.leaf_address(cell, path)?;
            if let Some(lay) = held_at(path) {
                self.copy_into(to, *leaf, lay, copy)?;
                continue;
            }
            self.op(Op::Store {
                to,
                value: *leaf,
                volatile: false,
                unaligned: is_unaligned(path),
            })?;
        }
        Ok(())
    }

    /// `freeze_bytes`: for each of `count` bytes at an address, a load, a
    /// `Freeze` and a store (`lang.md` 2.10). The index stays below the
    /// count, which is the length of the array, so each byte is in bounds.
    fn freeze_bytes(
        &mut self,
        at: BlockId,
        count: ValueId,
        base: ValueId,
        test: VariantId,
    ) -> Result<Lowered, LowerError> {
        let (header, index) = self.block_of_one(Ty::I64)?;
        let (turn, _) = self.block(&[])?;
        let (done, _) = self.block(&[])?;
        self.at(at)?;
        let zero = self.value(Op::ConstI64(0))?;
        self.end(End::Jump {
            to: header,
            args: vec![zero],
        })?;
        self.at(header)?;
        let below = self.value(Op::IntCompare {
            op: Compare::LessUnsigned,
            ty: Ty::I64,
            a: index,
            b: count,
            dec: test,
        })?;
        self.end(End::Switch {
            on: below,
            arms: vec![(0, turn), (1, done)],
        })?;
        self.at(turn)?;
        let cell = self.value(Op::ElemAddr {
            base,
            of: Lay::Leaf(Ty::Byte),
            index,
            in_bounds: true,
        })?;
        let byte = self.value(Op::Load {
            from: cell,
            ty: Ty::Byte,
            volatile: false,
            unaligned: false,
        })?;
        let frozen = self.value(Op::Freeze { byte })?;
        self.op(Op::Store {
            to: cell,
            value: frozen,
            volatile: false,
            unaligned: false,
        })?;
        let one = self.value(Op::ConstI64(1))?;
        let next = self.value(Op::Int {
            op: IntOp::Add(Wrap::NotUnsigned),
            ty: Ty::I64,
            a: index,
            b: one,
        })?;
        self.end(End::Jump {
            to: header,
            args: vec![next],
        })?;
        self.at(done)?;
        Ok(Lowered {
            leaves: Vec::new(),
            block: done,
            ended: false,
        })
    }

    /// `spawn`: a block from `malloc`, the code address and the state
    /// written into it, and a thread made on the entry. Where `malloc` gives
    /// null, or no thread is made and the block is freed, the state comes
    /// back as the error (`lang.md` 4.2).
    fn spawn(&mut self, at: BlockId, plan: &Spawn) -> Result<Lowered, LowerError> {
        // A state of a type that is not in the program is no operand.
        let (state, run) = match self.operands.as_slice() {
            [state, run] => (state.to_vec(), *run),
            [run] => (Vec::new(), *run),
            _ => return Err(self.internal("a thread spawned with other operands than its row")),
        };
        let run = self.only(run)?;
        let (got, _) = self.block(&[])?;
        let (undo, _) = self.block(&[])?;
        let (made, _) = self.block(&[])?;
        let (failed, _) = self.block(&[])?;
        let answer = match plan.held_answer {
            Some(_) => Ty::Ptr,
            None => Ty::Variant(plan.answer.variant),
        };
        let (join, result) = self.block(&[answer])?;
        self.at(at)?;
        let size = self.value(Op::SizeOf(Lay::Struct(plan.block)))?;
        let block = self.value(Op::CallSymbol {
            symbol: plan.malloc,
            args: vec![CArg::Leaf(size)],
        })?;
        let null = self.value(Op::ConstNull)?;
        let none = self.value(Op::Equal {
            a: block,
            b: null,
            dec: plan.test,
        })?;
        self.end(End::Switch {
            on: none,
            arms: vec![(0, failed), (1, got)],
        })?;
        self.at(got)?;
        let run_at = self.value(Op::FieldAddr {
            base: block,
            of: plan.block,
            field: plan.run_field,
        })?;
        self.op(Op::Store {
            to: run_at,
            value: run,
            volatile: false,
            unaligned: false,
        })?;
        if let Some(field) = plan.state_field {
            let state_at = self.value(Op::FieldAddr {
                base: block,
                of: plan.block,
                field,
            })?;
            self.store_leaves(state_at, &plan.state_paths, &state, plan.copy)?;
        }
        // The handle is the first word of the block.
        let status = self.value(Op::ThreadCreate {
            handle: block,
            entry: plan.entry,
            arg: block,
        })?;
        let zero = self.value(Op::ConstI64(0))?;
        let started = self.value(Op::IntCompare {
            op: Compare::Equal,
            ty: Ty::I64,
            a: status,
            b: zero,
            dec: plan.test,
        })?;
        self.end(End::Switch {
            on: started,
            arms: vec![(0, made), (1, undo)],
        })?;
        self.at(undo)?;
        self.op(Op::CallSymbol {
            symbol: plan.free,
            args: vec![CArg::Leaf(block)],
        })?;
        self.end(End::Jump {
            to: failed,
            args: Vec::new(),
        })?;
        self.at(made)?;
        match &plan.held_answer {
            Some(parts) => self.make_held(parts, plan.answer.held, &[block], join, plan.copy)?,
            None => self.make(plan.answer.variant, plan.answer.held, vec![block], join)?,
        }
        self.at(failed)?;
        match &plan.held_answer {
            Some(parts) => self.make_held(parts, plan.answer.empty, &state, join, plan.copy)?,
            None => self.make(plan.answer.variant, plan.answer.empty, state, join)?,
        }
        self.at(join)?;
        Ok(Lowered {
            leaves: result,
            block: join,
            ended: false,
        })
    }

    /// What a checked operation gave, as the variant of the result type: a
    /// switch on the value `found`, whose first constructor holds one leaf
    /// of the type `held`, that makes the program's `Result` or `Option` of
    /// it, and a block where both meet.
    ///
    /// With `exact`, the arm where the result fits computes it again as that
    /// operation, which says it does not wrap: the test the switch made is
    /// the proof, and the flag lets the optimizer use it past the arm. The
    /// value the switch passed is then left unused.
    fn answer_of(
        &mut self,
        at: BlockId,
        found: ValueId,
        held: Ty,
        answer: Answer,
        exact: Option<(IntOp, ValueId, ValueId)>,
    ) -> Result<Lowered, LowerError> {
        let ty = held;
        let (fits, held) = self.block(&[held])?;
        let (over, _) = self.block(&[])?;
        let (join, result) = self.block(&[Ty::Variant(answer.variant)])?;
        self.at(at)?;
        self.end(End::Switch {
            on: found,
            arms: vec![(0, fits), (1, over)],
        })?;
        self.at(fits)?;
        let held = match exact {
            Some((op, a, b)) => vec![self.value(Op::Int { op, ty, a, b })?],
            None => held,
        };
        self.make(answer.variant, answer.held, held, join)?;
        self.at(over)?;
        self.make(answer.variant, answer.empty, Vec::new(), join)?;
        self.at(join)?;
        Ok(Lowered {
            leaves: result,
            block: join,
            ended: false,
        })
    }

    /// The size in bytes of `count` cells of `lay`, checked against
    /// overflow: a switch to `fits`, whose parameter is the product, or to
    /// `over`. The open block ends. It gives the two factors, which
    /// [`Self::exact_bytes`] multiplies again in `fits`.
    fn checked_bytes(
        &mut self,
        lay: Option<Lay>,
        count: ValueId,
        checked: VariantId,
        fits: BlockId,
        over: BlockId,
    ) -> Result<(ValueId, ValueId), LowerError> {
        let size = match lay {
            Some(lay) => self.value(Op::SizeOf(lay))?,
            None => self.value(Op::ConstI64(0))?,
        };
        let product = self.value(Op::IntChecked {
            op: CheckedOp::Mul,
            signed: false,
            ty: Ty::I64,
            a: size,
            b: count,
            option: checked,
        })?;
        self.end(End::Switch {
            on: product,
            arms: vec![(0, fits), (1, over)],
        })?;
        Ok((size, count))
    }

    /// The product of the two factors [`Self::checked_bytes`] tested, in the
    /// block where it fits: a `mul` that does not wrap, which the test
    /// proves, so the optimizer knows the size is the exact product and, for
    /// cells of one byte or more, zero only where the count is.
    fn exact_bytes(&mut self, (size, count): (ValueId, ValueId)) -> Result<ValueId, LowerError> {
        self.value(Op::Int {
            op: IntOp::Mul(Wrap::NotUnsigned),
            ty: Ty::I64,
            a: size,
            b: count,
        })
    }

    /// `allocate` and `allocate_array`: the size in bytes, checked against
    /// overflow for an array, then `malloc`, then the test of its address
    /// against null. Null and an overflow are the empty constructor; any
    /// other address is the one that holds it.
    fn alloc(&mut self, at: BlockId, plan: &Alloc) -> Result<Lowered, LowerError> {
        let Alloc {
            lay,
            malloc,
            test,
            checked,
            answer,
        } = plan.clone();
        let (none, _) = self.block(&[])?;
        let (some, _) = self.block(&[])?;
        let (join, result) = self.block(&[Ty::Variant(answer.variant)])?;
        // The block that calls `malloc`: the block of the call for a cell,
        // and the arm where the product fits for an array.
        let (call, bytes) = match checked {
            Some(checked) => {
                let [count] = self.ones()?;
                let (call, _) = self.block_of_one(Ty::I64)?;
                self.at(at)?;
                let factors = self.checked_bytes(lay, count, checked, call, none)?;
                self.at(call)?;
                (call, self.exact_bytes(factors)?)
            }
            None => {
                let [] = self.ones()?;
                self.at(at)?;
                let size = match lay {
                    Some(lay) => self.value(Op::SizeOf(lay))?,
                    None => self.value(Op::ConstI64(0))?,
                };
                (at, size)
            }
        };
        self.at(call)?;
        let address = self.value(Op::CallSymbol {
            symbol: malloc,
            args: vec![CArg::Leaf(bytes)],
        })?;
        let null = self.value(Op::ConstNull)?;
        let equal = self.value(Op::Equal {
            a: address,
            b: null,
            dec: test,
        })?;
        self.end(End::Switch {
            on: equal,
            arms: vec![(0, none), (1, some)],
        })?;
        self.at(none)?;
        self.make(answer.variant, answer.empty, Vec::new(), join)?;
        self.at(some)?;
        self.make(answer.variant, answer.held, vec![address], join)?;
        self.at(join)?;
        Ok(Lowered {
            leaves: result,
            block: join,
            ended: false,
        })
    }

    /// `resize_array`: the size in bytes of the new count, checked against
    /// overflow, then `realloc`. A null answer or an overflow leaves the
    /// block where it was, and the `Result` gives it back as the error.
    ///
    /// A size of zero bytes is an allocation of size zero, which calls
    /// `malloc(0)` and takes a null as a failure (`lang.md` 4.2 and 5).
    /// `realloc` of zero bytes is not asked for: C leaves to the library
    /// whether it frees the block, and a null from it would say nothing of
    /// the block. So the new block is `malloc(0)`, and the old one is freed
    /// only once that gave an address.
    fn resize(&mut self, at: BlockId, plan: &Resize) -> Result<Lowered, LowerError> {
        let Resize {
            lay,
            malloc,
            realloc,
            free,
            test,
            checked,
            answer,
        } = plan.clone();
        let [buf, count] = self.ones()?;
        let (fits, _) = self.block_of_one(Ty::I64)?;
        let (call, _) = self.block(&[])?;
        let (empty, _) = self.block(&[])?;
        let (freed, _) = self.block(&[])?;
        let (got, _) = self.block(&[])?;
        let (failed, _) = self.block(&[])?;
        let (join, result) = self.block(&[Ty::Variant(answer.variant)])?;
        self.at(at)?;
        let factors = self.checked_bytes(lay, count, checked, fits, failed)?;
        self.at(fits)?;
        let bytes = self.exact_bytes(factors)?;
        let zero = self.value(Op::ConstI64(0))?;
        let nothing = self.value(Op::IntCompare {
            op: Compare::Equal,
            ty: Ty::I64,
            a: bytes,
            b: zero,
            dec: test,
        })?;
        self.end(End::Switch {
            on: nothing,
            arms: vec![(0, empty), (1, call)],
        })?;
        self.at(empty)?;
        let fresh = self.value(Op::CallSymbol {
            symbol: malloc,
            args: vec![CArg::Leaf(zero)],
        })?;
        let null = self.value(Op::ConstNull)?;
        let lost = self.value(Op::Equal {
            a: fresh,
            b: null,
            dec: test,
        })?;
        self.end(End::Switch {
            on: lost,
            arms: vec![(0, failed), (1, freed)],
        })?;
        self.at(freed)?;
        self.op(Op::CallSymbol {
            symbol: free,
            args: vec![CArg::Leaf(buf)],
        })?;
        self.make(answer.variant, answer.held, vec![fresh], join)?;
        self.at(call)?;
        let address = self.value(Op::CallSymbol {
            symbol: realloc,
            args: vec![CArg::Leaf(buf), CArg::Leaf(bytes)],
        })?;
        let null = self.value(Op::ConstNull)?;
        let equal = self.value(Op::Equal {
            a: address,
            b: null,
            dec: test,
        })?;
        self.end(End::Switch {
            on: equal,
            arms: vec![(0, failed), (1, got)],
        })?;
        self.at(got)?;
        self.make(answer.variant, answer.held, vec![address], join)?;
        self.at(failed)?;
        self.make(answer.variant, answer.empty, Vec::new(), join)?;
        self.at(join)?;
        Ok(Lowered {
            leaves: result,
            block: join,
            ended: false,
        })
    }

    /// Makes a constructor of a variant in the open block and jumps with it
    /// to `join`.
    /// The same for a type held whole in memory: a new slot with the tag at
    /// its start, when the type has one, and each leaf where the layout puts
    /// it, a held array copied in, and its address given to `join`
    /// (`lang.md` 5).
    fn make_held(
        &mut self,
        parts: &HeldParts,
        ctor: u32,
        fields: &[ValueId],
        join: BlockId,
        copy: Mover,
    ) -> Result<(), LowerError> {
        let places = parts
            .ctors
            .get(ctor as usize)
            .ok_or_else(|| self.internal("a constructor past its variant"))?;
        if places.len() != fields.len() {
            return Err(self.internal("a constructor given other leaves than its fields hold"));
        }
        let slot = self.value(Op::Slot(parts.lay.clone()))?;
        // The niche shape has no tag: its niche is written after the fields.
        if let Some(variant) = parts.tag
            && parts.niche.is_none()
        {
            let tag = self.value(Op::Make {
                variant,
                ctor,
                fields: Vec::new(),
            })?;
            self.op(Op::Store {
                to: slot,
                value: tag,
                volatile: false,
                unaligned: parts.loose,
            })?;
        }
        for ((offset, _, held), value) in places.iter().zip(fields) {
            let index = self.value(Op::ConstI64(*offset))?;
            let at = self.value(Op::ElemAddr {
                base: slot,
                of: Lay::Leaf(Ty::Byte),
                index,
                in_bounds: true,
            })?;
            match held {
                Some(lay) => self.copy_into(at, *value, lay, copy)?,
                None => {
                    self.op(Op::Store {
                        to: at,
                        value: *value,
                        volatile: false,
                        unaligned: parts.loose,
                    })?;
                }
            }
        }
        // A constructor of the niche shape that is not the one held is its
        // value in the niche (`lang.md` 5).
        if let Some(niche) = &parts.niche
            && let Some(bits) = niche.taken(ctor as usize)
        {
            let index = self.value(Op::ConstI64(niche.at))?;
            let at = self.value(Op::ElemAddr {
                base: slot,
                of: Lay::Leaf(Ty::Byte),
                index,
                in_bounds: true,
            })?;
            let value = match niche.ty() {
                Ty::Ptr => self.value(Op::ConstNull)?,
                ty => self.value(Op::Const { ty, bits })?,
            };
            self.op(Op::Store {
                to: at,
                value,
                volatile: false,
                unaligned: true,
            })?;
        }
        self.end(End::Jump {
            to: join,
            args: vec![slot],
        })
    }

    /// A `memcpy` of a held array of this layout from one block to another.
    fn copy_into(
        &mut self,
        to: ValueId,
        from: ValueId,
        lay: &Lay,
        copy: Mover,
    ) -> Result<(), LowerError> {
        let Mover::Memcpy(memcpy) = copy else {
            return Err(self.internal("a held array moved with no `memcpy` declared"));
        };
        let size = self.value(Op::SizeOf(lay.clone()))?;
        self.op(Op::CallSymbol {
            symbol: memcpy,
            args: vec![CArg::Leaf(to), CArg::Leaf(from), CArg::Leaf(size)],
        })?;
        Ok(())
    }

    fn make(
        &mut self,
        variant: VariantId,
        ctor: u32,
        fields: Vec<ValueId>,
        join: BlockId,
    ) -> Result<(), LowerError> {
        let made = self.value(Op::Make {
            variant,
            ctor,
            fields,
        })?;
        self.end(End::Jump {
            to: join,
            args: vec![made],
        })
    }
}
