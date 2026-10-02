//! The externs the backend knows: each one that `lang.md` 5 calls an
//! instruction is written in place with the size of its type filled in, and
//! every other extern reached at runtime is a C symbol that receives the
//! leaves of its runtime arguments.
//!
//! **Two steps.** A call of an extern is lowered in two steps, because the
//! function being built borrows the program that the table of leaves owns,
//! and the table may add a variant, a struct or a symbol to that program:
//!
//! 1. [`Externs::plan`], while no function is open, asks the table of leaves
//!    about every type the call needs and declares every symbol and variant
//!    it uses. It gives a [`Plan`], which holds ids only.
//! 2. [`Plan::emit`], with the function open, writes the instructions into
//!    it and gives the leaves of the result as a [`Lowered`].
//!
//! The signatures the lowering of a body calls:
//!
//! ```text
//! Externs::new(cx: &Cx, global_name: &dyn Fn(GlobalId) -> String) -> Externs
//! Externs::row(&self, id: GlobalId) -> Option<Row>
//! Externs::plan(&mut self, cx: &mut Cx, levels: &mut LevelGraph,
//!               names: &dyn Fn(Name) -> String, leaves: &mut Leaves,
//!               call: &ExternCall<'_>) -> Result<Plan, LowerError>
//! Plan::emit(&self, function: &mut FunctionBuilder<'_>, at: BlockId,
//!            args: &[Vec<ValueId>]) -> Result<Lowered, LowerError>
//! ```
//!
//! **Recognition.** An extern is in the table when it is the one of the
//! library: the operators through the `Builtins` of the signature, the others
//! by their qualified name (`memory.read`), each resolved once for the whole
//! program to its `GlobalId`. An extern that a program declares in a module of
//! its own is a symbol, whatever its name: `read` of another module is a C
//! function called `read`.
//!
//! **Arguments.** A call gives one [`ExternArg`] for each binder of the
//! extern, erased ones included, and at `emit` one list of leaves for each,
//! empty for an argument that is `Erased` or `Empty`, or a lend of a token.
//! A `Type` argument is given as a value, since `T` in `alloc(T, ..)`
//! decides how many bytes are asked for. A binder of type `Place` is the
//! hidden cell the elaborator puts before a lend parameter written with a
//! type, `host: Ref Host` (`lang.md` 4.6). It is erased, and the table does
//! not count it: the positions of a row are those of the binders the library
//! writes.
//!
//! **Memory** (`lang.md` 2.10 and 5). `alloc` and `alloc_array` are
//! `malloc` of the size, checked against overflow for an array, and a test
//! of the address against null; `resize_array` is `realloc`, and on failure
//! the same pointer comes back in the `Result`; an allocation of zero bytes,
//! a resize to zero included, is `malloc(0)`; `free`, `free_array` and
//! `free_libc` are `free`. `split` is a move of the address for `left` and
//! an `ElemAddr` for `right`; `join` and `whole` are moves; `move_array` is
//! `memmove` of the count times the size; `alloca` is an array on the
//! stack. The heap and the host are tokens, and a lend of a token is no
//! leaf.
//!
//! **Where an address is a `Ref`** (`lang.md` 2.10 and 5), the library the
//! signature holds declares `Ref`, and the table is the one of that library:
//! the right to use an address is a token, which is no argument at all.
//! `read` and `move_out` are a load of each leaf of `T`, `write` and `set` a
//! store of each, and their forms at an index the same at the address of
//! cell `i`, marked in bounds since the call owes `Lt(nat(i), n)`. A leaf
//! of a cell of `Unaligned(T)`, or under a field of that type, is loaded and
//! stored as one whose address may be any. `index`
//! and `slice` are that address alone, which may be one past the end. The
//! allocators give one word, the address or zero, and `resize_array` gives
//! nothing back on failure: the caller holds the address still. `split`,
//! `join` and `whole` are not of that library, where cutting an access is
//! the checker's.
//!
//! **Variants.** A decision (`Dec`), an `Option` and a `Result` are the
//! variants that the table of leaves makes for the result type at this call,
//! so a value of the result is the same variant everywhere in the program.
//! The overflow of `add_checked` and `mul_checked`, and the test of an
//! address against null, need variants of their own shape (constructor 0 is
//! the sum or the equality). The table declares those two once per program
//! and turns their answer into the program's variant with a switch.
//!
//! **C prototypes.** An extern that is no row is a C symbol whose prototype
//! reads `const T *` for a `Ref T`, `T *` for a `Mut T` and a `Ptr(T, ..)`,
//! and nothing for an erased binder or a lend of a token (`lang.md` 5). An
//! integer crosses at its width, a signed one as the signed integer of C of
//! that width, and a `Byte` as an `unsigned char`. C has one prototype for a
//! name, so two of one symbol are refused.
//!
//! **Atomics** (`lang.md` 4.10 and 5). `load`, `store`, `compare_exchange`,
//! `fetch_add`, `fetch_sub` and `fence` of `atomic.lus` are one instruction
//! each on the cell of a `u64` at `at`. The order is a key: nothing is
//! passed, and its value at the call, closed at every instance, is the order
//! of the instruction. The cell, the part of the `Seen`, the turn and the
//! mask are tokens, and the views and the facts are erased, so `load` gives
//! one word and `compare_exchange` the word that was there and the tag of
//! its `Dec`.
//!
//! **Devices** (`lang.md` 4.2 and 5). `read` and `write` of `device.lus` are
//! a load and a store of each leaf of `T` at `at`, each volatile: the
//! hardware changes the cell, so none is dropped, merged with another or
//! moved over another. The part and the `Device` are not in the program.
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
//! erased address, its `Exposed` and the proofs are not passed. `eq_ref`
//! compares the numbers of two addresses.
//!
//! **Bytes** (`lang.md` 2.10 and 5). `number` and `value` of `bytes.lus`
//! go between a `u8` and a `Byte`, and are nothing on the machine. `bytes_of`
//! and `value_at` give the address they are given, at another type: a read
//! or a write through it is a load or a store of the same bytes at that
//! type. `copy_bytes` is `memcpy`, which copies a byte that nothing defined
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
//! thread, its `Host` and its `RootMask` are not in the program. Where
//! `malloc` gives null or no thread is made, the block is freed and the
//! state comes back as the error. `join` waits, loads the result and frees
//! the block.
//!
//! **Integers** (`lang.md` 2.11, 2.12 and 5). Each operation of
//! `machine.lus` is declared once, generic in the sign and the width of its
//! operands, and is one row here, found by its name. Its two keys are
//! nothing at the call, and their values, closed at every instance, choose
//! the instruction: `add_exact` at `.Signed` and `.W16` is an add of two
//! `i16` marked as one that does not wrap as signed numbers. The operands
//! are the arguments in the program whose type is an integer type, in the
//! order they are written, so a row does not count the binders before them.
//! The exact forms carry the fact their erased argument proves; the wrapping
//! forms carry none; a checked form gives the variant of its result type,
//! made from the tag and the value its instruction gives. A conversion
//! reads the type it goes from off its operand and the one it goes to off
//! its result, and of its keys the sign of the type it goes to.
//!
//! **Facts.** `add_u64`, `sub_u64` and `succ_u64` carry `no_wrap`: the erased
//! argument of each is a proof that the result fits (`lang.md` 2.12). The
//! address of `right` in `split` is in bounds, since `at` is at most the
//! length. The product of `move_array` is not marked.

use std::collections::BTreeMap;

use lus_core::eval::{Cx, close_body, force};
use lus_core::ids::{GlobalId, Lvl, Name, Origin};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::LendKind;
use lus_core::value::{Head, Value};

use super::body::memory::{Access, LeafPaths, is_unaligned, leaf_paths};
use super::erase::{Presence, open_fields};
use super::leaves::{IntegerKey, LeafError, Leaves, integer_key};
use super::{LowerError, NoLayout};
use crate::rir::build::{BuildError, Builder, FunctionBuilder, is_name};
use crate::rir::verify::crosses;
use crate::rir::{
    BlockId, CArg, CType, CheckedOp, Compare, CtorDef, End, FuncId, IntOp, Lay, LayoutId, Op,
    Order, SymbolId, Ty, ValueId, VariantId, Wrap,
};

/// One extern of the table: an instruction of `lang.md` 5, or one of the
/// symbols of the library that the backend declares itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Row {
    /// `lt_u64(a, b)`: `Less`.
    LtU64,
    /// `eq_u64(a, b)`: `Equal`.
    EqU64,
    /// `add_u64(a, b, _)`: `Add` with `no_wrap`.
    AddU64,
    /// `succ_u64(x, _)`: `Add` of 1 with `no_wrap`.
    SuccU64,
    /// `sub_u64(a, b, _)`: `Sub` with `no_wrap`.
    SubU64,
    /// `half_u64(x)`: a shift right by one.
    HalfU64,
    /// `add_u64_checked(a, b)`: `AddChecked`, then the program's `Result`.
    AddU64Checked,
    /// `alloc(X, state)`: `malloc` of the size of `X`, and the test of the
    /// address against null.
    Alloc,
    /// `alloc_array(T, state, count)`: `malloc` of the checked product.
    AllocArray,
    /// `resize_array(T, n, state, buf, count, _)`: `realloc` of the checked
    /// product, or `malloc(0)` and `free(buf)` for zero bytes, and on
    /// failure `buf` again.
    Resize,
    /// `free(X, state, ptr, _)`: `free`.
    Free,
    /// `free_array(T, n, state, ptr, _)`: `free`.
    FreeArray,
    /// `free_libc(X, ptr, _)`: `free`.
    FreeLibc,
    /// `split(T, n, id, w, buf, at, _)`: `buf` for `left`, and the address of
    /// element `at` for `right`.
    Split,
    /// `join(T, m, n, id, k, o, left, right)`: `left`.
    Join,
    /// `whole(T, k, id, p)`: `p`.
    Whole,
    /// `move_array(T, n, count, ..)`: `memmove` of the product.
    MoveArray,
    /// `alloca(T, count)`: an array on the stack.
    Alloca,
    /// `read(T, at, ..)`: a load of each leaf of `T`.
    Read,
    /// `move_out(T, at, ..)`: a load of each leaf of `T`.
    MoveOut,
    /// `write(T, at, _, value)`: a store of each leaf of `T`.
    Write,
    /// `set(T, at, _, _, value)`: a store of each leaf of `T`.
    Set,
    /// `read_at(T, n, at, _, _, i, ..)`: a load at the address of cell `i`.
    ReadAt,
    /// `move_out_at(T, n, at, _, i, ..)`: a load at the address of cell `i`.
    MoveOutAt,
    /// `write_at(T, n, at, _, i, .., value)`: a store at the address of cell
    /// `i`.
    WriteAt,
    /// `set_at(T, n, at, _, i, .., value)`: a store at the address of cell
    /// `i`.
    SetAt,
    /// `index(T, n, at, i, _)`: the address of cell `i`.
    Index,
    /// `slice(T, n, at, from, count, _)`: the address of cell `from`.
    Slice,
    /// `puts(host, text)`: the C symbol `puts`.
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
    /// `fetch_add(at, by, order, ..)` of `atomic.lus`: `AtomicAdd`.
    AtomicFetchAdd,
    /// `fetch_sub(at, by, order, ..)` of `atomic.lus`: `AtomicSub`.
    AtomicFetchSub,
    /// `fence(order, ..)` of `atomic.lus`: `Fence`.
    AtomicFence,
    /// `read(T, at, part, device)` of `device.lus`: a volatile load of each
    /// leaf of `T`.
    DeviceRead,
    /// `write(T, at, part, device, value)` of `device.lus`: a volatile store
    /// of each leaf of `T`.
    DeviceWrite,
    /// `resolve(V, name, next, rest, value, prophecy)` of `prophecy.lus`:
    /// nothing.
    ProphecyResolve,
    /// `address(T, at)` of `memory.lus`: `Address`.
    Address,
    /// `with_address(T, at, a, _)` of `memory.lus`: `Offset` by the
    /// difference of `a` and the number of `at`.
    WithAddress,
    /// `expose(T, at, ..)` of `memory.lus`: `Expose`.
    Expose,
    /// `from_exposed(T, a, ..)` of `memory.lus`: `FromExposed`.
    FromExposed,
    /// `eq_ref(T, a, b)` of `memory.lus`: `Equal` on two addresses.
    EqRef,
    /// `number(n)` of `bytes.lus`: `ByteOf`.
    ByteNumber,
    /// `value(b)` of `bytes.lus`: `NumberOf`.
    ByteValue,
    /// `bytes_of(T, at)` of `bytes.lus`: `at`.
    BytesOf,
    /// `value_at(T, raw)` of `bytes.lus`: `raw`.
    ValueAt,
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
    /// An operation of `machine.lus` on integers of any sign and width.
    Integer(IntegerRow),
}

/// The operations of `machine.lus` that are generic in the sign and the
/// width of their operands (`lang.md` 2.12): each is one instruction, which
/// its keys choose.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum IntegerRow {
    /// `add_exact(a, b)`: an add marked as one that does not wrap.
    AddExact,
    /// `sub_exact(a, b)`: a subtract marked as one that does not wrap.
    SubExact,
    /// `mul_exact(a, b)`: a multiply marked as one that does not wrap.
    MulExact,
    /// `div_exact(a, b)`: a divide, unsigned or signed.
    DivExact,
    /// `rem_exact(a, b)`: a remainder, unsigned or signed.
    RemExact,
    /// `and(a, b)`.
    And,
    /// `or(a, b)`.
    Or,
    /// `xor(a, b)`.
    Xor,
    /// `shl(a, b)`: a shift left.
    Shl,
    /// `shr(a, b)`: a shift right, logical or arithmetic.
    Shr,
    /// `lt(a, b)`: a compare, unsigned or signed.
    Lt,
    /// `eq(a, b)`: a compare.
    Eq,
    /// `add_wrap(a, b)`: an add.
    AddWrap,
    /// `sub_wrap(a, b)`: a subtract.
    SubWrap,
    /// `mul_wrap(a, b)`: a multiply.
    MulWrap,
    /// `add_checked(a, b)`: an add with its overflow flag.
    AddChecked,
    /// `sub_checked(a, b)`: a subtract with its overflow flag.
    SubChecked,
    /// `mul_checked(a, b)`: a multiply with its overflow flag.
    MulChecked,
    /// `div_checked(a, b)`: the compares of the divisor, and a divide.
    DivChecked,
    /// `rem_checked(a, b)`: the same compares, and a remainder.
    RemChecked,
    /// `shl_checked(a, b)`: a compare of the count, and a shift left.
    ShlChecked,
    /// `shr_checked(a, b)`: a compare of the count, and a shift right.
    ShrChecked,
    /// `convert(x)`: the bits at the other width, of a value that fits.
    Convert,
    /// `convert_wrap(x)`: the bits at the other width, cut or extended by
    /// the sign of the source.
    ConvertWrap,
    /// `convert_checked(x)`: the number at the other type, when it has it.
    ConvertChecked,
    /// `widen(x)`: an extension by the sign of the type.
    Widen,
    /// `narrow(x)`: a truncation of a value that fits.
    Narrow,
    /// `narrow_checked(x)`: a truncation, when the value fits.
    NarrowChecked,
}

impl IntegerRow {
    /// Every row, in order.
    pub const ALL: [IntegerRow; 28] = [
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
        IntegerRow::Eq,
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
        IntegerRow::Widen,
        IntegerRow::Narrow,
        IntegerRow::NarrowChecked,
    ];

    /// The qualified name of the extern in the library.
    pub fn qualified_name(self) -> &'static str {
        match self {
            IntegerRow::AddExact => "machine.add_exact",
            IntegerRow::SubExact => "machine.sub_exact",
            IntegerRow::MulExact => "machine.mul_exact",
            IntegerRow::DivExact => "machine.div_exact",
            IntegerRow::RemExact => "machine.rem_exact",
            IntegerRow::And => "machine.and",
            IntegerRow::Or => "machine.or",
            IntegerRow::Xor => "machine.xor",
            IntegerRow::Shl => "machine.shl",
            IntegerRow::Shr => "machine.shr",
            IntegerRow::Lt => "machine.lt",
            IntegerRow::Eq => "machine.eq",
            IntegerRow::AddWrap => "machine.add_wrap",
            IntegerRow::SubWrap => "machine.sub_wrap",
            IntegerRow::MulWrap => "machine.mul_wrap",
            IntegerRow::AddChecked => "machine.add_checked",
            IntegerRow::SubChecked => "machine.sub_checked",
            IntegerRow::MulChecked => "machine.mul_checked",
            IntegerRow::DivChecked => "machine.div_checked",
            IntegerRow::RemChecked => "machine.rem_checked",
            IntegerRow::ShlChecked => "machine.shl_checked",
            IntegerRow::ShrChecked => "machine.shr_checked",
            IntegerRow::Convert => "machine.convert",
            IntegerRow::ConvertWrap => "machine.convert_wrap",
            IntegerRow::ConvertChecked => "machine.convert_checked",
            IntegerRow::Widen => "machine.widen",
            IntegerRow::Narrow => "machine.narrow",
            IntegerRow::NarrowChecked => "machine.narrow_checked",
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
            IntegerRow::Eq => IntegerShape::Compare(Compare::Equal),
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
            IntegerRow::Convert
            | IntegerRow::ConvertWrap
            | IntegerRow::Widen
            | IntegerRow::Narrow => IntegerShape::Convert,
            IntegerRow::ConvertChecked | IntegerRow::NarrowChecked => IntegerShape::ConvertChecked,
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
}

impl Row {
    /// Every row that is not of the integers, in order.
    pub const FIXED: [Row; 52] = [
        Row::LtU64,
        Row::EqU64,
        Row::AddU64,
        Row::SuccU64,
        Row::SubU64,
        Row::HalfU64,
        Row::AddU64Checked,
        Row::Alloc,
        Row::AllocArray,
        Row::Resize,
        Row::Free,
        Row::FreeArray,
        Row::FreeLibc,
        Row::Split,
        Row::Join,
        Row::Whole,
        Row::MoveArray,
        Row::Alloca,
        Row::Read,
        Row::MoveOut,
        Row::Write,
        Row::Set,
        Row::ReadAt,
        Row::MoveOutAt,
        Row::WriteAt,
        Row::SetAt,
        Row::Index,
        Row::Slice,
        Row::Puts,
        Row::Exit,
        Row::AtomicLoad,
        Row::AtomicStore,
        Row::AtomicCompareExchange,
        Row::AtomicFetchAdd,
        Row::AtomicFetchSub,
        Row::AtomicFence,
        Row::DeviceRead,
        Row::DeviceWrite,
        Row::ProphecyResolve,
        Row::Address,
        Row::WithAddress,
        Row::Expose,
        Row::FromExposed,
        Row::EqRef,
        Row::ByteNumber,
        Row::ByteValue,
        Row::BytesOf,
        Row::ValueAt,
        Row::CopyBytes,
        Row::FreezeBytes,
        Row::ThreadSpawn,
        Row::ThreadJoin,
    ];

    /// Every row, in order: the fixed ones, then those of the integers.
    pub fn all() -> impl Iterator<Item = Row> {
        Row::FIXED
            .into_iter()
            .chain(IntegerRow::ALL.into_iter().map(Row::Integer))
    }

    /// The qualified name of the extern in the library.
    pub fn qualified_name(self) -> &'static str {
        match self {
            Row::LtU64 => "machine.lt_u64",
            Row::EqU64 => "machine.eq_u64",
            Row::AddU64 => "machine.add_u64",
            Row::SuccU64 => "machine.succ_u64",
            Row::SubU64 => "machine.sub_u64",
            Row::HalfU64 => "machine.half_u64",
            Row::AddU64Checked => "machine.add_u64_checked",
            Row::Alloc => "memory.alloc",
            Row::AllocArray => "memory.alloc_array",
            Row::Resize => "memory.resize_array",
            Row::Free => "memory.free",
            Row::FreeArray => "memory.free_array",
            Row::FreeLibc => "memory.free_libc",
            Row::Split => "memory.split",
            Row::Join => "memory.join",
            Row::Whole => "memory.whole",
            Row::MoveArray => "memory.move_array",
            Row::Alloca => "memory.alloca",
            Row::Read => "memory.read",
            Row::MoveOut => "memory.move_out",
            Row::Write => "memory.write",
            Row::Set => "memory.set",
            Row::ReadAt => "memory.read_at",
            Row::MoveOutAt => "memory.move_out_at",
            Row::WriteAt => "memory.write_at",
            Row::SetAt => "memory.set_at",
            Row::Index => "memory.index",
            Row::Slice => "memory.slice",
            Row::Puts => "effects.puts",
            Row::Exit => "effects.exit",
            Row::AtomicLoad => "atomic.load",
            Row::AtomicStore => "atomic.store",
            Row::AtomicCompareExchange => "atomic.compare_exchange",
            Row::AtomicFetchAdd => "atomic.fetch_add",
            Row::AtomicFetchSub => "atomic.fetch_sub",
            Row::AtomicFence => "atomic.fence",
            Row::DeviceRead => "device.read",
            Row::DeviceWrite => "device.write",
            Row::ProphecyResolve => "prophecy.resolve",
            Row::Address => "memory.address",
            Row::WithAddress => "memory.with_address",
            Row::Expose => "memory.expose",
            Row::FromExposed => "memory.from_exposed",
            Row::EqRef => "memory.eq_ref",
            Row::ByteNumber => "bytes.number",
            Row::ByteValue => "bytes.value",
            Row::BytesOf => "bytes.bytes_of",
            Row::ValueAt => "bytes.value_at",
            Row::CopyBytes => "bytes.copy_bytes",
            Row::FreezeBytes => "bytes.freeze_bytes",
            Row::ThreadSpawn => "threads.spawn",
            Row::ThreadJoin => "threads.join",
            Row::Integer(row) => row.qualified_name(),
        }
    }

    /// How many binders the extern has, erased ones and tokens included.
    /// `refs` says the library is the one where an address is a `Ref`, whose
    /// externs of memory take their tokens one by one (`std/memory.lus`).
    /// `None` for a row that finds its arguments by what they are and not
    /// by their place: the rows of the integers.
    pub fn arity(self, refs: bool) -> Option<usize> {
        let count = match self {
            Row::Integer(_) => return None,
            Row::HalfU64 => 1,
            Row::LtU64
            | Row::EqU64
            | Row::SuccU64
            | Row::AddU64Checked
            | Row::Alloc
            | Row::Alloca
            | Row::Exit => 2,
            Row::AddU64 | Row::SubU64 | Row::AllocArray => 3,
            Row::Puts if refs => 5,
            Row::Puts => 2,
            Row::FreeLibc if refs => 4,
            Row::FreeLibc => 3,
            Row::Free if refs => 5,
            Row::Free | Row::Whole | Row::Write => 4,
            Row::FreeArray if refs => 6,
            Row::FreeArray | Row::MoveOut | Row::Set | Row::Index => 5,
            Row::Resize if refs => 9,
            Row::Resize | Row::Read | Row::Slice => 6,
            Row::Split => 7,
            Row::Join | Row::MoveOutAt | Row::SetAt => 8,
            Row::MoveArray | Row::ReadAt | Row::WriteAt => 9,
            Row::ByteNumber | Row::ByteValue => 1,
            Row::ThreadJoin | Row::Address | Row::BytesOf | Row::ValueAt => 2,
            Row::FreezeBytes => 6,
            Row::CopyBytes => 10,
            Row::EqRef => 3,
            Row::ThreadSpawn | Row::WithAddress | Row::DeviceRead => 4,
            Row::Expose | Row::FromExposed | Row::DeviceWrite => 5,
            Row::ProphecyResolve => 6,
            Row::AtomicFence => 8,
            Row::AtomicLoad => 14,
            Row::AtomicStore => 18,
            Row::AtomicFetchAdd | Row::AtomicFetchSub => 19,
            Row::AtomicCompareExchange => 20,
        };
        Some(count)
    }

    /// True for a row of the library the signature holds: the reads, the
    /// writes, the addresses of cells and their numbers, the bytes, the
    /// atomic instructions, the registers, the prophecies and the threads
    /// are of the library where an address is a `Ref`, and `split`, `join` and `whole`
    /// of the other.
    pub fn in_library(self, refs: bool) -> bool {
        match self {
            Row::Read
            | Row::MoveOut
            | Row::Write
            | Row::Set
            | Row::ReadAt
            | Row::MoveOutAt
            | Row::WriteAt
            | Row::SetAt
            | Row::Index
            | Row::Slice
            | Row::AtomicLoad
            | Row::AtomicStore
            | Row::AtomicCompareExchange
            | Row::AtomicFetchAdd
            | Row::AtomicFetchSub
            | Row::AtomicFence
            | Row::DeviceRead
            | Row::DeviceWrite
            | Row::ProphecyResolve
            | Row::Address
            | Row::WithAddress
            | Row::Expose
            | Row::FromExposed
            | Row::EqRef
            | Row::ByteNumber
            | Row::ByteValue
            | Row::BytesOf
            | Row::ValueAt
            | Row::CopyBytes
            | Row::FreezeBytes
            | Row::ThreadSpawn
            | Row::ThreadJoin
            | Row::Integer(_) => refs,
            Row::Split | Row::Join | Row::Whole => !refs,
            _ => true,
        }
    }

    /// The global the signature names for the row through its `Builtins`:
    /// the operators, and what a path through an address stands for
    /// (`lang.md` 2.10). `None` for a row found by its qualified name.
    fn builtin(self, cx: &Cx) -> Option<Option<GlobalId>> {
        let builtins = cx.signature().builtins();
        Some(match self {
            Row::LtU64 => builtins.lt_u64,
            Row::EqU64 => builtins.eq_u64,
            Row::AddU64 => builtins.add_u64,
            Row::SubU64 => builtins.sub_u64,
            Row::HalfU64 => builtins.half_u64,
            Row::Read => builtins.read,
            Row::MoveOut => builtins.move_out,
            Row::Write => builtins.write,
            Row::Set => builtins.set,
            Row::ReadAt => builtins.read_at,
            Row::MoveOutAt => builtins.move_out_at,
            Row::WriteAt => builtins.write_at,
            Row::SetAt => builtins.set_at,
            Row::Index => builtins.index,
            Row::Slice => builtins.slice,
            _ => return None,
        })
    }
}

/// The C types a function takes and the one it gives back.
pub type Prototype = (Vec<CType>, Option<CType>);

/// One argument of a call of an extern, as the lowering of a body has it.
#[derive(Clone, Debug)]
pub struct ExternArg {
    /// What the binder is at runtime at this call.
    pub presence: Presence,
    /// The binder's type at this call, evaluated under the instance.
    pub ty: Value,
    /// The argument itself, when it is a type: `T` of `alloc(T, ..)`. The table
    /// reads nothing else of it, so `None` is fine for any other argument.
    pub value: Option<Value>,
}

/// A call of an extern in a runtime position, with what the table needs to
/// know of it before any instruction is written.
#[derive(Clone, Copy, Debug)]
pub struct ExternCall<'a> {
    /// The extern.
    pub extern_id: GlobalId,
    /// Where the call is written, for the errors.
    pub origin: Origin,
    /// How many variables are in scope at the call, for printing a type.
    pub depth: Lvl,
    /// One entry for each binder of the extern, in order.
    pub args: &'a [ExternArg],
    /// The result type at this call.
    pub result: &'a Value,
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

/// The table of externs of one program: which extern is which row, and the
/// symbols and variants the table declared in the program.
#[derive(Clone, Default, Debug)]
pub struct Externs {
    /// The externs of the library, by their global.
    rows: BTreeMap<GlobalId, Row>,
    /// The library declares `Ref`: an address is a value and the right to
    /// use it a token (`lang.md` 2.10).
    refs: bool,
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
}

/// What the block and the entry of a thread are made of: the fields of the
/// block, and what the code address the thread runs takes and gives back.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct ThreadShape {
    fields: Vec<Lay>,
    params: Vec<Ty>,
    results: Vec<Ty>,
}

/// One of the fixed C symbols the table calls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fixed {
    Malloc,
    Realloc,
    Free,
    Memmove,
    Memcpy,
    Puts,
    Exit,
}

impl Fixed {
    /// The name and the C types: `malloc(size_t) -> void *`,
    /// `realloc(void *, size_t) -> void *`, `free(void *)`,
    /// `memmove(void *, const void *, size_t) -> void *`, `memcpy` the same,
    /// `puts(const char *) -> int`, `exit(int)`.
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
            Fixed::Puts => ("puts", vec![reader], Some(CType::Int)),
            Fixed::Exit => ("exit", vec![CType::Int], None),
        }
    }
}

impl Externs {
    /// Finds the externs of the library among the globals of the signature.
    /// `global_name` gives the qualified name of a global, `module.name`.
    pub fn new(cx: &Cx, global_name: &dyn Fn(GlobalId) -> String) -> Externs {
        let signature = cx.signature();
        let refs = signature.builtins().ref_type.is_some();
        let mut rows = BTreeMap::new();
        for index in 0..signature.global_count() {
            let id = GlobalId::new(index);
            let is_extern = signature
                .global(id)
                .is_some_and(|decl| decl.kind == GlobalKind::Extern);
            if !is_extern {
                continue;
            }
            let found =
                Row::all()
                    .filter(|row| row.in_library(refs))
                    .find(|row| match row.builtin(cx) {
                        Some(named) => named == Some(id),
                        None => global_name(id) == row.qualified_name(),
                    });
            if let Some(row) = found {
                rows.insert(id, row);
            }
        }
        Externs {
            rows,
            refs,
            ..Externs::default()
        }
    }

    /// The row of an extern, or `None` when it is a symbol.
    pub fn row(&self, id: GlobalId) -> Option<Row> {
        self.rows.get(&id).copied()
    }

    /// The symbol a C name was declared as, if the table declared it.
    pub fn symbol(&self, name: &str) -> Option<SymbolId> {
        self.symbols.get(name).copied()
    }

    /// Decides what a call of an extern lowers to, asking the table of leaves
    /// about its types and declaring the symbols and variants it uses. No
    /// function of the program may be open while this runs.
    pub fn plan(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        leaves: &mut Leaves,
        call: &ExternCall<'_>,
    ) -> Result<Plan, LowerError> {
        let total = call.args.len();
        let place = cx.signature().builtins().place;
        let mut kept = Vec::with_capacity(call.args.len());
        for (index, arg) in call.args.iter().enumerate() {
            let forced = force(cx, arg.ty.clone()).map_err(|_| LowerError::Internal {
                origin: call.origin,
                what: "an argument of an extern whose type is no type",
            })?;
            let hidden = matches!(&forced, Value::Rigid(Head::Global(id), elims)
                if Some(*id) == place && elims.is_empty());
            if !hidden {
                kept.push(index);
            }
        }
        let written: Vec<ExternArg> = kept
            .iter()
            .filter_map(|index| call.args.get(*index).cloned())
            .collect();
        let call = &ExternCall {
            args: &written,
            ..*call
        };
        let mut ask = Ask {
            cx,
            levels,
            names,
            leaves,
            call,
        };
        let kind = match self.row(call.extern_id) {
            Some(row) => {
                if row
                    .arity(self.refs)
                    .is_some_and(|arity| call.args.len() != arity)
                {
                    return Err(
                        ask.internal("a call of an extern with the wrong number of arguments")
                    );
                }
                self.plan_row(&mut ask, row)?
            }
            None => self.plan_symbol(&mut ask)?,
        };
        Ok(Plan {
            kind,
            origin: call.origin,
            args: total,
            kept,
        })
    }

    /// The plan of a row of the table.
    fn plan_row(&mut self, ask: &mut Ask<'_, '_>, row: Row) -> Result<Kind, LowerError> {
        let refs = self.refs;
        Ok(match row {
            Row::Read | Row::MoveOut => ask.load(1, None, false)?,
            Row::ReadAt => ask.load(2, Some(5), false)?,
            Row::MoveOutAt => ask.load(2, Some(4), false)?,
            Row::Write => ask.store(1, None, 3, false)?,
            Row::Set => ask.store(1, None, 4, false)?,
            Row::WriteAt => ask.store(2, Some(4), 8, false)?,
            Row::SetAt => ask.store(2, Some(4), 7, false)?,
            Row::DeviceRead => ask.load(1, None, true)?,
            Row::DeviceWrite => ask.store(1, None, 4, true)?,
            Row::ProphecyResolve => Kind::Nothing,
            Row::Index | Row::Slice => Kind::Cell {
                at: 2,
                index: 3,
                of: ask.cell_lay()?,
            },
            Row::LtU64 => Kind::Less {
                a: 0,
                b: 1,
                dec: ask.decision()?,
            },
            Row::EqU64 => Kind::Equal {
                a: 0,
                b: 1,
                dec: ask.decision()?,
            },
            Row::AddU64 => Kind::Add { a: 0, b: 1 },
            Row::SuccU64 => Kind::Succ { x: 0 },
            Row::SubU64 => Kind::Sub { a: 0, b: 1 },
            Row::HalfU64 => Kind::Half { x: 0 },
            Row::AddU64Checked => {
                let answer = ask.answer(Ty::I64)?;
                let checked = self.checked(ask)?;
                Kind::AddChecked {
                    a: 0,
                    b: 1,
                    checked,
                    answer,
                }
            }
            Row::Alloc | Row::AllocArray => {
                let count = (row == Row::AllocArray).then_some(2);
                let answer = ask.answer(Ty::Ptr)?;
                let lay = ask.element_lay()?;
                let malloc = self.fixed(ask, Fixed::Malloc)?;
                let test = self.test(ask)?;
                let checked = match count {
                    Some(_) => Some(self.checked(ask)?),
                    None => None,
                };
                Kind::Alloc(Alloc {
                    lay,
                    count,
                    malloc,
                    test,
                    checked,
                    answer,
                })
            }
            Row::Resize => Kind::Resize(Resize {
                buf: 3,
                count: if refs { 5 } else { 4 },
                lay: ask.element_lay()?,
                malloc: self.fixed(ask, Fixed::Malloc)?,
                realloc: self.fixed(ask, Fixed::Realloc)?,
                free: self.fixed(ask, Fixed::Free)?,
                test: self.test(ask)?,
                checked: self.checked(ask)?,
                // Where an address is a `Ref`, the error holds the tokens
                // of the block that stays and no address.
                answer: if refs {
                    ask.answer(Ty::Ptr)?
                } else {
                    ask.result()?
                },
                gives_back: !refs,
            }),
            Row::Free | Row::FreeArray | Row::FreeLibc => Kind::Free {
                ptr: match row {
                    Row::Free => 2,
                    Row::FreeArray => 3,
                    _ => 1,
                },
                free: self.fixed(ask, Fixed::Free)?,
            },
            Row::Split => Kind::Split {
                buf: 4,
                at: 5,
                of: ask.element_lay()?,
            },
            Row::Join => Kind::Same { from: 6 },
            Row::Whole => Kind::Same { from: 3 },
            Row::MoveArray => Kind::MoveArray {
                src: 5,
                dst: 6,
                count: 2,
                lay: ask.element_lay()?,
                memmove: self.fixed(ask, Fixed::Memmove)?,
            },
            Row::Alloca => Kind::Alloca {
                count: 1,
                of: ask.element_lay()?,
            },
            Row::Puts => Kind::Puts {
                text: 1,
                puts: self.fixed(ask, Fixed::Puts)?,
            },
            Row::Exit => Kind::Exit {
                status: 1,
                exit: self.fixed(ask, Fixed::Exit)?,
            },
            Row::AtomicLoad => Kind::AtomicLoad {
                at: 0,
                order: ask.order(1, Order::of_a_read)?,
            },
            Row::AtomicStore => Kind::AtomicStore {
                at: 0,
                value: 1,
                order: ask.order(2, Order::of_a_write)?,
            },
            Row::AtomicCompareExchange => Kind::AtomicExchange {
                at: 0,
                expected: 1,
                desired: 2,
                success: ask.order(3, |_| true)?,
                failure: ask.order(4, Order::of_a_read)?,
                dec: ask.found_and_decision()?,
            },
            Row::AtomicFetchAdd | Row::AtomicFetchSub => Kind::AtomicArith {
                sub: row == Row::AtomicFetchSub,
                at: 0,
                by: 1,
                order: ask.order(2, |_| true)?,
            },
            Row::AtomicFence => Kind::Fence {
                order: ask.order(0, Order::of_a_fence)?,
            },
            Row::Address => Kind::Address { at: 1 },
            Row::WithAddress => Kind::WithAddress { at: 1, number: 2 },
            Row::Expose => Kind::Expose { at: 1 },
            Row::FromExposed => Kind::FromExposed { number: 1 },
            Row::EqRef => Kind::Equal {
                a: 1,
                b: 2,
                dec: ask.decision()?,
            },
            Row::ByteNumber => Kind::ByteOf { number: 0 },
            Row::ByteValue => Kind::NumberOf { byte: 0 },
            Row::BytesOf | Row::ValueAt => Kind::Same { from: 1 },
            Row::CopyBytes => Kind::CopyBytes {
                src: 6,
                dst: 7,
                count: 1,
                memcpy: self.fixed(ask, Fixed::Memcpy)?,
            },
            Row::FreezeBytes => Kind::FreezeBytes {
                count: 1,
                at: 4,
                test: self.test(ask)?,
            },
            Row::Integer(row) => self.plan_integer(ask, row)?,
            Row::ThreadSpawn => Kind::Spawn(self.plan_spawn(ask)?),
            Row::ThreadJoin => {
                let result = ask.element()?;
                let lay = ask.sized_lay(ask.call.depth, &result)?;
                let paths = ask.cell_paths(lay.as_ref())?;
                let head = match lay {
                    Some(lay) => Some(self.thread_head(ask, lay)?),
                    None => None,
                };
                Kind::Join {
                    thread: 1,
                    head,
                    paths,
                    free: self.fixed(ask, Fixed::Free)?,
                }
            }
        })
    }

    /// The plan of a row of the integers: the instruction its keys choose,
    /// on the arguments in the program that are integers.
    fn plan_integer(&mut self, ask: &mut Ask<'_, '_>, row: IntegerRow) -> Result<Kind, LowerError> {
        let operands = ask.integer_operands()?;
        let (signs, widths) = ask.integer_keys()?;
        let agree = |found: bool| match found {
            true => Ok(()),
            false => Err(LowerError::Internal {
                origin: ask.call.origin,
                what: "the keys of an operation on integers are not those of its operands",
            }),
        };
        let &[(first, signed, ty), ref rest @ ..] = operands.as_slice() else {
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
                let result = ask.call.result.clone();
                let &[to] = ask.leaves_of(&result)?.as_slice() else {
                    return Err(ask.internal("the result of a conversion is not one integer"));
                };
                agree(to.is_integer() && widths.contains(&to))?;
                return Ok(Kind::Convert {
                    x: first,
                    from: ty,
                    signed,
                    to,
                });
            }
            let (answer, to) = ask.answer_of_an_integer()?;
            agree(widths.contains(&to))?;
            return Ok(Kind::ConvertChecked {
                x: first,
                from: (ty, signed),
                to: (to, to_signed),
                checked: self.checked_of(ask, to)?,
                answer,
            });
        }
        let &[(second, _, _)] = rest else {
            return Err(ask.internal("an operation on integers that does not take two of them"));
        };
        agree(
            rest.iter()
                .all(|(_, sign, width)| (*sign, *width) == (signed, ty))
                && signs == [signed]
                && widths == [ty],
        )?;
        Ok(match shape {
            IntegerShape::Op(op) => Kind::Int {
                op,
                ty,
                a: first,
                b: second,
            },
            IntegerShape::Compare(op) => Kind::IntCompare {
                op,
                ty,
                a: first,
                b: second,
                dec: ask.decision()?,
            },
            IntegerShape::Checked(op) => Kind::IntChecked {
                op,
                signed,
                ty,
                a: first,
                b: second,
                checked: self.checked_of(ask, ty)?,
                answer: ask.answer(ty)?,
            },
            IntegerShape::Convert | IntegerShape::ConvertChecked => {
                return Err(ask.internal("a conversion that was not planned as one"));
            }
        })
    }

    /// The plan of `spawn(S, R, state, run)`: the layout of the block of the
    /// thread, the entry the thread starts at, and the `Result` of the call.
    fn plan_spawn(&mut self, ask: &mut Ask<'_, '_>) -> Result<Spawn, LowerError> {
        let state_ty = ask.element()?;
        let state = ask.leaves_of(&state_ty)?;
        let state_lay = ask.sized_lay(ask.call.depth, &state_ty)?;
        let state_paths = ask.cell_paths(state_lay.as_ref())?;
        let code = ask.code_of(3)?;
        // What `run` takes in the program is the state: its thread is
        // erased, and its `Host` and its `RootMask` are tokens.
        if code.params != state {
            return Err(ask.internal("what a thread runs does not take its state alone"));
        }
        let result_paths = ask.cell_paths(code.result_lay.as_ref())?;
        let (ok, error) = match ask.result_ctors()? {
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
            _ => return Err(ask.internal("the result of an extern is not the variant it declares")),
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
            state: 2,
            run: 3,
            block,
            run_field,
            state_field,
            state_paths,
            entry,
            malloc: self.fixed(ask, Fixed::Malloc)?,
            free: self.fixed(ask, Fixed::Free)?,
            test: self.test(ask)?,
            answer: ok,
        })
    }

    /// The head of the block of a thread as `join` reads it: the handle,
    /// then the result.
    fn thread_head(&mut self, ask: &mut Ask<'_, '_>, result: Lay) -> Result<LayoutId, LowerError> {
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
    /// An erased argument and a lend of a token cross as nothing.
    fn plan_symbol(&mut self, ask: &mut Ask<'_, '_>) -> Result<Kind, LowerError> {
        let (name, kind) = ask
            .cx
            .signature()
            .global(ask.call.extern_id)
            .map(|decl| (decl.name, decl.kind))
            .ok_or_else(|| ask.internal("a call names an extern the signature does not have"))?;
        if kind != GlobalKind::Extern {
            return Err(
                ask.internal("the table of externs was asked about a global that is no extern")
            );
        }
        let name = (ask.names)(name);
        let mut params = Vec::new();
        let mut ctypes = Vec::new();
        for (index, arg) in ask.call.args.iter().enumerate() {
            if !arg.presence.exists() {
                continue;
            }
            let Some(ctype) = ask.ctype(&arg.ty)? else {
                continue;
            };
            ctypes.push(ctype);
            params.push((index, ctype));
        }
        let result = ask.ctype(ask.call.result)?;
        let symbol = self.declare(ask, &name, ctypes, result)?;
        Ok(Kind::Symbol { symbol, params })
    }

    /// The C prototype of a definition C calls, read as the prototype of a
    /// symbol is: one C type for each binder that holds a leaf, and the C
    /// type of the result (`lang.md` 5). `call` holds the binders and the
    /// result of the definition, and names it where an extern stands.
    ///
    /// `None` when the definition has no C type: it takes or gives back an
    /// array by value, which C passes none of, or a code address, which C
    /// would call with its own convention, or a struct of more leaves than
    /// cross.
    pub fn prototype(
        cx: &mut Cx,
        levels: &mut LevelGraph,
        names: &dyn Fn(Name) -> String,
        leaves: &mut Leaves,
        call: &ExternCall<'_>,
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
                Some(Some(ctype)) => params.push(ctype),
                Some(None) => {}
                None => return Ok(None),
            }
        }
        let Some(result) = ask.crossing(call.result)? else {
            return Ok(None);
        };
        Ok(Some((params, result)))
    }

    /// The symbol of one of the fixed C functions, declared the first time.
    fn fixed(&mut self, ask: &mut Ask<'_, '_>, which: Fixed) -> Result<SymbolId, LowerError> {
        let (name, params, result) = which.signature();
        self.declare(ask, name, params, result)
    }

    /// Declares a C symbol once for the program. A second declaration with
    /// other C types is refused, even when they differ by a `const` alone:
    /// C has one prototype for a name.
    fn declare(
        &mut self,
        ask: &mut Ask<'_, '_>,
        name: &str,
        params: Vec<CType>,
        result: Option<CType>,
    ) -> Result<SymbolId, LowerError> {
        if let Some(id) = self.symbols.get(name).copied() {
            let same = ask
                .leaves
                .builder()
                .program()
                .symbol(id)
                .is_some_and(|symbol| symbol.params == params && symbol.result == result);
            if same {
                return Ok(id);
            }
            let first = ask
                .leaves
                .builder()
                .program()
                .symbol(id)
                .map(|symbol| (symbol.params.clone(), symbol.result))
                .unwrap_or_default();
            return Err(LowerError::SymbolHasTwoTypes {
                origin: ask.call.origin,
                declared: ask.call.extern_id,
                symbol: name.to_string(),
                first,
                second: (params, result),
            });
        }
        if !is_name(name) {
            return Err(ask.internal("an extern has a name that is no C symbol"));
        }
        let id = ask
            .leaves
            .builder_mut()
            .symbol(name, params, result)
            .map_err(|error| ask.built(&error))?;
        self.symbols.insert(name.to_string(), id);
        Ok(id)
    }

    /// The variant a checked operation on two words gives back.
    fn checked(&mut self, ask: &mut Ask<'_, '_>) -> Result<VariantId, LowerError> {
        self.checked_of(ask, Ty::I64)
    }

    /// The variant a checked operation at an integer type gives back. The
    /// sign is in the instruction, so the two signs of one width share it.
    fn checked_of(&mut self, ask: &mut Ask<'_, '_>, ty: Ty) -> Result<VariantId, LowerError> {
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
            },
            CtorDef {
                name: "overflow".to_string(),
                fields: Vec::new(),
            },
        ];
        let id = declare_variant(ask, name, ctors)?;
        self.checked.insert(ty, id);
        Ok(id)
    }

    /// The variant the test of two words or two addresses gives back.
    fn test(&mut self, ask: &mut Ask<'_, '_>) -> Result<VariantId, LowerError> {
        if let Some(id) = self.test {
            return Ok(id);
        }
        let ctors = vec![
            CtorDef {
                name: "equal".to_string(),
                fields: Vec::new(),
            },
            CtorDef {
                name: "differ".to_string(),
                fields: Vec::new(),
            },
        ];
        let id = declare_variant(ask, "ptr_test", ctors)?;
        self.test = Some(id);
        Ok(id)
    }
}

/// Declares a variant of the table's own under a name that no variant or
/// struct of the program has, appending `_N` while it is taken.
fn declare_variant(
    ask: &mut Ask<'_, '_>,
    base: &str,
    ctors: Vec<CtorDef>,
) -> Result<VariantId, LowerError> {
    let builder = ask.leaves.builder_mut();
    let number = builder.program().variants.len();
    let mut name = base.to_string();
    while type_name_taken(builder, &name) {
        name = format!("{name}_{number}");
    }
    builder
        .variant(&name, ctors)
        .map_err(|error| ask.built(&error))
}

/// Declares a struct of the table's own under a name that no variant or
/// struct of the program has: `base`, or `base_N`. A name the lowering gives
/// a record is rewritten so that no `_` of it stands before a digit.
fn declare_struct(
    ask: &mut Ask<'_, '_>,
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
fn build_entry(ask: &mut Ask<'_, '_>, entry: &Entry) -> Result<FuncId, LowerError> {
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
    let mut function = builder.function(func).map_err(refused)?;
    let (start, params) = function.block(&[Ty::Ptr]).map_err(refused)?;
    let [block] = params.as_slice() else {
        return Err(internal("a block has other parameters than it was given"));
    };
    function.at(start).map_err(refused)?;
    let mut out = Emit {
        function: &mut function,
        args: &[],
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
    let results = out.op(Op::CallCode {
        code: run,
        params: entry.params.clone(),
        results: entry.results.clone(),
        args: state,
    })?;
    if let Some((field, paths)) = &entry.result {
        let at = out.value(Op::FieldAddr {
            base: *block,
            of: entry.block,
            field: *field,
        })?;
        out.store_leaves(at, paths, &results)?;
    }
    out.end(End::Return(Vec::new()))?;
    function.finish().map_err(refused)?;
    Ok(func)
}

/// True when a variant or a struct of the program has this name: the two
/// share one namespace in the text form.
fn type_name_taken(builder: &Builder, name: &str) -> bool {
    let program = builder.program();
    program.variants.iter().any(|variant| variant.name == name)
        || program.layouts.iter().any(|layout| layout.name == name)
}

/// What planning one call reads.
struct Ask<'a, 'c> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    names: &'a dyn Fn(Name) -> String,
    leaves: &'a mut Leaves,
    call: &'a ExternCall<'c>,
}

impl Ask<'_, '_> {
    /// An error that only a defect of the compiler can give.
    fn internal(&self, what: &'static str) -> LowerError {
        LowerError::Internal {
            origin: self.call.origin,
            what,
        }
    }

    /// The error of the builder refusing what the table asked of it.
    fn built(&self, _error: &BuildError) -> LowerError {
        self.internal("the runtime IR refused what the table of externs declared")
    }

    /// The error of the table of leaves about a type: LUS6002 when the type
    /// has no layout, and a defect of the compiler otherwise.
    fn leaf_error(&mut self, error: LeafError, ty: &Value) -> LowerError {
        match error {
            LeafError::NoLayout(why) => {
                let forced = force(self.cx, ty.clone()).unwrap_or_else(|_| ty.clone());
                match quote(self.cx, self.call.depth, &forced, QuoteMode::Folded) {
                    Ok(term) => LowerError::NoLayout {
                        origin: self.call.origin,
                        ty: term,
                        why,
                    },
                    Err(_) => self.internal("a type with no layout could not be printed"),
                }
            }
            LeafError::Core(_) => self.internal("the core refused a type an extern names"),
            LeafError::Build(_) => self.internal("the runtime IR refused the layout of a type"),
            LeafError::Internal(what) => self.internal(what),
            // A type deeper than the walk goes is a limit of the compiler
            // (`lang.md` section 8, LUS9002), not a defect of it.
            LeafError::TooDeep => LowerError::TooDeep {
                origin: self.call.origin,
            },
        }
    }

    fn leaves_of(&mut self, ty: &Value) -> Result<Vec<Ty>, LowerError> {
        let found = self
            .leaves
            .leaves_of(self.cx, self.levels, self.names, self.call.depth, ty);
        found.map_err(|error| self.leaf_error(error, ty))
    }

    fn lay_of(&mut self, ty: &Value) -> Result<Lay, LowerError> {
        let found = self
            .leaves
            .lay_of(self.cx, self.levels, self.names, self.call.depth, ty);
        found.map_err(|error| self.leaf_error(error, ty))
    }

    /// The leaves of a type that stands under `depth` variables.
    fn leaves_under(&mut self, depth: Lvl, ty: &Value) -> Result<Vec<Ty>, LowerError> {
        let found = self
            .leaves
            .leaves_of(self.cx, self.levels, self.names, depth, ty);
        found.map_err(|error| self.leaf_error(error, ty))
    }

    /// What a cell of a type under `depth` variables holds, or `None` when
    /// the type has no size and a cell of it takes no byte.
    fn sized_lay(&mut self, depth: Lvl, ty: &Value) -> Result<Option<Lay>, LowerError> {
        let found = self
            .leaves
            .lay_of(self.cx, self.levels, self.names, depth, ty);
        match found {
            Ok(lay) => Ok(Some(lay)),
            Err(LeafError::NoLayout(NoLayout::NoSize)) => Ok(None),
            Err(error) => Err(self.leaf_error(error, ty)),
        }
    }

    /// What the function value in argument `index` takes and gives back in
    /// the program, as a call through it is lowered, and what a cell of its
    /// result holds.
    fn code_of(&mut self, index: usize) -> Result<Code, LowerError> {
        let ty = self
            .call
            .args
            .get(index)
            .map(|arg| arg.ty.clone())
            .ok_or_else(|| self.internal("an argument of an extern is missing"))?;
        let forced = force(self.cx, ty)
            .map_err(|_| self.internal("an argument of an extern whose type is no type"))?;
        let Value::Pi(pi, _) = forced else {
            return Err(self.internal("a thread runs a value that is no function"));
        };
        let origin = self.call.origin;
        let depth = self.call.depth;
        let fields = open_fields(self.cx, self.levels, pi.telescope, pi.env.clone(), depth)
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
    fn element(&self) -> Result<Value, LowerError> {
        self.call
            .args
            .first()
            .and_then(|arg| arg.value.clone())
            .ok_or_else(|| self.internal("the type argument of an extern is not given"))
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

    /// A read of a cell of `T` at the address in argument `at`, or at cell
    /// `index` of the array there. `volatile` says the cell is a register of
    /// the hardware.
    fn load(
        &mut self,
        at: usize,
        index: Option<usize>,
        volatile: bool,
    ) -> Result<Kind, LowerError> {
        let of = self.cell_lay()?;
        let paths = self.cell_paths(of.as_ref())?;
        Ok(Kind::Load {
            at,
            index,
            of,
            paths,
            volatile,
        })
    }

    /// A write of argument `value` into a cell of `T` at the address in
    /// argument `at`, or at cell `index` of the array there. `volatile` says
    /// the cell is a register of the hardware.
    fn store(
        &mut self,
        at: usize,
        index: Option<usize>,
        value: usize,
        volatile: bool,
    ) -> Result<Kind, LowerError> {
        let of = self.cell_lay()?;
        let paths = self.cell_paths(of.as_ref())?;
        Ok(Kind::Store {
            at,
            index,
            value,
            of,
            paths,
            volatile,
        })
    }

    /// The decision variant of the call's result: a `Dec` is one leaf.
    fn decision(&mut self) -> Result<VariantId, LowerError> {
        let result = self.call.result.clone();
        match self.leaves_of(&result)?.as_slice() {
            [Ty::Variant(id)] => Ok(*id),
            _ => Err(self.internal("the result of a comparison is not one variant")),
        }
    }

    /// The result of `compare_exchange`: the word found, then its `Dec`,
    /// which is one tag.
    fn found_and_decision(&mut self) -> Result<VariantId, LowerError> {
        let result = self.call.result.clone();
        match self.leaves_of(&result)?.as_slice() {
            [Ty::I64, Ty::Variant(id)] => Ok(*id),
            _ => {
                Err(self
                    .internal("the result of a compare and exchange is not a word and one variant"))
            }
        }
    }

    /// The order a key of the call names: a constructor of `Order` of
    /// `atomic.lus`, closed at every instance (`lang.md` 2.15 and 4.10). The
    /// checker refuses an order its instruction does not admit, so one that
    /// reaches here is a defect.
    fn order(&mut self, index: usize, admits: fn(Order) -> bool) -> Result<Order, LowerError> {
        let value = self
            .call
            .args
            .get(index)
            .and_then(|arg| arg.value.clone())
            .ok_or_else(|| self.internal("the order of an atomic instruction is not given"))?;
        let forced = force(self.cx, value)
            .map_err(|_| self.internal("the order of an atomic instruction is no value"))?;
        let Value::Ctor(ctor, fields) = forced else {
            return Err(
                self.internal("the order of an atomic instruction is not closed at its instance")
            );
        };
        let name = self
            .cx
            .signature()
            .ctor(ctor)
            .map(|decl| (self.names)(decl.name))
            .ok_or_else(|| self.internal("an order names a constructor the signature lacks"))?;
        let order = match name.as_str() {
            "Relaxed" => Order::Relaxed,
            "Acquire" => Order::Acquire,
            "Release" => Order::Release,
            "AcquireRelease" => Order::AcquireRelease,
            "Sequential" => Order::Sequential,
            _ => return Err(self.internal("the order of an atomic instruction is no `Order`")),
        };
        if !fields.is_empty() || !admits(order) {
            return Err(self.internal("an atomic instruction at an order it does not admit"));
        }
        Ok(order)
    }

    /// The arguments of the call that are integers in the program, in
    /// order: the number of each, whether its type is signed, and its width.
    fn integer_operands(&mut self) -> Result<Vec<(usize, bool, Ty)>, LowerError> {
        let mut found = Vec::new();
        for (index, arg) in self.call.args.iter().enumerate() {
            if arg.presence == Presence::Erased {
                continue;
            }
            let integer = self
                .leaves
                .integer_of(self.cx, self.levels, self.names, &arg.ty);
            match integer {
                Ok(Some((signed, ty))) => found.push((index, signed, ty)),
                Ok(None) => {}
                Err(error) => return Err(self.leaf_error(error, &arg.ty)),
            }
        }
        Ok(found)
    }

    /// The keys of the call that are a sign or a width of `machine.lus`,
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
            None => Err(self.internal("the result of an extern is not the variant it declares")),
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
            _ => Err(self.internal("the result of an extern is not the variant it declares")),
        }
    }

    /// The `Result` of the call's result, whose two constructors each hold
    /// one address: `Ok` first and `Error` second, as the prelude declares
    /// them.
    fn result(&mut self) -> Result<Answer, LowerError> {
        let (id, ctors) = self.result_ctors()?;
        match ctors.as_slice() {
            [ok, error] if ok.as_slice() == [Ty::Ptr] && error.as_slice() == [Ty::Ptr] => {
                Ok(Answer {
                    variant: id,
                    held: 0,
                    empty: 1,
                })
            }
            _ => Err(self.internal("the result of an extern is not the variant it declares")),
        }
    }

    /// The variant of the call's result and the leaves of each constructor.
    fn result_ctors(&mut self) -> Result<(VariantId, Vec<Vec<Ty>>), LowerError> {
        let result = self.call.result.clone();
        let [Ty::Variant(id)] = self.leaves_of(&result)?[..] else {
            return Err(self.internal("the result of an extern is not the variant it declares"));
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

    /// The C type a value of a type crosses as when C calls the program:
    /// `Some(None)` when it has no leaf and nothing crosses, and `None` when
    /// it has no C type.
    fn crossing(&mut self, ty: &Value) -> Result<Option<Option<CType>>, LowerError> {
        if self.leaves_of(ty)?.is_empty() {
            return Ok(Some(None));
        }
        let forced =
            force(self.cx, ty.clone()).map_err(|_| self.internal("a type that is no type"))?;
        if !matches!(forced, Value::Lent(..)) {
            let lay = self.lay_of(ty)?;
            let mut held = &lay;
            while let Lay::Unaligned(of) = held {
                held = of;
            }
            if matches!(held, Lay::Array { .. }) {
                return Ok(None);
            }
        }
        let Some(ctype) = self.ctype(ty)? else {
            return Ok(Some(None));
        };
        let program = self.leaves.builder().program();
        Ok(crosses(program, ctype).then_some(Some(ctype)))
    }

    /// The C type of a value of a type, or `None` when it has no leaf.
    fn ctype(&mut self, ty: &Value) -> Result<Option<CType>, LowerError> {
        if self.leaves_of(ty)?.is_empty() {
            return Ok(None);
        }
        // A lend is an address whatever it lends, even an array whose length
        // runs, or `Str`; C reads through a reader and writes through a
        // writer (`lang.md` 5).
        let forced =
            force(self.cx, ty.clone()).map_err(|_| self.internal("a type that is no type"))?;
        if let Value::Lent(kind, _) = forced {
            return Ok(Some(match kind {
                LendKind::Ref => CType::ConstPtr,
                LendKind::Mut => CType::Leaf(Ty::Ptr),
            }));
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
            Lay::Leaf(leaf) => CType::Leaf(*leaf),
            Lay::Struct(id) => CType::Struct(*id),
            Lay::Array { .. } | Lay::Unaligned(_) => {
                return Err(self.internal("C passes no array by value"));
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

/// The plan of `spawn`.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Spawn {
    /// The argument that is the state.
    state: usize,
    /// The argument that is the function the thread runs.
    run: usize,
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
}

/// A variant of two constructors, one that holds the value and one that
/// holds nothing or the fallback, with the numbers of both.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Answer {
    variant: VariantId,
    held: u32,
    empty: u32,
}

/// The plan of `alloc` and `alloc_array`.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Alloc {
    /// What one cell holds, or `None` when it has no size.
    lay: Option<Lay>,
    /// The argument that counts the cells of an array.
    count: Option<usize>,
    malloc: SymbolId,
    /// The variant of the test of the address against null.
    test: VariantId,
    /// The variant of the checked product, for an array.
    checked: Option<VariantId>,
    answer: Answer,
}

/// The plan of `resize_array`.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Resize {
    /// The argument that is the block to resize.
    buf: usize,
    /// The argument that counts the cells it is to hold.
    count: usize,
    /// What one cell holds, or `None` when it has no size.
    lay: Option<Lay>,
    /// `malloc`, for a new size of zero bytes.
    malloc: SymbolId,
    realloc: SymbolId,
    /// `free`, for the old block once a block of zero bytes replaced it.
    free: SymbolId,
    test: VariantId,
    checked: VariantId,
    /// The `Result`: `Ok` with the new address, `Error` with the old one
    /// when it gives it back.
    answer: Answer,
    /// The error holds the address of the block that stays.
    gives_back: bool,
}

/// What a call of an extern lowers to, decided with every id it needs.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Plan {
    kind: Kind,
    origin: Origin,
    /// How many arguments the call has, binders of every mark counted.
    args: usize,
    /// The arguments the library writes, by their number among all of
    /// them: every one but the hidden `Place` binders.
    kept: Vec<usize>,
}

/// The shapes of the plans. A field that names an argument holds its number
/// among the binders the library writes, the hidden `Place` binders left
/// out.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Kind {
    Less {
        a: usize,
        b: usize,
        dec: VariantId,
    },
    Equal {
        a: usize,
        b: usize,
        dec: VariantId,
    },
    Add {
        a: usize,
        b: usize,
    },
    Succ {
        x: usize,
    },
    Sub {
        a: usize,
        b: usize,
    },
    Half {
        x: usize,
    },
    AddChecked {
        a: usize,
        b: usize,
        checked: VariantId,
        answer: Answer,
    },
    /// One operation on two integers of a type.
    Int {
        op: IntOp,
        ty: Ty,
        a: usize,
        b: usize,
    },
    /// One comparison of two integers of a type.
    IntCompare {
        op: Compare,
        ty: Ty,
        a: usize,
        b: usize,
        dec: VariantId,
    },
    /// One checked operation on two integers of a type, then the variant
    /// of the result type.
    IntChecked {
        op: CheckedOp,
        signed: bool,
        ty: Ty,
        a: usize,
        b: usize,
        checked: VariantId,
        answer: Answer,
    },
    /// The bits of an integer at another width.
    Convert {
        x: usize,
        from: Ty,
        signed: bool,
        to: Ty,
    },
    /// The number of an integer at another type, each with its sign, then
    /// the variant of the result type.
    ConvertChecked {
        x: usize,
        from: (Ty, bool),
        to: (Ty, bool),
        checked: VariantId,
        answer: Answer,
    },
    /// The address given, moved.
    Same {
        from: usize,
    },
    Alloc(Alloc),
    Resize(Resize),
    Free {
        ptr: usize,
        free: SymbolId,
    },
    Split {
        buf: usize,
        at: usize,
        of: Option<Lay>,
    },
    MoveArray {
        src: usize,
        dst: usize,
        count: usize,
        lay: Option<Lay>,
        memmove: SymbolId,
    },
    Alloca {
        count: usize,
        of: Option<Lay>,
    },
    Puts {
        text: usize,
        puts: SymbolId,
    },
    Exit {
        status: usize,
        exit: SymbolId,
    },
    /// A load of each leaf of a cell, at an address or at a cell of the
    /// array there.
    Load {
        at: usize,
        index: Option<usize>,
        /// What the cell holds, or `None` when it has no size.
        of: Option<Lay>,
        paths: LeafPaths,
        /// Every load is kept as it is written: the cell is a register.
        volatile: bool,
    },
    /// A store of each leaf of a value into a cell.
    Store {
        at: usize,
        index: Option<usize>,
        value: usize,
        of: Option<Lay>,
        paths: LeafPaths,
        /// Every store is kept as it is written: the cell is a register.
        volatile: bool,
    },
    /// No instruction: the arguments were computed, and none is used.
    Nothing,
    /// The address of a cell of an array.
    Cell {
        at: usize,
        index: usize,
        of: Option<Lay>,
    },
    Symbol {
        symbol: SymbolId,
        /// Each argument that crosses, with its C type.
        params: Vec<(usize, CType)>,
    },
    AtomicLoad {
        at: usize,
        order: Order,
    },
    AtomicStore {
        at: usize,
        value: usize,
        order: Order,
    },
    AtomicExchange {
        at: usize,
        expected: usize,
        desired: usize,
        success: Order,
        failure: Order,
        dec: VariantId,
    },
    /// `fetch_add`, or `fetch_sub` when `sub` says so.
    AtomicArith {
        sub: bool,
        at: usize,
        by: usize,
        order: Order,
    },
    Fence {
        order: Order,
    },
    Address {
        at: usize,
    },
    /// The address in `at`, at the number in `number`.
    WithAddress {
        at: usize,
        number: usize,
    },
    Expose {
        at: usize,
    },
    FromExposed {
        number: usize,
    },
    ByteOf {
        number: usize,
    },
    NumberOf {
        byte: usize,
    },
    CopyBytes {
        src: usize,
        dst: usize,
        count: usize,
        memcpy: SymbolId,
    },
    /// `freeze_bytes`: the count, the address of the bytes, and the variant
    /// of the test that ends the loop.
    FreezeBytes {
        count: usize,
        at: usize,
        test: VariantId,
    },
    Spawn(Spawn),
    /// `join`: the argument that is the handle, the head of the block when
    /// the result has a size, and where each leaf of the result sits.
    Join {
        thread: usize,
        head: Option<LayoutId>,
        paths: LeafPaths,
        free: SymbolId,
    },
}

impl Plan {
    /// Writes the call into the function, at the end of the open block `at`,
    /// with one list of leaves for each argument (empty for one that is
    /// `Erased` or `Empty`). An allocation adds blocks and leaves the block
    /// where they meet open.
    pub fn emit(
        &self,
        function: &mut FunctionBuilder<'_>,
        at: BlockId,
        args: &[Vec<ValueId>],
    ) -> Result<Lowered, LowerError> {
        if args.len() != self.args {
            return Err(self.internal("a call of an extern with the wrong number of arguments"));
        }
        let written: Vec<Vec<ValueId>> = self
            .kept
            .iter()
            .filter_map(|index| args.get(*index).cloned())
            .collect();
        let mut out = Emit {
            function,
            args: &written,
            origin: self.origin,
        };
        let value = |leaves: Vec<ValueId>| Lowered {
            leaves,
            block: at,
            ended: false,
        };
        Ok(match &self.kind {
            Kind::Less { a, b, dec } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Less { a, b, dec: *dec })?)
            }
            Kind::Equal { a, b, dec } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Equal { a, b, dec: *dec })?)
            }
            Kind::Add { a, b } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Add {
                    a,
                    b,
                    no_wrap: true,
                })?)
            }
            Kind::Succ { x } => {
                let a = out.one(*x)?;
                let b = out.value(Op::ConstI64(1))?;
                value(out.op(Op::Add {
                    a,
                    b,
                    no_wrap: true,
                })?)
            }
            Kind::Sub { a, b } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Sub {
                    a,
                    b,
                    no_wrap: true,
                })?)
            }
            Kind::Half { x } => {
                let a = out.one(*x)?;
                value(out.op(Op::ShiftRight { a, by: 1 })?)
            }
            Kind::AddChecked {
                a,
                b,
                checked,
                answer,
            } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                let sum = out.value(Op::AddChecked {
                    a,
                    b,
                    option: *checked,
                })?;
                out.answer_of(at, sum, Ty::I64, *answer)?
            }
            Kind::Int { op, ty, a, b } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                value(out.op(Op::Int {
                    op: *op,
                    ty: *ty,
                    a,
                    b,
                })?)
            }
            Kind::IntCompare { op, ty, a, b, dec } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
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
                a,
                b,
                checked,
                answer,
            } => {
                let (a, b) = (out.one(*a)?, out.one(*b)?);
                let found = out.value(Op::IntChecked {
                    op: *op,
                    signed: *signed,
                    ty: *ty,
                    a,
                    b,
                    option: *checked,
                })?;
                out.answer_of(at, found, *ty, *answer)?
            }
            Kind::Convert {
                x,
                from,
                signed,
                to,
            } => {
                let a = out.one(*x)?;
                value(out.op(Op::Convert {
                    from: *from,
                    signed: *signed,
                    to: *to,
                    a,
                })?)
            }
            Kind::ConvertChecked {
                x,
                from,
                to,
                checked,
                answer,
            } => {
                let a = out.one(*x)?;
                let found = out.value(Op::ConvertChecked {
                    from: from.0,
                    from_signed: from.1,
                    to: to.0,
                    to_signed: to.1,
                    a,
                    option: *checked,
                })?;
                out.answer_of(at, found, to.0, *answer)?
            }
            Kind::Same { from } => value(vec![out.one(*from)?]),
            Kind::Load {
                at: base,
                index,
                of,
                paths,
                volatile,
            } => {
                let cell = out.cell(*base, *index, of.as_ref())?;
                let mut leaves = Vec::with_capacity(paths.len());
                for (path, ty) in paths {
                    let from = out.leaf_address(cell, path)?;
                    leaves.push(out.value(Op::Load {
                        from,
                        ty: *ty,
                        volatile: *volatile,
                        unaligned: is_unaligned(path),
                    })?);
                }
                value(leaves)
            }
            Kind::Store {
                at: base,
                index,
                value: written,
                of,
                paths,
                volatile,
            } => {
                let cell = out.cell(*base, *index, of.as_ref())?;
                let leaves = out.arg(*written)?.to_vec();
                if leaves.len() != paths.len() {
                    return Err(
                        out.internal("a value stored with other leaves than its cell holds")
                    );
                }
                for ((path, _), leaf) in paths.iter().zip(leaves) {
                    let to = out.leaf_address(cell, path)?;
                    out.op(Op::Store {
                        to,
                        value: leaf,
                        volatile: *volatile,
                        unaligned: is_unaligned(path),
                    })?;
                }
                value(Vec::new())
            }
            Kind::Nothing => value(Vec::new()),
            Kind::Cell {
                at: base,
                index,
                of,
            } => value(vec![out.cell(*base, Some(*index), of.as_ref())?]),
            Kind::Alloc(alloc) => out.alloc(at, alloc)?,
            Kind::Resize(resize) => out.resize(at, resize)?,
            Kind::Free { ptr, free } => {
                let ptr = out.one(*ptr)?;
                out.op(Op::CallSymbol {
                    symbol: *free,
                    args: vec![CArg::Leaf(ptr)],
                })?;
                value(Vec::new())
            }
            Kind::Split { buf, at: index, of } => {
                let (base, index) = (out.one(*buf)?, out.one(*index)?);
                let right = match of {
                    // A place of no size takes no byte, so every element of
                    // the array is at its base.
                    None => base,
                    Some(of) => out.value(Op::ElemAddr {
                        base,
                        of: of.clone(),
                        index,
                        in_bounds: true,
                    })?,
                };
                value(vec![base, right])
            }
            Kind::MoveArray {
                src,
                dst,
                count,
                lay,
                memmove,
            } => {
                let (src, dst, count) = (out.one(*src)?, out.one(*dst)?, out.one(*count)?);
                // Cells of no size take no byte, and there is nothing to move.
                if let Some(lay) = lay {
                    let size = out.value(Op::SizeOf(lay.clone()))?;
                    let bytes = out.value(Op::Mul {
                        a: size,
                        b: count,
                        no_wrap: false,
                    })?;
                    out.op(Op::CallSymbol {
                        symbol: *memmove,
                        args: vec![CArg::Leaf(dst), CArg::Leaf(src), CArg::Leaf(bytes)],
                    })?;
                }
                value(Vec::new())
            }
            Kind::Alloca { count, of } => {
                let count = out.one(*count)?;
                // Cells of no size take no byte: an array of none is an
                // address all the same.
                let (of, count) = match of {
                    Some(of) => (of.clone(), count),
                    None => (Lay::Leaf(Ty::I64), out.value(Op::ConstI64(0))?),
                };
                value(out.op(Op::Alloca { of, count })?)
            }
            Kind::Puts { text, puts } => {
                let text = out.one(*text)?;
                out.op(Op::CallSymbol {
                    symbol: *puts,
                    args: vec![CArg::Leaf(text)],
                })?;
                value(Vec::new())
            }
            Kind::Exit { status, exit } => {
                let status = out.one(*status)?;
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
            Kind::Symbol { symbol, params } => {
                let mut crossing = Vec::with_capacity(params.len());
                for (index, ctype) in params {
                    let leaves = out.arg(*index)?;
                    crossing.push(match ctype {
                        CType::Struct(id) => CArg::Struct(*id, leaves.to_vec()),
                        CType::Leaf(_) | CType::Signed(_) | CType::ConstPtr | CType::Int => {
                            match leaves {
                                [one] => CArg::Leaf(*one),
                                _ => {
                                    return Err(out.internal(
                                        "an argument of a C symbol has other leaves than its C type",
                                    ));
                                }
                            }
                        }
                    });
                }
                value(out.op(Op::CallSymbol {
                    symbol: *symbol,
                    args: crossing,
                })?)
            }
            Kind::AtomicLoad { at: cell, order } => {
                let from = out.one(*cell)?;
                value(out.op(Op::AtomicLoad {
                    from,
                    order: *order,
                })?)
            }
            Kind::AtomicStore {
                at: cell,
                value: written,
                order,
            } => {
                let (to, written) = (out.one(*cell)?, out.one(*written)?);
                value(out.op(Op::AtomicStore {
                    to,
                    value: written,
                    order: *order,
                })?)
            }
            Kind::AtomicExchange {
                at: cell,
                expected,
                desired,
                success,
                failure,
                dec,
            } => {
                let (cell, expected, desired) =
                    (out.one(*cell)?, out.one(*expected)?, out.one(*desired)?);
                value(out.op(Op::AtomicExchange {
                    at: cell,
                    expected,
                    desired,
                    success: *success,
                    failure: *failure,
                    dec: *dec,
                })?)
            }
            Kind::AtomicArith {
                sub,
                at: cell,
                by,
                order,
            } => {
                let (cell, by) = (out.one(*cell)?, out.one(*by)?);
                let order = *order;
                value(out.op(match sub {
                    true => Op::AtomicSub {
                        at: cell,
                        by,
                        order,
                    },
                    false => Op::AtomicAdd {
                        at: cell,
                        by,
                        order,
                    },
                })?)
            }
            Kind::Fence { order } => value(out.op(Op::Fence { order: *order })?),
            Kind::Address { at: from } => {
                let of = out.one(*from)?;
                value(out.op(Op::Address { of })?)
            }
            Kind::WithAddress { at: from, number } => {
                let (base, number) = (out.one(*from)?, out.one(*number)?);
                // The difference wraps where the new number is below the old
                // one, and so does the sum that undoes it.
                let old = out.value(Op::Address { of: base })?;
                let by = out.value(Op::Sub {
                    a: number,
                    b: old,
                    no_wrap: false,
                })?;
                value(out.op(Op::Offset { base, by })?)
            }
            Kind::Expose { at: from } => {
                let of = out.one(*from)?;
                value(out.op(Op::Expose { of })?)
            }
            Kind::FromExposed { number } => {
                let number = out.one(*number)?;
                value(out.op(Op::FromExposed { number })?)
            }
            Kind::ByteOf { number } => {
                let number = out.one(*number)?;
                value(out.op(Op::ByteOf { number })?)
            }
            Kind::NumberOf { byte } => {
                let byte = out.one(*byte)?;
                value(out.op(Op::NumberOf { byte })?)
            }
            Kind::CopyBytes {
                src,
                dst,
                count,
                memcpy,
            } => {
                let (src, dst, count) = (out.one(*src)?, out.one(*dst)?, out.one(*count)?);
                out.op(Op::CallSymbol {
                    symbol: *memcpy,
                    args: vec![CArg::Leaf(dst), CArg::Leaf(src), CArg::Leaf(count)],
                })?;
                value(Vec::new())
            }
            Kind::FreezeBytes {
                count,
                at: bytes,
                test,
            } => out.freeze_bytes(at, *count, *bytes, *test)?,
            Kind::Spawn(spawn) => out.spawn(at, spawn)?,
            Kind::Join {
                thread,
                head,
                paths,
                free,
            } => {
                let block = out.one(*thread)?;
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
                        out.load_leaves(result, paths)?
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
struct Emit<'f, 'b, 'a> {
    function: &'f mut FunctionBuilder<'b>,
    args: &'a [Vec<ValueId>],
    origin: Origin,
}

impl Emit<'_, '_, '_> {
    fn internal(&self, what: &'static str) -> LowerError {
        LowerError::Internal {
            origin: self.origin,
            what,
        }
    }

    fn built(&self, _error: BuildError) -> LowerError {
        self.internal("the runtime IR refused an instruction of an extern")
    }

    fn arg(&self, index: usize) -> Result<&[ValueId], LowerError> {
        self.args
            .get(index)
            .map(Vec::as_slice)
            .ok_or_else(|| self.internal("an argument of an extern is missing"))
    }

    /// The one leaf of an argument.
    fn one(&self, index: usize) -> Result<ValueId, LowerError> {
        match self.arg(index)? {
            [leaf] => Ok(*leaf),
            _ => Err(self.internal("an argument of an extern is not one leaf")),
        }
    }

    fn op(&mut self, op: Op) -> Result<Vec<ValueId>, LowerError> {
        self.function.op(op).map_err(|error| self.built(error))
    }

    /// The one value an instruction defines.
    fn value(&mut self, op: Op) -> Result<ValueId, LowerError> {
        match self.op(op)?.as_slice() {
            [one] => Ok(*one),
            _ => Err(self.internal("an instruction gave other than one value")),
        }
    }

    fn block(&mut self, params: &[Ty]) -> Result<(BlockId, Vec<ValueId>), LowerError> {
        self.function
            .block(params)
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
        self.function.at(block).map_err(|error| self.built(error))
    }

    fn end(&mut self, end: End) -> Result<(), LowerError> {
        self.function.end(end).map_err(|error| self.built(error))
    }

    /// The address of the cell an instruction works on: the address in
    /// argument `at`, or of cell `index` of the array there. The index is in
    /// bounds or one past the end, which the call owes (`lang.md` 2.10).
    fn cell(
        &mut self,
        at: usize,
        index: Option<usize>,
        of: Option<&Lay>,
    ) -> Result<ValueId, LowerError> {
        let base = self.one(at)?;
        match (index, of) {
            (Some(index), Some(of)) => {
                let index = self.one(index)?;
                self.value(Op::ElemAddr {
                    base,
                    of: of.clone(),
                    index,
                    in_bounds: true,
                })
            }
            // A cell of no size takes no byte, so every cell of the array
            // is at its base.
            _ => Ok(base),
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
                Access::Unaligned => at,
            };
        }
        Ok(at)
    }

    /// A load of each leaf of a cell, in order.
    fn load_leaves(
        &mut self,
        cell: ValueId,
        paths: &LeafPaths,
    ) -> Result<Vec<ValueId>, LowerError> {
        let mut leaves = Vec::with_capacity(paths.len());
        for (path, ty) in paths {
            let from = self.leaf_address(cell, path)?;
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
    ) -> Result<(), LowerError> {
        if leaves.len() != paths.len() {
            return Err(self.internal("a value stored with other leaves than its cell holds"));
        }
        for ((path, _), leaf) in paths.iter().zip(leaves) {
            let to = self.leaf_address(cell, path)?;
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
        count: usize,
        bytes: usize,
        test: VariantId,
    ) -> Result<Lowered, LowerError> {
        let (count, base) = (self.one(count)?, self.one(bytes)?);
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
        let below = self.value(Op::Less {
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
        let next = self.value(Op::Add {
            a: index,
            b: one,
            no_wrap: true,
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
        let state = self.arg(plan.state)?.to_vec();
        let run = self.one(plan.run)?;
        let (got, _) = self.block(&[])?;
        let (undo, _) = self.block(&[])?;
        let (made, _) = self.block(&[])?;
        let (failed, _) = self.block(&[])?;
        let (join, result) = self.block(&[Ty::Variant(plan.answer.variant)])?;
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
            self.store_leaves(state_at, &plan.state_paths, &state)?;
        }
        // The handle is the first word of the block.
        let status = self.value(Op::ThreadCreate {
            handle: block,
            entry: plan.entry,
            arg: block,
        })?;
        let zero = self.value(Op::ConstI64(0))?;
        let started = self.value(Op::Equal {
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
        self.make(plan.answer.variant, plan.answer.held, vec![block], join)?;
        self.at(failed)?;
        self.make(plan.answer.variant, plan.answer.empty, state, join)?;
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
    fn answer_of(
        &mut self,
        at: BlockId,
        found: ValueId,
        held: Ty,
        answer: Answer,
    ) -> Result<Lowered, LowerError> {
        let sum = found;
        let (fits, held) = self.block(&[held])?;
        let (over, _) = self.block(&[])?;
        let (join, result) = self.block(&[Ty::Variant(answer.variant)])?;
        self.at(at)?;
        self.end(End::Switch {
            on: sum,
            arms: vec![(0, fits), (1, over)],
        })?;
        self.at(fits)?;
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
    /// `over`. The open block ends.
    fn checked_bytes(
        &mut self,
        lay: Option<Lay>,
        count: ValueId,
        checked: VariantId,
        fits: BlockId,
        over: BlockId,
    ) -> Result<(), LowerError> {
        let size = match lay {
            Some(lay) => self.value(Op::SizeOf(lay))?,
            None => self.value(Op::ConstI64(0))?,
        };
        let product = self.value(Op::MulChecked {
            a: size,
            b: count,
            option: checked,
        })?;
        self.end(End::Switch {
            on: product,
            arms: vec![(0, fits), (1, over)],
        })
    }

    /// `alloc` and `alloc_array`: the size in bytes, checked against
    /// overflow for an array, then `malloc`, then the test of its address
    /// against null. Null and an overflow are the empty constructor; any
    /// other address is the one that holds it.
    fn alloc(&mut self, at: BlockId, plan: &Alloc) -> Result<Lowered, LowerError> {
        let Alloc {
            lay,
            count,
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
        let (call, bytes) = match (count, checked) {
            (Some(count), Some(checked)) => {
                let count = self.one(count)?;
                let (call, bytes) = self.block_of_one(Ty::I64)?;
                self.at(at)?;
                self.checked_bytes(lay, count, checked, call, none)?;
                (call, bytes)
            }
            (None, _) => {
                self.at(at)?;
                let size = match lay {
                    Some(lay) => self.value(Op::SizeOf(lay))?,
                    None => self.value(Op::ConstI64(0))?,
                };
                (at, size)
            }
            (Some(_), None) => {
                return Err(self.internal("an array allocation with no checked product"));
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
            buf,
            count,
            lay,
            malloc,
            realloc,
            free,
            test,
            checked,
            answer,
            gives_back,
        } = plan.clone();
        let (buf, count) = (self.one(buf)?, self.one(count)?);
        let (fits, bytes) = self.block_of_one(Ty::I64)?;
        let (call, _) = self.block(&[])?;
        let (empty, _) = self.block(&[])?;
        let (freed, _) = self.block(&[])?;
        let (got, _) = self.block(&[])?;
        let (failed, _) = self.block(&[])?;
        let (join, result) = self.block(&[Ty::Variant(answer.variant)])?;
        self.at(at)?;
        self.checked_bytes(lay, count, checked, fits, failed)?;
        self.at(fits)?;
        let zero = self.value(Op::ConstI64(0))?;
        let nothing = self.value(Op::Equal {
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
        let kept = if gives_back { vec![buf] } else { Vec::new() };
        self.make(answer.variant, answer.empty, kept, join)?;
        self.at(join)?;
        Ok(Lowered {
            leaves: result,
            block: join,
            ended: false,
        })
    }

    /// Makes a constructor of a variant in the open block and jumps with it
    /// to `join`.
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
