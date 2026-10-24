//! The atomic instructions as LLVM writes them (`lang.md` 4.10 and 5): the
//! name of an order, the branch that keeps a load from passing a later
//! store, and the barriers that keep a store from passing a write of a
//! sequential cell before it and a load from passing a read of one after
//! it.

use std::fmt::Write as _;

use crate::layout::Target;
use crate::rir::Order;

/// How LLVM writes an order. Its `monotonic` is the `relaxed` of C11.
pub fn order_text(order: Order) -> &'static str {
    match order {
        Order::Relaxed => "monotonic",
        Order::Acquire => "acquire",
        Order::Release => "release",
        Order::AcquireRelease => "acq_rel",
        Order::Sequential | Order::SequentialCell => "seq_cst",
    }
}

/// Writes, after a read that does not acquire, a branch on the value read,
/// where the target needs one (`lang.md` 5): a load never passes a later
/// store, and on Arm a store is not done before a branch that comes before it
/// is decided. The branch goes to the instruction after it either way. It is
/// written in assembly, with the value as its input and memory as what it
/// clobbers, so the optimizer neither drops it nor moves a store over it.
/// On x86 no load passes a store, and nothing is written.
pub fn branch_on_read(out: &mut String, target: Target, value: &str) {
    if !target.loads_pass_stores() {
        return;
    }
    let _ = writeln!(
        out,
        "  call void asm sideeffect \"cbnz ${{0:x}}, 1f\\0A1:\", \"r,~{{memory}}\"(i64 {value}) nounwind"
    );
}

/// Writes, after an instruction that writes a sequential cell, a full
/// barrier, where the target needs one (`lang.md` 4.10 and 5): a read of a
/// sequential cell reads the last write, so such a write is done before any
/// access that comes after it in its thread, and on Arm the store that
/// releases may be done after a plain store that follows it. The barrier is
/// a `seq_cst` fence, `dmb ish` on Arm, which the optimizer neither drops nor
/// moves a store over. An instruction at `.Sequential` over a `Cell` gives
/// what `.Acquire` and `.Release` give, and has none. On x86 the store is an
/// exchange, and nothing is written.
pub fn barrier_after_store(out: &mut String, target: Target, order: Order) {
    if order == Order::SequentialCell && target.stores_pass_sequential_stores() {
        let _ = writeln!(out, "  fence {}", order_text(Order::Sequential));
    }
}

/// Writes, before an instruction that reads a sequential cell, a barrier
/// that keeps every load before it from being done after it, where the
/// target needs one (`lang.md` 4.10 and 5). A read of a sequential cell
/// reads the last write of the one order of sequential accesses, so a write
/// made before it in that order is seen by it, and by a load that comes
/// after it, whatever a load before it read: on Arm a plain load before
/// `ldar` may be done after it. The barrier is an `acquire` fence, `dmb
/// ishld` on Arm, which the optimizer moves no load over. On x86 no load
/// passes a load, and nothing is written.
pub fn barrier_before_read(out: &mut String, target: Target, order: Order) {
    if order == Order::SequentialCell && target.loads_pass_sequential_loads() {
        let _ = writeln!(out, "  fence {}", order_text(Order::Acquire));
    }
}
