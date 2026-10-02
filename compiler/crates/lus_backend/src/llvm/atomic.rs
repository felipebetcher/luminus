//! The atomic instructions as LLVM writes them (`lang.md` 4.10 and 5): the
//! name of an order, the branch that keeps a load from passing a later
//! store, and the barrier that keeps a store from passing a `.Sequential`
//! store before it.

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
        Order::Sequential => "seq_cst",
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

/// Writes, after an instruction that stores at `.Sequential`, a full barrier,
/// where the target needs one (`lang.md` 4.10): an access at `.Sequential`
/// reads the last write, so such a store is done before any access that
/// comes after it in its thread, and on Arm the store that releases may be
/// done after a plain store that follows it. The barrier is a `seq_cst`
/// fence, `dmb ish` on Arm, which the optimizer neither drops nor moves a
/// store over. On x86 the store is an exchange, and nothing is written.
pub fn barrier_after_store(out: &mut String, target: Target, order: Order) {
    if order == Order::Sequential && target.stores_pass_sequential_stores() {
        let _ = writeln!(out, "  fence {}", order_text(Order::Sequential));
    }
}
