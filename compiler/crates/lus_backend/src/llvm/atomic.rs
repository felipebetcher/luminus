//! The atomic instructions as LLVM writes them (`lang.md` 4.10 and 5): the
//! name of an order, and the branch that keeps a load from passing a later
//! store.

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
