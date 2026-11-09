//! The orders an atomic instruction admits (`lang.md` 4.10).
//!
//! An order is a key of its instruction, `order: constant MemoryOrder`, closed at
//! every call, and an order the instruction does not admit is LUS4026. The
//! elaborator judges one closed where the call is written by this table; the
//! kernel judges every order where the call that closes it is
//! (`docs/compiler.md` 3.5).

use lus_term::ids::CtorId;
use lus_term::library::Known;
use lus_term::signature::Builtins;

/// A memory order, a constructor of `MemoryOrder` of `atomic.lus`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Order {
    Relaxed,
    Acquire,
    Release,
    AcquireRelease,
    Sequential,
}

impl Order {
    /// The name of its constructor.
    ///
    /// # Cost
    ///
    /// Constant: one match.
    pub fn name(self) -> &'static str {
        match self {
            Order::Relaxed => "Relaxed",
            Order::Acquire => "Acquire",
            Order::Release => "Release",
            Order::AcquireRelease => "AcquireRelease",
            Order::Sequential => "Sequential",
        }
    }

    /// The constructor as a program writes it.
    ///
    /// # Cost
    ///
    /// Constant: one match.
    pub fn written(self) -> &'static str {
        match self {
            Order::Relaxed => ".Relaxed",
            Order::Acquire => ".Acquire",
            Order::Release => ".Release",
            Order::AcquireRelease => ".AcquireRelease",
            Order::Sequential => ".Sequential",
        }
    }

    /// The order a constructor is, when it is one of `MemoryOrder`.
    ///
    /// # Cost
    ///
    /// Constant: reads the five constructors of `MemoryOrder` from the builtins and
    /// compares each with `ctor`.
    pub fn of(builtins: &Builtins, ctor: CtorId) -> Option<Order> {
        [
            (
                builtins.ctor(Known::AtomicMemoryOrderRelaxed),
                Order::Relaxed,
            ),
            (
                builtins.ctor(Known::AtomicMemoryOrderAcquire),
                Order::Acquire,
            ),
            (
                builtins.ctor(Known::AtomicMemoryOrderRelease),
                Order::Release,
            ),
            (
                builtins.ctor(Known::AtomicMemoryOrderAcquireRelease),
                Order::AcquireRelease,
            ),
            (
                builtins.ctor(Known::AtomicMemoryOrderSequential),
                Order::Sequential,
            ),
        ]
        .into_iter()
        .find_map(|(known, order)| (known == Some(ctor)).then_some(order))
    }
}

/// What a read admits: a load, and the read of a compare and exchange that
/// found another value. Neither releases anything.
const READ: &[Order] = &[Order::Relaxed, Order::Acquire, Order::Sequential];
/// What a store admits: it acquires nothing.
const WRITE: &[Order] = &[Order::Relaxed, Order::Release, Order::Sequential];
/// What a fence admits: it orders something.
const FENCE: &[Order] = &[Order::Acquire, Order::Release, Order::Sequential];
/// What the store of a rising cell admits: it releases (`lang.md` 4.10).
const RISE: &[Order] = &[Order::Release, Order::Sequential];

/// The orders an instruction admits at one of its keys (`lang.md` 4.10), by
/// the place of the instruction in `Builtins::instructions` (`load`,
/// `store`, `compare_exchange`, `read_modify_write`, `fence`) and the place of the key
/// among its keys. `None` where any order is admitted: the `success` of a
/// compare and exchange, and the `order` of an update in place, whose other
/// key, `operation`, is no order.
///
/// # Cost
///
/// Constant: one match on the two places.
///
/// # Called by
///
/// [`Walk::call`], `lus_elab::call::orders_admitted`.
pub fn admitted(instruction: usize, key: usize) -> Option<&'static [Order]> {
    match (instruction, key) {
        (0, 0) | (2, 1) | (5, 0) => Some(READ),
        (1, 0) => Some(WRITE),
        (4, 0) => Some(FENCE),
        (6, 0) => Some(RISE),
        _ => None,
    }
}
