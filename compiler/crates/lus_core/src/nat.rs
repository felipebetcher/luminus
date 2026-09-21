//! Binary arithmetic on closed `Nat` values (m2.md A6).

/// The big integer a closed `Nat` is kept in. It is re-exported so that the
/// rest of the compiler needs no direct dependency on `num-bigint`.
pub use num_bigint::BigUint;
