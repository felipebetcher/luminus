//! The measure of a `decreases` (m2c.md C4 point 3). M2.13 builds it.
//!
//! One measure is a `Nat` and its fuel is `Acc(Nat, Lt, m)`; a tuple of
//! measures nests under `Lex`, as `wf_lex` of the prelude builds it. This file
//! makes the type of the fuel and the first fuel from the shape of the tuple.
//! Nothing outside `loops.rs` calls it.
