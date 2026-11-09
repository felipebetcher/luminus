//! Decided arithmetic (`lang.md` 3.1): the reading of a goal and its
//! hypotheses. The formats of a problem and a certificate are
//! `lus_term::arith`; the fold of a reading into a problem and the checker of
//! a certificate are the kernel's (`lus_kernel::read_form`,
//! `lus_kernel::certificate`).
//!
//! The search that finds a certificate lives in `lus_decide` and is not
//! trusted; what it hands back is checked by the kernel's checker before it
//! is believed.

pub mod goal;
pub mod int;
pub mod translate;
