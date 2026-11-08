//! Decided arithmetic (`lang.md` 3.1): the translation from a goal and its
//! hypotheses to a problem, and the checker of a certificate. The formats
//! of a problem and a certificate are `lus_term::arith`.
//!
//! The search that finds a certificate lives in `lus_decide` and is not
//! trusted; what it hands back is checked here before it is believed.

pub mod certificate;
pub mod goal;
pub mod int;
pub mod translate;
