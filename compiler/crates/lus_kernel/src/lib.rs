//! The kernel: a second checker over the core. It takes the core terms and
//! the answers the checker gave about them (marks, erased definitions, what
//! may not end, positive parameters, the branches of every `match`, the
//! evidence of every decided hole) and says yes or no. It infers nothing.
//!
//! It is trusted after the checker, and it shares no code with the checker's
//! evaluation, conversion or passes: it reads the core as data only. A
//! definition the checker accepted and the kernel refuses is a bug in the
//! compiler, never an error of the program.

#![forbid(unsafe_code)]

pub mod arith;
pub mod conv;
pub mod ending;
pub mod eval;
pub mod level;
pub mod marks;
pub mod matching;
pub mod positivity;
pub mod size;
pub mod typing;
pub mod value;

use std::fmt;

use lus_core::check::CheckInfo;
use lus_core::ids::{CtorId, GlobalId, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;

/// Why the kernel refused a definition: the term it stopped at, the global
/// that term belongs to, and the reason.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refusal {
    /// The term the kernel stopped at, as the elaborator numbered its place.
    pub origin: Origin,
    /// The global whose check stopped.
    pub global: GlobalId,
    /// Why it stopped.
    pub why: Why,
}

/// The reason of a refusal. There is one case for each rule the kernel checks,
/// so a refusal says which rule a definition broke.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// The rule this refusal comes from is not checked by the kernel yet.
    NotBuilt,
    /// A limit of depth, of steps or of size was reached. A program the kernel
    /// cannot finish is not one it said yes to.
    Limit,
    /// A term that cannot be: an id the store does not hold, a variable out of
    /// scope, a list of the wrong length.
    Malformed,
    /// A metavariable reached the kernel; the core it reads is fully explicit.
    Meta,
    /// A definition is mentioned before it has a body, and it is not an
    /// `extern` or an `axiom`.
    NoBody,
    /// A call gives a function a number of arguments other than its binders.
    Arity,
    /// A type does not convert with the type its place asks for.
    Mismatch,
    /// A `match` evaluated on a constructor that none of its branches takes.
    NoBranch,
    /// The branches of a `match` are not exactly the constructors that fit
    /// (`lang.md` 2.6), in constructor order. It names the constructor.
    Coverage(CtorId),
    /// A decided hole carries no evidence (`lang.md` section 3).
    Unproved,
    /// The evidence of a decided hole does not prove its goal: a certificate
    /// that does not refute the negation (`lang.md` 3.1), a `Lex` case that
    /// does not owe what it says, or a `NoSize` goal whose type has a size
    /// (3.3).
    Evidence,
    /// The `cells` of a `Join` are not the fields that occupy a cell
    /// (`lang.md` 2.10, 3.3).
    Cells,
    /// The universe levels form a cycle through a strict step (`lang.md` 1.4).
    Universe,
    /// A type former is mentioned where it is not strictly positive, or a
    /// parameter is used against its entry in the table of positive
    /// parameters (`lang.md` 2.4). It names the constructor and its field.
    Positivity {
        /// The constructor whose field breaks the rule.
        ctor: CtorId,
        /// The number of the field in the constructor's telescope.
        field: u32,
    },
    /// A recursive call is not on a piece of a parameter, a self name is used
    /// as a value, or a loop calls its name where the rules of `lang.md` 2.8
    /// and 2.14 do not let it.
    Recursion,
    /// The table of what may not end is wrong at this entry, or an opaque
    /// loop stands in a definition the table says ends (`lang.md` 2.8).
    Ending(GlobalId),
    /// The uses of a binder do not fit its mark (`lang.md` 1.1, 2.10).
    Marks,
    /// An erased definition, an erased binder or an axiom that runtime code
    /// may not call is used in a runtime position (`lang.md` 1.3, 2.2).
    ErasedUse,
    /// A `match` at runtime takes apart an erased value, and rule 5 of
    /// `lang.md` 1.3 does not allow it.
    ErasedMatch,
    /// A definition the table calls erased has a runtime parameter or may not
    /// end (`lang.md` 1.3, 2.8).
    Erased,
}

impl fmt::Display for Why {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            Why::NotBuilt => "the kernel does not check this rule yet",
            Why::Limit => "the kernel reached one of its limits of depth, steps or size",
            Why::Malformed => "this term is malformed",
            Why::Meta => "an unknown of the elaborator reached the kernel",
            Why::NoBody => "a definition is used before it has a body",
            Why::Arity => "a call gives a function the wrong number of arguments",
            Why::Mismatch => "the type of this term is not the type its place asks for",
            Why::NoBranch => "a match has no branch for the constructor it is given",
            Why::Coverage(_) => "the branches of a match are not exactly the constructors that fit",
            Why::Unproved => "a decided hole carries no evidence",
            Why::Evidence => "the evidence of a decided hole does not prove its goal",
            Why::Cells => "the cells of a join are not the fields that occupy a cell",
            Why::Universe => "the universe levels form a cycle",
            Why::Positivity { .. } => "a type is mentioned where it is not strictly positive",
            Why::Recursion => "a recursive call or a loop call breaks the rules of recursion",
            Why::Ending(_) => "the table of what may not end is wrong for this definition",
            Why::Marks => "the uses of a binder do not fit its mark",
            Why::ErasedUse => "something erased is used at runtime",
            Why::ErasedMatch => "a match at runtime takes apart an erased value",
            Why::Erased => {
                "a definition the table calls erased has a runtime parameter or may not end"
            }
        };
        out.write_str(text)
    }
}

/// What one run of the kernel reads and keeps: the core, the checker's
/// answers, the level graph over the whole program, and the state of the one
/// global being checked.
pub struct Kernel<'a> {
    /// Every term of the program.
    pub store: &'a TermStore,
    /// The top level of the program.
    pub signature: &'a Signature,
    /// The answers of the checker that the kernel checks.
    pub info: &'a CheckInfo,
    /// The kernel's own level graph. It spans the whole program, since a
    /// global's levels are the same at every use.
    pub levels: level::Graph,
    /// What `whnf` has computed, for the global being checked only.
    pub cache: eval::Cache,
    /// The global being checked, which every refusal names.
    pub global: GlobalId,
}

impl<'a> Kernel<'a> {
    /// A kernel over this program, before any global is checked.
    pub fn new(store: &'a TermStore, signature: &'a Signature, info: &'a CheckInfo) -> Self {
        Kernel {
            store,
            signature,
            info,
            levels: level::Graph::new(),
            cache: eval::Cache::new(),
            global: GlobalId::new(0),
        }
    }

    /// A refusal of the global being checked, at `origin`.
    pub fn refuse(&self, origin: Origin, why: Why) -> Refusal {
        Refusal {
            origin,
            global: self.global,
            why,
        }
    }

    /// A refusal of the global being checked, at the place of `term`. A term
    /// the store does not hold stands at no place.
    pub fn refuse_at(&self, term: TermId, why: Why) -> Refusal {
        let origin = self.store.origin(term).unwrap_or(Origin::CHECKER);
        self.refuse(origin, why)
    }
}

/// Checks the globals of a program, in the order the elaborator checked them,
/// against the core and the answers of the checker. It gives every refusal,
/// or nothing when the kernel says yes.
///
/// Typing, matching, levels, ending and marks are `NotBuilt` and are skipped,
/// so today it reads nothing and says yes.
pub fn check(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    globals: &[GlobalId],
) -> Result<(), Vec<Refusal>> {
    let _ = (store, signature, info, globals);
    Ok(())
}

/// What the unit tests build a kernel over.
#[cfg(test)]
mod testing {
    use super::*;

    /// A program with nothing in it, which a test fills by hand.
    pub(crate) struct Program {
        pub(crate) store: TermStore,
        pub(crate) signature: Signature,
        pub(crate) info: CheckInfo,
    }

    impl Program {
        /// The empty program.
        pub(crate) fn new() -> Self {
            Program {
                store: TermStore::new(),
                signature: Signature::new(),
                info: CheckInfo::default(),
            }
        }

        /// A kernel over this program.
        pub(crate) fn kernel(&self) -> Kernel<'_> {
            Kernel::new(&self.store, &self.signature, &self.info)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::Program;

    /// Every case of `Why`. The match below has no catch-all, so a new case
    /// cannot be left out of this list without the test failing to build.
    fn every_why() -> Vec<Why> {
        let all = vec![
            Why::NotBuilt,
            Why::Limit,
            Why::Malformed,
            Why::Meta,
            Why::NoBody,
            Why::Arity,
            Why::Mismatch,
            Why::NoBranch,
            Why::Coverage(CtorId::new(0)),
            Why::Unproved,
            Why::Evidence,
            Why::Cells,
            Why::Universe,
            Why::Positivity {
                ctor: CtorId::new(0),
                field: 0,
            },
            Why::Recursion,
            Why::Ending(GlobalId::new(0)),
            Why::Marks,
            Why::ErasedUse,
            Why::ErasedMatch,
            Why::Erased,
        ];
        let mut counted = 0;
        for why in &all {
            counted += match why {
                Why::NotBuilt
                | Why::Limit
                | Why::Malformed
                | Why::Meta
                | Why::NoBody
                | Why::Arity
                | Why::Mismatch
                | Why::NoBranch
                | Why::Coverage(_)
                | Why::Unproved
                | Why::Evidence
                | Why::Cells
                | Why::Universe
                | Why::Positivity { .. }
                | Why::Recursion
                | Why::Ending(_)
                | Why::Marks
                | Why::ErasedUse
                | Why::ErasedMatch
                | Why::Erased => 1,
            };
        }
        assert_eq!(counted, 20);
        all
    }

    #[test]
    fn an_empty_program_passes() {
        let program = Program::new();
        assert_eq!(
            check(&program.store, &program.signature, &program.info, &[]),
            Ok(())
        );
    }

    #[test]
    fn every_reason_is_one_sentence() {
        for why in every_why() {
            let text = why.to_string();
            assert!(!text.is_empty(), "{why:?}");
            // A diagnostic's message is one lowercase line with no full stop,
            // so the sentence has to be one on its own.
            assert!(
                text.starts_with(|c: char| c.is_ascii_lowercase()),
                "{why:?}: {text}"
            );
            assert!(!text.contains('.'), "{why:?}: {text}");
            assert!(!text.contains('\n'), "{why:?}: {text}");
            assert!(!text.contains(';'), "{why:?}: {text}");
        }
    }

    #[test]
    fn two_reasons_never_read_the_same() {
        let texts: Vec<String> = every_why().iter().map(Why::to_string).collect();
        for (at, text) in texts.iter().enumerate() {
            for other in texts.iter().skip(at + 1) {
                assert_ne!(text, other);
            }
        }
    }

    #[test]
    fn a_refusal_names_the_global_being_checked() {
        let program = Program::new();
        let mut kernel = program.kernel();
        kernel.global = GlobalId::new(3);
        let refusal = kernel.refuse(Origin(7), Why::Marks);
        assert_eq!(refusal.global, GlobalId::new(3));
        assert_eq!(refusal.origin, Origin(7));
        // A term the store does not hold is at no place, and still refused.
        let lost = kernel.refuse_at(TermId::new(99), Why::Malformed);
        assert!(lost.origin.is_checker());
        assert_eq!(lost.why, Why::Malformed);
    }
}
