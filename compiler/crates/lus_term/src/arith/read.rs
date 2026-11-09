//! The format of a certificate of `lang.md` 3.1 as a decided term holds it:
//! a table of atoms, the sources of the facts the certificate names, and the
//! steps (`compiler.md` 3.5, "A certificate of 3.1").
//!
//! A source says what one hypothesis, or the goal, reads as. Its reading is a
//! term over the atoms: the atoms are its variables, the innermost the last
//! atom, and every other part of it is a head 3.1 interprets or a literal.
//! Whoever checks it puts the value of each atom in, converts the reading
//! with what it was read from, and folds the reading into facts by its
//! heads. So the checker numbers the atoms and orders the sources as it
//! likes, and nothing is read twice.

use crate::arith::certificate::Certificate;
use crate::arith::linear::Unknown;
use crate::ids::TermId;

/// A certificate with what it is a certificate of.
///
/// # Invariants
///
/// The unknowns of the problem are those of `atoms`, in their order: one for
/// each atom, and two for an atom of sort [`Sort::Integer`] and for the
/// integers [`Made`] makes. The facts, the differences and the guarded facts
/// are those of `sources`, in their order, each source stating its own in
/// the order its rule gives (`compiler.md` 3.5).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Refutation {
    /// What each unknown stands for.
    pub atoms: Vec<Atom>,
    /// Where each fact the certificate reads comes from.
    pub sources: Vec<Source>,
    /// The steps that refute the facts.
    pub certificate: Certificate,
}

/// The sort of a term 3.1 reads (`lang.md` 3.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Sort {
    /// `Natural`: an unknown at least zero.
    Natural,
    /// `Integer`: the difference of two unknowns.
    Integer,
    /// `Part`: an unknown of the rational sort, above zero.
    Part,
    /// `Rational`: an unknown of the rational sort, of either sign.
    Rational,
}

/// One entry of the table of atoms.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Atom {
    /// A term of this sort that no rule interprets, under the binders of
    /// the decided term: its goal's locals, then its parameters.
    Term {
        /// The term.
        term: TermId,
        /// Its sort.
        sort: Sort,
    },
    /// An unknown a rule makes: the call of the head of the rule on `args`,
    /// each a reading over the atoms before this one.
    Made {
        /// The rule.
        rule: Made,
        /// The readings of the arguments the rule reads.
        args: Vec<TermId>,
        /// The term the call takes after them, under the binders of the
        /// decided term: the `fits` of `natural_difference`, and the `P` of
        /// a `depth(P)`.
        proof: Option<TermId>,
    },
    /// The product of these unknowns, each named as often as it is a
    /// factor, in their order: a monomial of the reading of a product
    /// (`lang.md` 3.1). It has no term.
    Product(Vec<Unknown>),
}

/// The rules that make an unknown (`lang.md` 3.1), each named by the head
/// whose call the atom is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Made {
    /// `natural_difference(a, b, fits)`: a natural, `a - b`, and `fits`
    /// says `b <= a`.
    Difference,
    /// `truncated_difference(a, b)`: a natural, two guarded facts.
    Truncated,
    /// `half(a)`: a natural, two facts.
    Half,
    /// `natural_minimum(a, b)`: a natural, two guarded facts.
    Minimum,
    /// `natural_maximum(a, b)`: a natural, two guarded facts.
    Maximum,
    /// `natural_total_quotient(a, k)` by a literal `k` above zero: a
    /// natural, two facts.
    Quotient,
    /// `natural_total_remainder(a, k)` by a literal `k` above zero: a
    /// natural, `a - k*q`. The atom of this number is the quotient of the
    /// same `a` by the same `k`.
    Remainder(u32),
    /// `floored_quotient(x, m)` by a literal `m` above zero: an integer, two
    /// facts.
    Floored,
    /// `modulo(x, m)` by a literal `m` above zero: a natural, `x - m*q`. The
    /// atom of this number is the `floored_quotient` of the same `x` by the
    /// same `m`.
    Modulo(u32),
    /// `integer_total_quotient(x, k)` by a literal `k` that is not zero: an
    /// integer, two guarded facts.
    Towards,
    /// `depth(P)`, the largest bound `P` reaches (`lang.md` 3.6): its first
    /// argument is the reading of the largest of the others, the bounds in
    /// the order the judgment gives them, and its proof is `P`.
    Depth,
    /// `integer_total_remainder(x, k)` by a literal `k` that is not zero: an
    /// integer, `x - n*q` with `n` the distance of `k` from zero. The atom of
    /// this number is the `integer_total_quotient` of the same `x` by a
    /// literal at the same distance from zero.
    TowardsRemainder(u32),
    /// `integer_minimum(x, y)`: an integer, two guarded facts.
    IntMinimum,
    /// `integer_maximum(x, y)`: an integer, two guarded facts.
    IntMaximum,
}

/// Where the facts of one source come from, and what it reads as.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Source {
    /// The hypothesis of this number, in the list of the decided term and
    /// then the parameters of its goal, says `read`, a proposition.
    Hypothesis {
        /// The number of the hypothesis.
        at: u32,
        /// What it says.
        read: TermId,
    },
    /// The hypothesis of this number is a function type: with its
    /// parameters, the `guards`, in hand, it says `result`.
    Guarded {
        /// The number of the hypothesis.
        at: u32,
        /// The type of each parameter, a proposition.
        guards: Vec<TermId>,
        /// The proposition the function gives, which names no parameter.
        result: TermId,
    },
    /// The goal says `read`, and what is stated is its negation.
    Goal {
        /// What the goal says.
        read: TermId,
    },
    /// What the rule of the atom of this number states: the facts of a made
    /// unknown, or that a part is above zero.
    Defines {
        /// The number of the atom.
        atom: u32,
    },
}

impl Refutation {
    /// Puts each term under the binders of the decided term through `map`,
    /// in place: the term of each atom and each proof a made atom takes. The
    /// readings name no binder of the decided term and are left as they are.
    ///
    /// # Cost
    ///
    /// One call of `map` for each such term, in the order of the atoms.
    pub fn map_terms<E>(
        &mut self,
        map: &mut impl FnMut(TermId) -> Result<TermId, E>,
    ) -> Result<(), E> {
        for atom in &mut self.atoms {
            match atom {
                Atom::Term { term, .. } => *term = map(*term)?,
                Atom::Made {
                    proof: Some(proof), ..
                } => *proof = map(*proof)?,
                Atom::Made { proof: None, .. } | Atom::Product(_) => {}
            }
        }
        Ok(())
    }

    /// Puts each reading through `map`, in place: the arguments of each made
    /// atom, then the readings of each source.
    ///
    /// # Cost
    ///
    /// One call of `map` for each argument of a made atom and for each term a
    /// source reads, in one pass over each list.
    pub fn map_readings<E>(
        &mut self,
        map: &mut impl FnMut(TermId) -> Result<TermId, E>,
    ) -> Result<(), E> {
        for atom in &mut self.atoms {
            if let Atom::Made { args, .. } = atom {
                for arg in args {
                    *arg = map(*arg)?;
                }
            }
        }
        for source in &mut self.sources {
            match source {
                Source::Hypothesis { read, .. } | Source::Goal { read } => *read = map(*read)?,
                Source::Guarded { guards, result, .. } => {
                    for guard in guards {
                        *guard = map(*guard)?;
                    }
                    *result = map(*result)?;
                }
                Source::Defines { .. } => {}
            }
        }
        Ok(())
    }
}

lus_image::image_struct!(Refutation {
    atoms,
    sources,
    certificate
});
lus_image::image_enum!(Sort { 0 = Natural, 1 = Integer, 2 = Part, 3 = Rational });
lus_image::image_enum!(Atom { 0 = Term { term, sort }, 1 = Made { rule, args, proof }, 2 = Product(a0) });
lus_image::image_enum!(Made { 0 = Difference, 1 = Truncated, 2 = Half, 3 = Minimum, 4 = Maximum, 5 = Quotient, 6 = Remainder(a0), 7 = Floored, 8 = Modulo(a0), 9 = Towards, 10 = TowardsRemainder(a0), 11 = Depth, 12 = IntMinimum, 13 = IntMaximum });
lus_image::image_enum!(Source { 0 = Hypothesis { at, read }, 1 = Guarded { at, guards, result }, 2 = Goal { read }, 3 = Defines { atom } });
