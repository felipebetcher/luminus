//! A vector constant: the value form of a vector literal, read as it is
//! written (`lang.md` 2.15). Code that runs receives it as one constant
//! vector, and not as the calls of `splat` and `insert` it is written with.

use lus_core::ids::{Origin, TermId};
use lus_core::simd::literal_term;
use lus_core::term::Term;

use super::super::LowerError;
use super::super::leaves::Leaves;
use super::{Lowering, internal};
use crate::rir::{Ty, VectorTy};

impl<'r> Lowering<'_, 'r> {
    /// The vector type and the bits of each lane, lane 0 first, of a term
    /// that is a vector constant, or `None` for a term that is none.
    ///
    /// The outermost term may be the call itself, whose fields that run are
    /// the vector alone: what it states of the lanes is a proof.
    pub(super) fn vector_constant(
        &mut self,
        leaves: &mut Leaves<'r>,
        term: TermId,
        origin: Origin,
    ) -> Result<Option<(VectorTy, Vec<u64>)>, LowerError> {
        let Some(literal) = literal_term(self.cx, term) else {
            return Ok(None);
        };
        let ty = Ty::of_bits(literal.lane.width.bits())
            .and_then(|lane| VectorTy::new(lane, literal.lanes.count()))
            .ok_or_else(|| internal(origin, "a vector literal of no vector type"))?;
        if literal.items.len() != ty.count() as usize {
            return Err(internal(
                origin,
                "a vector literal with another count of items than its lanes",
            ));
        }
        if matches!(self.cx.store().term(term), Some(Term::App(..))) {
            let whole = self.type_here(term, origin)?;
            let depth = self.scope.depth();
            if self.leaves_of(leaves, depth, &whole, origin)? != [Ty::Vector(ty)] {
                return Err(internal(
                    origin,
                    "a call of a vector literal whose fields that run are not its vector",
                ));
            }
        }
        Ok(Some((ty, literal.items)))
    }
}
