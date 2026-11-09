//! A vector constant: the value form of a vector literal, read as it is
//! written (`lang.md` 2.15). Code that runs receives it as one constant
//! vector, and not as the calls of `splat` and `insert` it is written with.

use lus_term::ids::{Origin, TermId};
use lus_term::term::Term;

use super::super::LowerError;
use super::super::judge::{Judged, Value};
use super::super::leaves::Leaves;
use super::Reads;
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
        leaves: &mut Leaves,
        term: TermId,
        origin: Origin,
    ) -> Result<Option<(VectorTy, Vec<u64>)>, LowerError> {
        if !lus_kernel::vectors::is_value_term(self.cx, term) {
            return Ok(None);
        }
        let value = self.value_here(term, origin)?;
        let whole = match self.cx.store().term(term) {
            Some(Term::App(..)) => Some(self.type_here(term, origin)?),
            _ => None,
        };
        self.vector_of_value(leaves, &value, whole.as_ref(), origin)
    }

    /// The vector constant `value` is, the lanes from the first, or `None`
    /// when it is no vector literal of closed items. `whole` is the type of
    /// a call that gives it, whose leaves are the vector alone.
    pub(super) fn vector_of_value(
        &mut self,
        leaves: &mut Leaves,
        value: &Value,
        whole: Option<&Value>,
        origin: Origin,
    ) -> Result<Option<(VectorTy, Vec<u64>)>, LowerError> {
        let Some(constant) = lus_kernel::vectors::constant(self.cx, value).at(origin)? else {
            return Ok(None);
        };
        let ty = Ty::of_bits(constant.ty.width.bits())
            .and_then(|lane| VectorTy::new(lane, constant.count))
            .ok_or_else(|| internal(origin, "a vector literal of no vector type"))?;
        // The innermost call is `splat`, of every lane; each `insert` after
        // it, from the inside out, sets one.
        let mut items = vec![0u64; ty.count() as usize];
        for (lane, bits) in constant.items.iter().rev() {
            match lane {
                None => items.iter_mut().for_each(|item| *item = *bits),
                Some(lane) => {
                    let slot = usize::try_from(*lane)
                        .ok()
                        .and_then(|lane| items.get_mut(lane))
                        .ok_or_else(|| internal(origin, "a lane past the vector"))?;
                    *slot = *bits;
                }
            }
        }
        if let Some(whole) = whole {
            let cx = self.scope.cx().clone();
            if self.leaves_of(leaves, &cx, whole, origin)? != [Ty::Vector(ty)] {
                return Err(internal(
                    origin,
                    "a call of a vector literal whose fields that run are not its vector",
                ));
            }
        }
        Ok(Some((ty, items)))
    }
}
