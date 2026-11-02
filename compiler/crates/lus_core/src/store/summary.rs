//! What each node of the store says of everything below it, computed when
//! the node is added from what its children say, so that a walk that would
//! read a whole term to learn that it holds no unknown, or which variables
//! it names, reads one entry instead. Lean 4 keeps the same beside each
//! `Expr`: the range of its loose bound variables, whether it holds a free
//! variable, and whether it holds a metavariable.

use crate::error::MAX_DEPTH;
use crate::ids::{LocalId, TermId};
use crate::term::{Form, Range, Term};

use super::{Evidence, TermStore};

/// What a node and everything below it holds.
///
/// # Invariants
///
/// Each field is an over-approximation, so it is sound to answer "absent"
/// from it and never sound to answer "present": `bound` is at least one more
/// than the largest index the node names where it stands (0 when it names
/// none, and [`u16::MAX`] when it may be larger), `vars` holds bit `i` for
/// every index `i < 32` it names, `local` is at least the largest number of a
/// `Free` it holds when [`FREE`] is set, and a flag that is clear means the
/// node holds no such part. `vars` holds exactly those indices when
/// [`INEXACT`] is clear and `bound` is at most 32. `height` is at least the
/// number of nodes on the longest path down from the node, as
/// [`crate::children::each_child`] gives the children, and [`u8::MAX`] when
/// it may be more. [`APART`] is set on a node made apart, and on no other.
/// It is twelve bytes, beside each node: the largest local costs four bytes
/// more than the eight the indices, the flags and the height take.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Summary {
    /// Bit `i`: the node may name the variable of index `i` where it stands.
    vars: u32,
    /// The largest number of a local of the elaborator the node may name by
    /// `Free`, when [`FREE`] is set.
    local: u32,
    /// One more than the largest index the node may name where it stands;
    /// `u16::MAX` stands for any larger number too.
    bound: u16,
    /// What the node may hold, as the constants below.
    flags: u8,
    /// How deep a walk of the node goes; `u8::MAX` stands for any deeper.
    height: u8,
}

/// How many indices `vars` holds.
const WIDTH: u32 = 32;

/// It holds a `Meta` or a `MetaIn`, in a decided hole too.
const META: u8 = 1;
/// It holds a `Meta` or a `MetaIn` outside decided holes: such an unknown
/// names each local of its scope that no term is given for, which no node of
/// the term says.
const LONE: u8 = 1 << 1;
/// `vars` may hold more indices than the node names.
const INEXACT: u8 = 1 << 2;
/// It holds a node made apart, which an overwrite may change after this
/// summary was made: nothing of it is known.
const OPEN: u8 = 1 << 3;
/// It holds a `Free` outside decided holes, whose number is at most `local`.
const FREE: u8 = 1 << 4;
/// It is a node made apart itself. A node above it is [`OPEN`] and not this.
const APART: u8 = 1 << 5;

impl Summary {
    /// What a node with nothing below it holds.
    const EMPTY: Summary = Summary {
        vars: 0,
        local: 0,
        bound: 0,
        flags: 0,
        height: 0,
    };

    /// What a node may hold when nothing is known of it.
    pub(super) const TOP: Summary = Summary {
        vars: u32::MAX,
        local: u32::MAX,
        bound: u16::MAX,
        flags: META | LONE | INEXACT | OPEN | FREE,
        height: u8::MAX,
    };

    /// What a node made apart holds: nothing of it is known.
    pub(super) const MADE_APART: Summary = Summary {
        flags: Summary::TOP.flags | APART,
        ..Summary::TOP
    };

    /// The variable of index `ix`.
    fn var(ix: u32) -> Summary {
        Summary {
            vars: if ix < WIDTH { 1 << ix } else { 0 },
            bound: u16::try_from(ix.saturating_add(1)).unwrap_or(u16::MAX),
            ..Summary::EMPTY
        }
    }

    /// The local of the elaborator `local`.
    fn free(local: LocalId) -> Summary {
        Summary {
            local: local.0,
            flags: FREE,
            ..Summary::EMPTY
        }
    }

    /// True when nothing is known of the node: it is, or holds, a node made
    /// apart.
    pub(super) fn is_open(self) -> bool {
        self.flags & OPEN != 0
    }

    /// True when the node was made apart.
    pub(super) fn is_apart(self) -> bool {
        self.flags & APART != 0
    }

    /// What the node holds once an overwrite below it makes it unknown: a
    /// node made apart stays one.
    ///
    /// # Cost
    ///
    /// Constant time: one test of a flag.
    pub(super) fn unknown(self) -> Summary {
        match self.is_apart() {
            true => Summary::MADE_APART,
            false => Summary::TOP,
        }
    }

    /// The bound of what a child names past `binders` binders of this node.
    /// A bound that stands for any larger number stays one.
    fn past(bound: u16, binders: u32) -> u16 {
        if bound == u16::MAX {
            return bound;
        }
        let left = u32::from(bound).saturating_sub(binders);
        u16::try_from(left).unwrap_or(u16::MAX)
    }

    /// Adds what `child` holds, standing under `binders` binders past this
    /// node: an index below `binders` is bound by this node.
    fn add(&mut self, child: Summary, binders: u32) {
        if child.flags & OPEN != 0 {
            *self = Summary::TOP;
            return;
        }
        self.height = self.height.max(child.height);
        // What it holds counts under any binder; what it names only past
        // the binders of this node. A local of the elaborator is bound by no
        // binder of the term.
        self.flags |= child.flags & (META | LONE | FREE);
        if child.flags & FREE != 0 {
            self.local = self.local.max(child.local);
        }
        let bound = Summary::past(child.bound, binders);
        if bound == 0 {
            return;
        }
        self.flags |= child.flags & INEXACT;
        self.bound = self.bound.max(bound);
        self.vars |= child.vars.checked_shr(binders).unwrap_or(0);
        if u32::from(child.bound) > WIDTH && binders > 0 {
            // The child's indices from `WIDTH` on are not in its bits.
            // Shifted, they land somewhere from `WIDTH - binders` up to
            // `bound`.
            let from = WIDTH.saturating_sub(binders);
            self.vars |= u32::MAX.checked_shl(from).unwrap_or(0);
            self.flags |= INEXACT;
        }
    }

    /// Adds what `child` holds where it stands under at least `binders`
    /// binders past this node, and maybe more that this node cannot count:
    /// only a child that names nothing past `binders` is read exactly.
    fn add_under_at_least(&mut self, child: Summary, binders: u32) {
        if u32::from(child.bound) <= binders || child.flags & OPEN != 0 {
            self.add(child, binders);
            return;
        }
        // A child that is open went to `add` above, so it is no node made
        // apart.
        self.flags |= (child.flags & !APART) | INEXACT;
        if child.flags & FREE != 0 {
            self.local = self.local.max(child.local);
        }
        self.height = self.height.max(child.height);
        let bound = Summary::past(child.bound, binders);
        self.bound = self.bound.max(bound);
        self.vars |= u32::MAX >> WIDTH.saturating_sub(u32::from(bound).min(WIDTH));
    }

    /// Adds what a part holds that names no variable of this node's scope,
    /// as the parts of a decided hole: only what it holds counts. Such a part
    /// is closed, so it names no local of the elaborator either.
    fn add_closed(&mut self, part: Summary) {
        if part.flags & OPEN != 0 {
            *self = Summary::TOP;
            return;
        }
        self.height = self.height.max(part.height);
        self.flags |= part.flags & META;
    }

    /// True when the node holds no `Meta` and no `MetaIn`.
    pub(super) fn holds_no_meta(self) -> bool {
        self.flags & (META | OPEN) == 0
    }

    /// True when a walk of the node that starts `rec` deep stays within
    /// [`MAX_DEPTH`], as every walk that counts its depth must.
    pub(super) fn within(self, rec: u32) -> bool {
        self.height < u8::MAX && rec.saturating_add(u32::from(self.height)) <= MAX_DEPTH
    }

    /// The indices below `WIDTH` the node names, when they are all it names
    /// and they are known exactly; and no meta names its scope in it.
    pub(super) fn exact_vars(self) -> Option<u32> {
        let exact = self.flags & (LONE | INEXACT | OPEN) == 0 && u32::from(self.bound) <= WIDTH;
        exact.then_some(self.vars)
    }
}

impl TermStore {
    /// What the node `term` holds, from what its children hold, which the
    /// store has already: it reads the node and its side lists, never below
    /// its children. A child the store does not hold is taken as unknown.
    ///
    /// # Cost
    ///
    /// The number of children the node holds, as
    /// [`children::each_child`](crate::children::each_child) gives them, each
    /// one lookup of a summary.
    ///
    /// # Mirrors
    ///
    /// `crate::children::each_child`: the terms a node holds and the binders
    /// each stands under. A branch's fields are counted by the constructor's
    /// declaration, which the store does not hold, so a branch of a
    /// constructor is read as standing under at least the names it gives.
    pub(super) fn summarize(&self, term: Term) -> Summary {
        let mut out = Summary::EMPTY;
        let of = |id: TermId| self.summary_of(id);
        let list = |out: &mut Summary, range: Range<TermId>| {
            for &part in self.terms(range) {
                out.add(of(part), 0);
            }
        };
        let telescope = |out: &mut Summary, id, under: u32| -> Option<u32> {
            let binders = self.telescope(id)?;
            let mut at = under;
            for binder in binders {
                out.add(of(binder.ty), at);
                if let Some(default) = binder.default {
                    out.add(of(default), at);
                }
                at = at.saturating_add(1);
            }
            Some(at.saturating_sub(under))
        };
        let known = (|| -> Option<()> {
            match term {
                Term::Var(ix) => out = Summary::var(ix.0),
                Term::Free(local) => out = Summary::free(local),
                Term::Global(_)
                | Term::TypeCon(_)
                | Term::Ctor(_)
                | Term::Sort(..)
                | Term::Nat(_)
                | Term::Integer(..)
                | Term::Str(_) => {}
                Term::Meta(_) => out.flags = META | LONE,
                // The locals of its scope it is given no term for stand for
                // themselves, so it may name some by no node.
                Term::MetaIn(_, args) => {
                    out.flags = META | LONE;
                    for arg in self.scope_args(args) {
                        out.add(of(arg.term), 0);
                    }
                }
                Term::Decided(id) => {
                    let data = self.decided(id)?;
                    out.add_closed(of(data.goal));
                    for &part in self.terms(data.hypotheses) {
                        out.add_closed(of(part));
                    }
                    if let Some(Evidence::Term(proof)) =
                        data.certificate.and_then(|at| self.evidence(at))
                    {
                        out.add_closed(of(*proof));
                    }
                }
                Term::Pi(binders, result, _) | Term::Lam(binders, result) => {
                    let count = telescope(&mut out, binders, 0)?;
                    out.add(of(result), count);
                }
                Term::App(head, args) => {
                    out.add(of(head), 0);
                    list(&mut out, args);
                }
                Term::Let(id) => {
                    let data = self.let_data(id)?;
                    out.add(of(data.ty), 0);
                    out.add(of(data.value), 0);
                    out.add(of(data.body), 1);
                }
                Term::TupleTy(binders, _) => {
                    telescope(&mut out, binders, 0)?;
                }
                Term::Tuple(head, args) | Term::List(head, args) => {
                    out.add(of(head), 0);
                    list(&mut out, args);
                }
                Term::Proj(base, _, _) => out.add(of(base), 0),
                Term::Match(id) => {
                    let data = self.match_data(id)?;
                    out.add(of(data.scrutinee), 0);
                    out.add(of(data.motive), 1);
                    for branch in self.branches(data.branches) {
                        let names = crate::count(self.names(branch.names).len());
                        let mut part = Summary::EMPTY;
                        let hypotheses = telescope(&mut part, branch.hypotheses, 0)?;
                        part.add(of(branch.body), hypotheses);
                        // A branch gives at most as many names as its
                        // constructor has fields: the check of the core refuses
                        // one that gives more (`crate::check::typing`), so
                        // reading the body under at least the names it gives
                        // never counts too many binders for a term it accepts.
                        match branch.ctor {
                            None => out.add(part, names),
                            Some(_) => out.add_under_at_least(part, names),
                        }
                    }
                    if let Some(default) = data.default {
                        out.add(of(default), 0);
                    }
                    if let Some(place) = data.place {
                        out.add(of(place.at), 0);
                        out.add(of(place.access), 0);
                    }
                }
                Term::Fix(id) => {
                    let data = self.fix_data(id)?;
                    let count = telescope(&mut out, data.telescope, 0)?;
                    out.add(of(data.result), count);
                    out.add(of(data.body), count.saturating_add(1));
                }
                Term::Array(first, second) | Term::Const(first, second) => {
                    out.add(of(first), 0);
                    out.add(of(second), 0);
                }
                Term::Repeat(elem, item, count) => {
                    out.add(of(elem), 0);
                    out.add(of(item), 0);
                    out.add(of(count), 0);
                }
                Term::Form(id) => match self.form(id)? {
                    Form::Bytes(_)
                    | Form::Frozen(_)
                    | Form::ConstantRef(_)
                    | Form::ConstantFrozen(_) => {}
                    Form::Cell(part)
                    | Form::Frame(part)
                    | Form::Field(part, ..)
                    | Form::Arm(part, ..)
                    | Form::Cut(part) => out.add(of(part), 0),
                    Form::End(first, second)
                    | Form::View(first, second)
                    | Form::Sized(first, second)
                    | Form::ValueRef(first, second)
                    | Form::ValueFrozen(first, second) => {
                        out.add(of(first), 0);
                        out.add(of(second), 0);
                    }
                    Form::Mend(first, parts) | Form::Empty(first, parts) => {
                        out.add(of(first), 0);
                        list(&mut out, parts);
                    }
                },
            }
            Some(())
        })();
        match known {
            Some(()) => {
                out.height = out.height.saturating_add(1);
                out
            }
            None => Summary::TOP,
        }
    }

    /// What the node under `id` holds; unknown when the store does not
    /// hold it.
    ///
    /// # Cost
    ///
    /// Constant: one read of the side array.
    pub(super) fn summary_of(&self, id: TermId) -> Summary {
        self.summaries
            .get(id.index() as usize)
            .copied()
            .unwrap_or(Summary::TOP)
    }

    /// True when the term `id` holds no `Meta` and no `MetaIn`, decided
    /// holes included; false when it may.
    ///
    /// # Cost
    ///
    /// Constant: one read of the summary kept beside the node.
    ///
    /// # Called by
    ///
    /// `crate::zonk::has_unsolved_meta`.
    pub fn holds_no_meta(&self, id: TermId) -> bool {
        self.summary_of(id).holds_no_meta()
    }

    /// True when the term `id` holds no `Meta` and no `MetaIn`, as
    /// [`TermStore::holds_no_meta`] says, and a walk of it that starts `rec`
    /// deep would not go past [`MAX_DEPTH`]: such a walk finds nothing and
    /// fails nowhere, so the answer may stand for it.
    ///
    /// # Cost
    ///
    /// Constant: one read of the summary kept beside the node.
    ///
    /// # Called by
    ///
    /// `crate::zonk::zonk_at`.
    pub fn holds_no_meta_within(&self, id: TermId, rec: u32) -> bool {
        let summary = self.summary_of(id);
        summary.holds_no_meta() && summary.within(rec)
    }

    /// False when the term `id` names no local of the elaborator numbered
    /// `from` or more, by a `Free` or through the scope of an unknown, so
    /// that a walk that looks for such a local may give it back as it is.
    /// True when it may.
    ///
    /// # Cost
    ///
    /// Constant: one read of the summary kept beside the node.
    ///
    /// # Called by
    ///
    /// `crate::abstraction::abstract_locals`,
    /// `crate::abstraction::substitute_locals`.
    pub fn may_name_locals(&self, id: TermId, from: LocalId) -> bool {
        let summary = self.summary_of(id);
        let named = summary.flags & FREE != 0 && summary.local >= from.0;
        named || summary.flags & (LONE | OPEN) != 0
    }

    /// True when no node of the term `id` is a `Free`. An unknown in it may
    /// still read locals of its scope: the caller asks that of the unknown.
    ///
    /// # Cost
    ///
    /// Constant: one read of the summary kept beside the node.
    ///
    /// # Called by
    ///
    /// `crate::meta::closed_over`.
    pub fn holds_no_free(&self, id: TermId) -> bool {
        let summary = self.summary_of(id);
        summary.flags & (FREE | OPEN) == 0
    }

    /// False when every variable the term `id` names where it stands has an
    /// index below `binders`; true when it may name one past them. A local
    /// of the elaborator and an unknown name no index.
    ///
    /// # Cost
    ///
    /// Constant: one read of the summary kept beside the node.
    ///
    /// # Called by
    ///
    /// `crate::weaken::rename`, `crate::abstraction::instantiate_locals`.
    pub fn names_var_past(&self, id: TermId, binders: u32) -> bool {
        let summary = self.summary_of(id);
        summary.is_open() || u32::from(summary.bound) > binders
    }

    /// The indices below 32 the term `id` names where it stands, as bits,
    /// when those are every variable it names and no meta in it names the
    /// levels of its scope; `None` when the summary cannot say, and a walk
    /// has to.
    ///
    /// # Cost
    ///
    /// Constant: one read of the summary kept beside the node.
    ///
    /// # Called by
    ///
    /// `crate::strict::free_variables`.
    pub fn exact_variables(&self, id: TermId) -> Option<u32> {
        self.summary_of(id).exact_vars()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_summary_is_twelve_bytes() {
        assert_eq!(size_of::<Summary>(), 12);
    }

    #[test]
    fn a_local_is_seen_under_any_binder_and_a_decided_part_hides_it() {
        let mut out = Summary::EMPTY;
        out.add(Summary::free(LocalId(7)), 3);
        out.add(Summary::free(LocalId(2)), 0);
        assert_ne!(out.flags & FREE, 0);
        assert_eq!(out.local, 7);
        // A local names no index.
        assert_eq!(out.exact_vars(), Some(0));
        let mut decided = Summary::EMPTY;
        decided.add_closed(Summary::free(LocalId(7)));
        assert_eq!(decided.flags & FREE, 0);
    }

    #[test]
    fn a_node_made_apart_stays_one_and_its_parent_is_not() {
        let mut out = Summary::EMPTY;
        out.add(Summary::MADE_APART, 0);
        assert!(out.is_open());
        assert!(!out.is_apart());
        assert!(Summary::MADE_APART.unknown().is_apart());
        assert!(!Summary::EMPTY.unknown().is_apart());
    }

    #[test]
    fn a_binder_takes_its_index_out() {
        let mut out = Summary::EMPTY;
        out.add(Summary::var(0), 1);
        assert_eq!(out.exact_vars(), Some(0));
        out.add(Summary::var(3), 1);
        assert_eq!(out.exact_vars(), Some(1 << 2));
        assert_eq!(out.bound, 3);
    }

    #[test]
    fn an_index_past_the_bits_is_never_dropped() {
        let mut out = Summary::EMPTY;
        out.add(Summary::var(40), 10);
        // Index 30 is named, and the bits cannot say which.
        assert_eq!(out.exact_vars(), None);
        assert_ne!(out.vars & (1 << 30), 0);
        let mut closed = Summary::EMPTY;
        closed.add(Summary::var(40), 41);
        assert_eq!(closed.exact_vars(), Some(0));
    }

    #[test]
    fn a_bound_too_large_to_count_stays_unknown() {
        let mut out = Summary::EMPTY;
        out.add(Summary::var(1 << 20), 1 << 10);
        assert_eq!(out.bound, u16::MAX);
        let mut far = Summary::EMPTY;
        far.add(out, 70_000);
        assert_eq!(far.bound, u16::MAX);
    }

    #[test]
    fn a_branch_of_unknown_width_is_exact_only_when_closed() {
        let mut out = Summary::EMPTY;
        out.add_under_at_least(Summary::var(1), 2);
        assert_eq!(out.exact_vars(), Some(0));
        out.add_under_at_least(Summary::var(4), 2);
        assert_eq!(out.exact_vars(), None);
        // The index past the names may be 0, 1 or 2 here.
        assert_eq!(out.vars & 0b111, 0b111);
    }

    #[test]
    fn a_walk_that_would_go_too_deep_is_not_answered_for() {
        let mut store = TermStore::new();
        let mut term = store.add(Term::Var(crate::ids::Ix(0)), crate::ids::Origin(1));
        for at in 2..12 {
            term = store.add(
                Term::Proj(term, 0, crate::ids::Name(0)),
                crate::ids::Origin(at),
            );
        }
        // Eleven nodes on the one path down.
        assert!(store.holds_no_meta(term));
        assert!(store.holds_no_meta_within(term, MAX_DEPTH - 11));
        assert!(!store.holds_no_meta_within(term, MAX_DEPTH - 10));
        // A height too large to count is never answered for.
        let mut deep = Summary::EMPTY;
        deep.height = u8::MAX;
        assert!(!deep.within(0));
    }

    #[test]
    fn an_open_part_makes_everything_unknown() {
        let mut out = Summary::EMPTY;
        out.add(Summary::TOP, 3);
        assert_eq!(out, Summary::TOP);
        let mut decided = Summary::EMPTY;
        decided.add_closed(Summary::TOP);
        assert!(!decided.holds_no_meta());
    }
}
