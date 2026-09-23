//! Marks and the erased fragment (`lang.md` 1.1 to 1.3, 2.10). The uses of
//! each binder are counted along every path and checked against the marks the
//! core gives: a `1` binder is used exactly once, a `0` binder never at
//! runtime, a `*` binder any number of times. Nothing is inferred, and a mark
//! larger than it needs to be passes.
//!
//! One walk over the body of a global does it. A use of a variable or of a
//! path of it counts the scale of its position: the product of the marks of
//! the positions around it, where an erased position is `0` and is not walked
//! at all. Counts add along a path and are joined across the branches of a
//! `match`. A variable that holds a record is counted field by field
//! (`lang.md` 2.10): the use of a path lands on that field, and the use of
//! the whole lands on every field, times the field's own mark.
//!
//! A path that ends in a `match` with no branch never returns (`lang.md`
//! 2.6). What such a path leaves unused is excused there, and only that: a
//! second use on the way, or a runtime use of an erased binder, is still
//! refused. So the walk keeps two sets of counts, the ones of the paths that
//! return and the ones of the paths that never do.

use std::collections::BTreeMap;

use lus_core::ids::{CtorId, FixId, GlobalId, Ix, Lvl, Mark, MatchId, Origin, TelescopeId, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, FixKind, Range, Term};

use crate::eval::{self, binder_type, binders, enter, eval, leave, open, whnf, whnf_term};
use crate::matching::{self, Fit};
use crate::size;
use crate::typing::{self, Context, Local};
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// Checks the marks of every binder of the global `id` against its uses
/// (`Why::Marks`), and its entry in the table of erased definitions
/// (`Why::ErasedUse`, `Why::ErasedMatch`, `Why::Erased`).
pub fn check_marks(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    let checked = Walk::new(kernel).global(id);
    kernel.cache.clear();
    checked
}

// ---- counts ---------------------------------------------------------------------

/// How many times a binder is used on one path, as `lang.md` 1.1 counts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Count {
    /// Not used.
    Zero,
    /// Used once.
    One,
    /// Used more than once.
    Many,
}

impl Count {
    /// The count of two uses one after the other: the sum of `lang.md` 1.1.
    pub fn plus(self, other: Count) -> Count {
        match (self, other) {
            (Count::Zero, count) | (count, Count::Zero) => count,
            _ => Count::Many,
        }
    }

    /// The count of this use in a position of mark `mark`: the product of
    /// `lang.md` 1.1.
    pub fn times(self, mark: Mark) -> Count {
        match (self, mark) {
            (Count::Zero, _) | (_, Mark::Erased) => Count::Zero,
            (count, Mark::One) => count,
            (_, Mark::Many) => Count::Many,
        }
    }

    /// True when a binder of mark `mark` may be used this many times: a `0`
    /// binder never, a `1` binder exactly once, a `*` binder any number.
    pub fn fits(self, mark: Mark) -> bool {
        match mark {
            Mark::Erased => self == Count::Zero,
            Mark::One => self == Count::One,
            Mark::Many => true,
        }
    }

    /// The count of one use at the scale `scale`.
    fn at(scale: Mark) -> Count {
        Count::One.times(scale)
    }
}

/// The product of two marks, which is the mark of a field of a value
/// (`lang.md` 2.4) and the scale of a position inside another.
pub fn times(left: Mark, right: Mark) -> Mark {
    match (left, right) {
        (Mark::Erased, _) | (_, Mark::Erased) => Mark::Erased,
        (Mark::One, Mark::One) => Mark::One,
        _ => Mark::Many,
    }
}

/// The later of two places. Places are numbered in source order, and the
/// checker's own place is the first of all.
fn later(left: Origin, right: Origin) -> Origin {
    if right.0 > left.0 { right } else { left }
}

/// The first of two places that is one in the source.
fn known(left: Origin, right: Origin) -> Origin {
    if left.is_checker() { right } else { left }
}

/// The uses of one leaf over a set of paths: the least and the most any path
/// reaches, with the place to blame for each. The least is blamed at the
/// branch that did not use the leaf, the most at the use that made it too
/// many.
#[derive(Clone, Copy, Debug)]
struct Uses {
    least: Count,
    most: Count,
    unused_at: Origin,
    most_at: Origin,
}

impl Uses {
    /// No use, on a path that `at` stands for.
    fn none(at: Origin) -> Uses {
        Uses {
            least: Count::Zero,
            most: Count::Zero,
            unused_at: at,
            most_at: Origin::CHECKER,
        }
    }

    /// One use at `at`, counted `count` times.
    fn once(count: Count, at: Origin) -> Uses {
        Uses {
            least: count,
            most: count,
            unused_at: Origin::CHECKER,
            most_at: at,
        }
    }

    /// These uses and then those, on one path.
    fn add(self, other: Uses) -> Uses {
        let most_at = match (self.most, other.most) {
            (Count::Zero, _) => other.most_at,
            (_, Count::Zero) => self.most_at,
            _ => later(self.most_at, other.most_at),
        };
        Uses {
            least: self.least.plus(other.least),
            most: self.most.plus(other.most),
            unused_at: known(self.unused_at, other.unused_at),
            most_at,
        }
    }

    /// These uses in a position of mark `mark`.
    fn times(self, mark: Mark) -> Uses {
        Uses {
            least: self.least.times(mark),
            most: self.most.times(mark),
            ..self
        }
    }

    /// These uses or those, on two sets of paths.
    fn join(self, other: Uses) -> Uses {
        let (least, unused_at) = match self.least.cmp(&other.least) {
            std::cmp::Ordering::Less => (self.least, self.unused_at),
            std::cmp::Ordering::Greater => (other.least, other.unused_at),
            std::cmp::Ordering::Equal => (self.least, known(self.unused_at, other.unused_at)),
        };
        let (most, most_at) = match self.most.cmp(&other.most) {
            std::cmp::Ordering::Less => (other.most, other.most_at),
            std::cmp::Ordering::Greater => (self.most, self.most_at),
            std::cmp::Ordering::Equal => (self.most, later(self.most_at, other.most_at)),
        };
        Uses {
            least,
            most,
            unused_at,
            most_at,
        }
    }
}

/// The uses of one variable: a leaf for the whole, or one tree for each field
/// once a path of it was used (`lang.md` 2.10). A leaf holds the totals of
/// its path from the root, so two sets of paths join field by field exactly.
#[derive(Clone, Debug)]
enum Tree {
    Leaf(Uses),
    Node(Vec<Child>),
}

/// One field of a record in a tree: its number, its mark, and its uses.
#[derive(Clone, Debug)]
struct Child {
    field: u32,
    mark: Mark,
    tree: Tree,
}

/// The fields of a record a path can reach, each with its mark.
type Shape = Vec<(u32, Mark)>;

/// A leaf read as the fields of `like`: a use of the whole is a use of every
/// field, times the field's own mark.
fn split(uses: Uses, like: &[Child]) -> Vec<Child> {
    like.iter()
        .map(|child| Child {
            field: child.field,
            mark: child.mark,
            tree: Tree::Leaf(uses.times(child.mark)),
        })
        .collect()
}

/// Two trees of one variable put together leaf by leaf with `op`.
fn merge(left: Tree, right: Tree, op: fn(Uses, Uses) -> Uses) -> Tree {
    match (left, right) {
        (Tree::Leaf(left), Tree::Leaf(right)) => Tree::Leaf(op(left, right)),
        (Tree::Leaf(left), Tree::Node(right)) => merge_fields(split(left, &right), right, op),
        (Tree::Node(left), Tree::Leaf(right)) => {
            let right = split(right, &left);
            merge_fields(left, right, op)
        }
        (Tree::Node(left), Tree::Node(right)) => merge_fields(left, right, op),
    }
}

fn merge_fields(left: Vec<Child>, right: Vec<Child>, op: fn(Uses, Uses) -> Uses) -> Tree {
    let unused = || Tree::Leaf(Uses::none(Origin::CHECKER));
    let mut right = right.into_iter().peekable();
    let mut out = Vec::new();
    for child in left {
        while let Some(other) = right.next_if(|other| other.field < child.field) {
            out.push(Child {
                tree: merge(unused(), other.tree, op),
                ..other
            });
        }
        let tree = match right.next_if(|other| other.field == child.field) {
            Some(other) => merge(child.tree, other.tree, op),
            None => merge(child.tree, unused(), op),
        };
        out.push(Child { tree, ..child });
    }
    for other in right {
        out.push(Child {
            tree: merge(unused(), other.tree, op),
            ..other
        });
    }
    Tree::Node(out)
}

/// The tree with `change` applied to every leaf.
fn map_leaves(tree: Tree, change: &dyn Fn(Uses) -> Uses) -> Tree {
    match tree {
        Tree::Leaf(uses) => Tree::Leaf(change(uses)),
        Tree::Node(children) => Tree::Node(
            children
                .into_iter()
                .map(|child| Child {
                    tree: map_leaves(child.tree, change),
                    ..child
                })
                .collect(),
        ),
    }
}

/// Adds `uses` at the node that `path` names, reading a leaf as its fields on
/// the way when the path goes deeper. `shapes[i]` gives the fields at the
/// `i`th step. False when the path names no field of the tree.
fn add_at(tree: &mut Tree, path: &[u32], uses: Uses, shapes: &[Shape]) -> bool {
    let Some((&first, rest)) = path.split_first() else {
        let old = std::mem::replace(tree, Tree::Leaf(Uses::none(Origin::CHECKER)));
        *tree = merge(old, Tree::Leaf(uses), Uses::add);
        return true;
    };
    if let Tree::Leaf(leaf) = tree {
        let Some(shape) = shapes.first() else {
            return false;
        };
        let leaf = *leaf;
        *tree = Tree::Node(
            shape
                .iter()
                .map(|&(field, mark)| Child {
                    field,
                    mark,
                    tree: Tree::Leaf(leaf.times(mark)),
                })
                .collect(),
        );
    }
    let Tree::Node(children) = tree else {
        return false;
    };
    let Some(child) = children.iter_mut().find(|child| child.field == first) else {
        return false;
    };
    add_at(&mut child.tree, rest, uses, shapes.get(1..).unwrap_or(&[]))
}

/// The place of the first leaf whose uses do not fit its mark, which is the
/// binder's mark times the marks of the fields down to it. On a path that
/// returns a `1` leaf must be used, and on one that never returns it may be
/// left unused (`lang.md` 2.6).
fn misfit(tree: &Tree, mark: Mark, returns: bool) -> Option<Origin> {
    match tree {
        Tree::Leaf(uses) => {
            let too_many = match mark {
                Mark::Erased => uses.most != Count::Zero,
                Mark::One => uses.most == Count::Many,
                Mark::Many => false,
            };
            if too_many {
                return Some(uses.most_at);
            }
            (returns && mark == Mark::One && uses.least == Count::Zero).then_some(uses.unused_at)
        }
        Tree::Node(children) => children
            .iter()
            .find_map(|child| misfit(&child.tree, times(mark, child.mark), returns)),
    }
}

/// True when some leaf of the tree is used.
fn used(tree: &Tree) -> bool {
    match tree {
        Tree::Leaf(uses) => uses.most != Count::Zero,
        Tree::Node(children) => children.iter().any(|child| used(&child.tree)),
    }
}

/// The uses of every variable in scope that a term reaches, by level.
type Counts = BTreeMap<Lvl, Tree>;

fn add_counts(mut left: Counts, right: Counts) -> Counts {
    for (lvl, tree) in right {
        let tree = match left.remove(&lvl) {
            Some(old) => merge(old, tree, Uses::add),
            None => tree,
        };
        left.insert(lvl, tree);
    }
    left
}

/// Two sets of paths joined. A variable one side does not use is unused on
/// that side, at the place that side stands for.
fn join_counts(left: Counts, left_at: Origin, mut right: Counts, right_at: Origin) -> Counts {
    let mut out = Counts::new();
    for (lvl, tree) in left {
        let other = right
            .remove(&lvl)
            .unwrap_or(Tree::Leaf(Uses::none(right_at)));
        out.insert(lvl, merge(tree, other, Uses::join));
    }
    for (lvl, tree) in right {
        out.insert(
            lvl,
            merge(Tree::Leaf(Uses::none(left_at)), tree, Uses::join),
        );
    }
    out
}

fn map_counts(counts: Counts, change: &dyn Fn(Uses) -> Uses) -> Counts {
    counts
        .into_iter()
        .map(|(lvl, tree)| (lvl, map_leaves(tree, change)))
        .collect()
}

/// What a term uses: the counts over the paths through it that return, and
/// over those that never do (`lang.md` 2.6). Either is `None` when the term
/// has no such path.
#[derive(Clone, Debug)]
struct Flow {
    returns: Option<Counts>,
    never: Option<Counts>,
}

impl Flow {
    /// A term that uses nothing and returns.
    fn empty() -> Flow {
        Flow::of(Counts::new())
    }

    /// A term that uses these and returns.
    fn of(counts: Counts) -> Flow {
        Flow {
            returns: Some(counts),
            never: None,
        }
    }

    /// A `match` with no branch: control never gets past it.
    fn stops() -> Flow {
        Flow {
            returns: None,
            never: Some(Counts::new()),
        }
    }

    /// This term and then that one, on one path. A path that never returns
    /// in either part never returns as a whole; it is counted with all of the
    /// other part, since the order of the parts is not the order they run in.
    fn then(self, other: Flow) -> Flow {
        match (self, other) {
            (
                Flow {
                    returns: Some(left),
                    never: None,
                },
                Flow {
                    returns: Some(right),
                    never: None,
                },
            ) => Flow::of(add_counts(left, right)),
            (left, right) => {
                let returns = match (&left.returns, &right.returns) {
                    (Some(a), Some(b)) => Some(add_counts(a.clone(), b.clone())),
                    _ => None,
                };
                let mut never: Option<Counts> = None;
                let pairs = [
                    (&left.never, &right.returns),
                    (&left.returns, &right.never),
                    (&left.never, &right.never),
                ];
                for pair in pairs {
                    if let (Some(a), Some(b)) = pair {
                        let sum = add_counts(a.clone(), b.clone());
                        never = Some(match never {
                            Some(acc) => join_counts(acc, Origin::CHECKER, sum, Origin::CHECKER),
                            None => sum,
                        });
                    }
                }
                Flow { returns, never }
            }
        }
    }

    /// Every use in a position of mark `mark`.
    fn times(self, mark: Mark) -> Flow {
        let change = move |uses: Uses| uses.times(mark);
        Flow {
            returns: self.returns.map(|counts| map_counts(counts, &change)),
            never: self.never.map(|counts| map_counts(counts, &change)),
        }
    }

    /// The branches of a `match`, each with the place of its body. With no
    /// branch, control never gets past the `match`.
    fn join(branches: Vec<(Flow, Origin)>) -> Flow {
        let mut returns: Option<(Counts, Origin)> = None;
        let mut never: Option<Counts> = None;
        for (flow, at) in branches {
            if let Some(counts) = flow.returns {
                returns = Some(match returns {
                    None => (counts, at),
                    Some((acc, first)) => (join_counts(acc, first, counts, at), first),
                });
            }
            if let Some(counts) = flow.never {
                never = Some(match never {
                    None => counts,
                    Some(acc) => join_counts(acc, Origin::CHECKER, counts, Origin::CHECKER),
                });
            }
        }
        if returns.is_none() && never.is_none() {
            return Flow::stops();
        }
        Flow {
            returns: returns.map(|(counts, _)| counts),
            never,
        }
    }

    /// The uses of `lvl`, taken out of both sets.
    fn take(&mut self, lvl: Lvl) -> (Option<Tree>, Option<Tree>) {
        let returns = self.returns.as_mut().map(|counts| {
            counts
                .remove(&lvl)
                .unwrap_or(Tree::Leaf(Uses::none(Origin::CHECKER)))
        });
        let never = self.never.as_mut().and_then(|counts| counts.remove(&lvl));
        (returns, never)
    }

    /// The uses of a function body seen from where the function is made. The
    /// function value returns there even when its body never does, so the
    /// captures are one set: at least what the returning paths use, and at
    /// most what any path uses.
    fn captured(self) -> Flow {
        let counts = match (self.returns, self.never) {
            (Some(returns), Some(never)) => {
                let never = map_counts(never, &|uses| Uses {
                    least: Count::Many,
                    ..uses
                });
                join_counts(returns, Origin::CHECKER, never, Origin::CHECKER)
            }
            (Some(returns), None) => returns,
            (None, Some(never)) => map_counts(never, &|uses| Uses {
                least: Count::Zero,
                unused_at: Origin::CHECKER,
                ..uses
            }),
            (None, None) => Counts::new(),
        };
        Flow::of(counts)
    }
}

// ---- the walk -----------------------------------------------------------------

/// The locals in scope for the walk: the context typing reads, and for each
/// level whether it is the name of a loop, whose calls pass arguments at the
/// marks of the loop's state (`lang.md` 2.14).
#[derive(Clone, Default)]
struct Scope {
    typing: Context,
    loops: Vec<Option<FixId>>,
}

impl Scope {
    fn push(&self, local: Local, name_of: Option<FixId>) -> Scope {
        let mut loops = self.loops.clone();
        loops.push(name_of);
        Scope {
            typing: self.typing.push(local),
            loops,
        }
    }

    fn depth(&self) -> Lvl {
        self.typing.depth()
    }

    fn level(&self, ix: Ix) -> Option<Lvl> {
        Lvl::of_index(self.depth(), ix)
    }

    fn loop_of(&self, lvl: Lvl) -> Option<FixId> {
        self.loops.get(lvl.0 as usize).copied().flatten()
    }

    fn value(&self, lvl: Lvl) -> Option<Value> {
        let ix = lvl.to_index(self.depth())?;
        self.typing.env().get(ix).cloned()
    }
}

/// What a scrutinee or the base of a projection is.
enum Root {
    /// A variable in scope and the fields of the path, outermost first.
    Path(Lvl, Vec<u32>),
    /// A global, which is not counted (`lang.md` 2.2).
    Global(GlobalId),
    /// Anything else.
    Other,
}

/// A node of a path: a value whose fields are read by projection, or a record
/// in memory whose fields are read through an address or a permission
/// (`lang.md` 2.10).
enum Node {
    Value { ty: Value, value: Value },
    Memory { record: Value },
}

struct Walk<'k, 'a> {
    kernel: &'k mut Kernel<'a>,
    /// Whether runtime code may call each axiom asked about so far; `None`
    /// when the size judgment cannot tell.
    runs: BTreeMap<GlobalId, Option<bool>>,
}

impl<'k, 'a> Walk<'k, 'a> {
    fn new(kernel: &'k mut Kernel<'a>) -> Self {
        Walk {
            kernel,
            runs: BTreeMap::new(),
        }
    }

    fn origin(&self, term: TermId) -> Origin {
        self.kernel.store.origin(term).unwrap_or(Origin::CHECKER)
    }

    fn refuse(&self, at: Origin, why: Why) -> Refusal {
        self.kernel.refuse(at, why)
    }

    // ---- a global ---------------------------------------------------------

    /// A global the table calls erased has no runtime parameter and ends
    /// (`lang.md` 1.2, 2.8), and its body stands in an erased position, where
    /// nothing is counted. Any other runs, and its body is counted at `*`.
    fn global(&mut self, id: GlobalId) -> Result<(), Refusal> {
        let signature = self.kernel.signature;
        let info = self.kernel.info;
        let Some(decl) = signature.global(id).copied() else {
            return Err(self.refuse(Origin::CHECKER, Why::Malformed));
        };
        let place = self.origin(decl.body.unwrap_or(decl.ty));
        if info.erased.get(id.index() as usize) == Some(&true) {
            if info.may_not_end.get(id.index() as usize) == Some(&true) {
                return Err(self.refuse(place, Why::Erased));
            }
            let (params, _, _) = self.chain(decl.ty, place)?;
            if params.iter().any(|(mark, _)| *mark != Mark::Erased) {
                return Err(self.refuse(place, Why::Erased));
            }
            return Ok(());
        }
        match decl.body {
            Some(body) => self.count(&Scope::default(), body, Mark::Many).map(|_| ()),
            None => Ok(()),
        }
    }

    /// The binders of a type, down its curried chain of function types, each
    /// with its mark and its type; then the result, and how many variables
    /// the binders took.
    #[allow(clippy::type_complexity)]
    fn chain(
        &mut self,
        ty: TermId,
        at: Origin,
    ) -> Result<(Vec<(Mark, Value)>, Value, Lvl), Refusal> {
        let mut ty = eval(self.kernel, &Env::new(), ty)?;
        let mut depth = 0usize;
        let mut params = Vec::new();
        loop {
            let head = whnf(self.kernel, &ty)?;
            let ValueKind::Pi(telescope, closure) = head.kind() else {
                let depth = Lvl(u32::try_from(depth).unwrap_or(u32::MAX));
                return Ok((params, head, depth));
            };
            let list = binders(self.kernel, telescope, at)?;
            let vars = eval::fresh(Lvl(u32::try_from(depth).unwrap_or(u32::MAX)), list.len());
            for (number, binder) in list.iter().enumerate() {
                let earlier = vars.get(..number).unwrap_or(&[]);
                let binder_ty = binder_type(self.kernel, telescope, binder, earlier)?;
                params.push((binder.mark, binder_ty));
            }
            ty = open(self.kernel, closure, &vars, at)?;
            depth = depth.saturating_add(list.len());
        }
    }

    /// A mention of a global in a runtime position: refused when the table
    /// calls it erased, or when it is an axiom that runtime code may not call
    /// (`lang.md` 2.2).
    fn mention(&mut self, id: GlobalId, at: Origin) -> Result<(), Refusal> {
        let info = self.kernel.info;
        if info.erased.get(id.index() as usize) == Some(&true) {
            return Err(self.refuse(at, Why::ErasedUse));
        }
        let kind = self.kernel.signature.global(id).map(|decl| decl.kind);
        if kind == Some(GlobalKind::Axiom) && self.axiom_runs(id, at)? == Some(false) {
            return Err(self.refuse(at, Why::ErasedUse));
        }
        Ok(())
    }

    /// Whether runtime code may call the axiom `id`: every runtime parameter
    /// and the result have no size (`lang.md` 2.2, 3.3), with every parameter
    /// a hypothesis for the others and for the result. `None` when the size
    /// judgment cannot answer; the table of erased definitions stands then.
    fn axiom_runs(&mut self, id: GlobalId, at: Origin) -> Result<Option<bool>, Refusal> {
        if let Some(&answer) = self.runs.get(&id) {
            return Ok(answer);
        }
        let Some(decl) = self.kernel.signature.global(id).copied() else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let (params, result, depth) = self.chain(decl.ty, at)?;
        let mut known = Vec::new();
        for (_, ty) in &params {
            if let Some(fact) = self.no_size_fact(ty)? {
                known.push(fact);
            }
        }
        let mut judged: Vec<Value> = params
            .into_iter()
            .filter(|(mark, _)| *mark != Mark::Erased)
            .map(|(_, ty)| ty)
            .collect();
        judged.push(result);
        let mut answer = Some(true);
        for ty in &judged {
            match self.no_size(depth, ty, &known)? {
                Some(true) => {}
                other => {
                    answer = other;
                    break;
                }
            }
        }
        self.runs.insert(id, answer);
        Ok(answer)
    }

    /// `T` when `ty` is `NoSize(T)`: a fact that `T` has no size.
    fn no_size_fact(&mut self, ty: &Value) -> Result<Option<Value>, Refusal> {
        let Some(no_size) = self.kernel.signature.builtins().no_size else {
            return Ok(None);
        };
        let ty = whnf(self.kernel, ty)?;
        let ValueKind::Global(head, spine) = ty.kind() else {
            return Ok(None);
        };
        if *head != no_size {
            return Ok(None);
        }
        Ok(match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [of] => Some(of.clone()),
                _ => None,
            },
            _ => None,
        })
    }

    /// The size judgment of `lang.md` 3.3, or `None` when it cannot answer
    /// yet.
    fn no_size(
        &mut self,
        depth: Lvl,
        ty: &Value,
        known: &[Value],
    ) -> Result<Option<bool>, Refusal> {
        match size::no_size(self.kernel, depth, ty, known) {
            Ok(answer) => Ok(Some(answer)),
            Err(refusal) if refusal.why == Why::NotBuilt => Ok(None),
            Err(refusal) => Err(refusal),
        }
    }

    /// The size judgment in a scope, with the facts `NoSize(T)` of its locals
    /// as what is known.
    fn no_size_in(&mut self, scope: &Scope, ty: &Value) -> Result<Option<bool>, Refusal> {
        let mut known = Vec::new();
        for level in 0..scope.depth().0 {
            let Some(local) = scope.typing.at_level(Lvl(level)) else {
                continue;
            };
            let local_ty = local.ty.clone();
            if let Some(fact) = self.no_size_fact(&local_ty)? {
                known.push(fact);
            }
        }
        self.no_size(scope.depth(), ty, &known)
    }

    // ---- terms ------------------------------------------------------------

    /// The uses in `term` at the scale `scale`. An erased position is not
    /// walked: it uses nothing and nothing in it runs.
    fn count(&mut self, scope: &Scope, term: TermId, scale: Mark) -> Result<Flow, Refusal> {
        if scale == Mark::Erased {
            return Ok(Flow::empty());
        }
        let at = self.origin(term);
        enter(self.kernel, at)?;
        let flow = self.count_term(scope, term, scale, at);
        leave(self.kernel);
        flow
    }

    fn count_term(
        &mut self,
        scope: &Scope,
        term: TermId,
        scale: Mark,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let Some(node) = store.term(term) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        match node {
            Term::Var(_) | Term::Proj(..) => match self.root(scope, term, at)? {
                Root::Path(lvl, path) => {
                    let counts = self.use_path(scope, lvl, &path, Count::at(scale), at)?;
                    Ok(Flow::of(counts))
                }
                Root::Global(id) => {
                    self.mention(id, at)?;
                    Ok(Flow::empty())
                }
                // At runtime a projection reads a path (`lang.md` 2.10);
                // anything else is taken apart by a binding first.
                Root::Other => Err(self.refuse(at, Why::Malformed)),
            },
            Term::Global(id) => {
                self.mention(id, at)?;
                Ok(Flow::empty())
            }
            Term::Meta(_) => Err(self.refuse(at, Why::Meta)),
            // Types are erased (`lang.md` 1.3), and so is a proof.
            Term::TypeCon(_)
            | Term::Sort(_)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Decided(_)
            | Term::Ctor(_)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Str(_) => Ok(Flow::empty()),
            Term::Lam(telescope, body) => {
                self.count_function(scope, telescope, None, body, scale, at)
            }
            Term::App(fun, args) => self.count_app(scope, fun, args, scale, at),
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                // An answer the checker did not give is not taken as `*`.
                let Some(&mark) = self.kernel.info.let_marks.get(id.index() as usize) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let ty = eval(self.kernel, scope.typing.env(), data.ty)?;
                let value = eval(self.kernel, scope.typing.env(), data.value)?;
                let lvl = scope.depth();
                let inner = scope.push(
                    Local {
                        ty,
                        mark,
                        definition: Some(value),
                    },
                    None,
                );
                let mut body = self.count(&inner, data.body, scale)?;
                self.check_binder(&mut body, lvl, mark, at)?;
                let value = self.count(scope, data.value, times(scale, mark))?;
                Ok(value.then(body))
            }
            Term::Tuple(ty, fields) => {
                let tuple_ty = whnf_term(self.kernel, scope.typing.env(), ty)?;
                let ValueKind::TupleTy(telescope, _) = tuple_ty.kind() else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let marks: Vec<Mark> = binders(self.kernel, telescope, at)?
                    .iter()
                    .map(|binder| binder.mark)
                    .collect();
                let fields = store.terms(fields);
                if marks.len() != fields.len() {
                    return Err(self.refuse(at, Why::Malformed));
                }
                let mut flow = Flow::empty();
                for (&field, &mark) in fields.iter().zip(&marks) {
                    flow = flow.then(self.count(scope, field, times(scale, mark))?);
                }
                Ok(flow)
            }
            Term::Match(id) => self.count_match(scope, id, scale, at),
            Term::Fix(id) => {
                let Some(data) = store.fix_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                match data.kind {
                    FixKind::Function => {
                        self.count_function(scope, data.telescope, Some(id), data.body, scale, at)
                    }
                    // A loop with no state runs where it is written (`lang.md`
                    // 2.14); one with state is applied to its first values.
                    FixKind::Loop if store.telescope_len(data.telescope) == 0 => {
                        self.count_loop(scope, id, &[], scale, at)
                    }
                    FixKind::Loop => Err(self.refuse(at, Why::Malformed)),
                }
            }
            // The permissions a `Join` puts together are the paths they are;
            // the rest of it names the cell and is erased.
            Term::Join(id) => {
                let Some(data) = store.join_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let mut flow = Flow::empty();
                for &perm in store.terms(data.perms) {
                    flow = flow.then(self.count(scope, perm, scale)?);
                }
                Ok(flow)
            }
        }
    }

    /// A call: the head at the scale, and each argument at the scale times
    /// the mark of its binder. The parameters of a constructor are types and
    /// are not counted; a loop's first values go to its state.
    fn count_app(
        &mut self,
        scope: &Scope,
        fun: TermId,
        args: Range<TermId>,
        scale: Mark,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let args = store.terms(args).to_vec();
        let marks = match store.term(fun) {
            Some(Term::Fix(id))
                if store.fix_data(id).map(|data| data.kind) == Some(FixKind::Loop) =>
            {
                let fix_at = self.origin(fun);
                return self.count_loop(scope, id, &args, scale, fix_at);
            }
            Some(Term::TypeCon(_) | Term::Decided(_)) => return Ok(Flow::empty()),
            Some(Term::Ctor(ctor)) => self.ctor_marks(ctor, at)?,
            _ => self.head_marks(scope, fun, at)?,
        };
        if marks.len() != args.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut flow = self.count(scope, fun, scale)?;
        for (&arg, &mark) in args.iter().zip(&marks) {
            flow = flow.then(self.count(scope, arg, times(scale, mark))?);
        }
        Ok(flow)
    }

    /// The marks a constructor takes its arguments at: its type's parameters
    /// erased, then its fields.
    fn ctor_marks(&self, ctor: CtorId, at: Origin) -> Result<Vec<Mark>, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let found = signature.ctor(ctor).and_then(|decl| {
            let owner = signature.type_con(decl.type_con)?;
            let params = store.telescope(owner.params)?.len();
            let fields = store.telescope(decl.fields)?;
            let mut marks = vec![Mark::Erased; params];
            marks.extend(fields.iter().map(|binder| binder.mark));
            Some(marks)
        });
        found.ok_or_else(|| self.refuse(at, Why::Malformed))
    }

    /// The marks of the binders a head takes its arguments at, read off its
    /// function type.
    fn head_marks(&mut self, scope: &Scope, fun: TermId, at: Origin) -> Result<Vec<Mark>, Refusal> {
        let store = self.kernel.store;
        match store.term(fun) {
            Some(Term::Var(ix)) => {
                if let Some(fix) = scope.level(ix).and_then(|lvl| scope.loop_of(lvl)) {
                    return self.loop_marks(fix, at);
                }
            }
            Some(Term::Lam(telescope, _)) => return self.telescope_marks(telescope, at),
            Some(Term::Fix(id)) => {
                if let Some(data) = store.fix_data(id) {
                    return self.telescope_marks(data.telescope, at);
                }
            }
            _ => {}
        }
        let ty = self.type_of(scope, fun)?;
        let ty = whnf(self.kernel, &ty)?;
        match ty.kind() {
            ValueKind::Pi(telescope, _) => Ok(binders(self.kernel, telescope, at)?
                .iter()
                .map(|binder| binder.mark)
                .collect()),
            _ => Err(self.refuse(at, Why::Malformed)),
        }
    }

    fn telescope_marks(&self, telescope: TelescopeId, at: Origin) -> Result<Vec<Mark>, Refusal> {
        match self.kernel.store.telescope(telescope) {
            Some(list) => Ok(list.iter().map(|binder| binder.mark).collect()),
            None => Err(self.refuse(at, Why::Malformed)),
        }
    }

    /// The marks of a loop's state, as the checker gave them, one for each
    /// binder of the loop.
    fn loop_marks(&self, fix: FixId, at: Origin) -> Result<Vec<Mark>, Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.fix_data(fix) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        match self.kernel.info.loop_marks.get(fix.index() as usize) {
            Some(marks) if marks.len() == store.telescope_len(data.telescope) as usize => {
                Ok(marks.clone())
            }
            _ => Err(self.refuse(at, Why::Malformed)),
        }
    }

    /// A function, or a local function that may call itself: its body is
    /// counted apart, once for one call, with its binders at their marks. Seen
    /// from outside, what it captures is used once for each time the function
    /// value is, and any number of times when it calls itself.
    fn count_function(
        &mut self,
        scope: &Scope,
        telescope: TelescopeId,
        fix: Option<FixId>,
        body: TermId,
        scale: Mark,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let Some(list) = store.telescope(telescope) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let base = scope.depth();
        let mut inner = scope.clone();
        for binder in list {
            let ty = eval(self.kernel, inner.typing.env(), binder.ty)?;
            inner = inner.push(
                Local {
                    ty,
                    mark: binder.mark,
                    definition: None,
                },
                None,
            );
        }
        let itself = match fix {
            Some(id) => {
                let ty = self.fix_type(scope, id, at)?;
                let lvl = inner.depth();
                inner = inner.push(
                    Local {
                        ty,
                        mark: Mark::Many,
                        definition: None,
                    },
                    None,
                );
                Some(lvl)
            }
            None => None,
        };
        let mut flow = self.count(&inner, body, Mark::One)?;
        let mut recursive = false;
        if let Some(lvl) = itself {
            let (returns, never) = flow.take(lvl);
            recursive = returns.as_ref().is_some_and(used) || never.as_ref().is_some_and(used);
        }
        self.check_binders(&mut flow, base, list, at)?;
        let mut flow = flow.captured();
        if recursive {
            flow = flow.times(Mark::Many);
        }
        Ok(flow.times(scale))
    }

    /// A loop run where it is written (`lang.md` 2.14). Its body is counted
    /// once, with the state at the marks the checker gave; a call of its name
    /// passes each argument at the mark of the state it goes to, and each
    /// first value is counted the same way. The body runs any number of
    /// times, so what it captures is used any number of times.
    fn count_loop(
        &mut self,
        scope: &Scope,
        id: FixId,
        firsts: &[TermId],
        scale: Mark,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let marks = self.loop_marks(id, at)?;
        if marks.len() != firsts.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let Some(list) = store.telescope(data.telescope) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let base = scope.depth();
        let mut inner = scope.clone();
        for (binder, &mark) in list.iter().zip(&marks) {
            let ty = eval(self.kernel, inner.typing.env(), binder.ty)?;
            inner = inner.push(
                Local {
                    ty,
                    mark,
                    definition: None,
                },
                None,
            );
        }
        let ty = self.fix_type(scope, id, at)?;
        let itself = inner.depth();
        inner = inner.push(
            Local {
                ty,
                mark: Mark::Many,
                definition: None,
            },
            Some(id),
        );
        let mut flow = self.count(&inner, data.body, Mark::One)?;
        flow.take(itself);
        let state: Vec<Binder> = list
            .iter()
            .zip(&marks)
            .map(|(binder, &mark)| Binder { mark, ..*binder })
            .collect();
        self.check_binders(&mut flow, base, &state, at)?;
        let mut out = flow.captured().times(Mark::Many).times(scale);
        for (&first, &mark) in firsts.iter().zip(&marks) {
            out = out.then(self.count(scope, first, times(scale, mark))?);
        }
        Ok(out)
    }

    /// The type of the name a `Fix` calls itself by: the function type of its
    /// binders to its result.
    fn fix_type(&self, scope: &Scope, id: FixId, at: Origin) -> Result<Value, Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let env = scope.typing.env().clone();
        Ok(Value::new(ValueKind::Pi(
            Telescope::of_term(env.clone(), data.telescope),
            Closure::Term {
                env,
                term: data.result,
            },
        )))
    }

    /// A `match`. Taking the scrutinee apart is one use of it, in each
    /// branch, and each field comes into scope at the scrutinee's mark times
    /// its own (`lang.md` 2.4, 2.6). A catch-all takes nothing apart. At
    /// runtime an erased scrutinee may be matched only under rule 5 of
    /// `lang.md` 1.3, and then the match looks at nothing and uses nothing.
    fn count_match(
        &mut self,
        scope: &Scope,
        id: MatchId,
        scale: Mark,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let Some(data) = store.match_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let scrutinee_at = self.origin(data.scrutinee);
        let root = self.root(scope, data.scrutinee, scrutinee_at)?;
        let mut before = Flow::empty();
        let mark = match &root {
            Root::Path(lvl, path) => self.path_mark(scope, *lvl, path, scrutinee_at)?,
            Root::Global(global) => {
                self.mention(*global, scrutinee_at)?;
                Mark::Many
            }
            // A value made on the spot is owned by the match alone.
            Root::Other => {
                before = self.count(scope, data.scrutinee, scale)?;
                Mark::One
            }
        };
        let ty = self.type_of(scope, data.scrutinee)?;
        let ty = whnf(self.kernel, &ty)?;
        let branches = store.branches(data.branches).to_vec();

        // The field marks of each constructor that fits. A constructor with
        // no branch of its own fits only through the catch-all.
        let mut fitting: Vec<Vec<Mark>> = Vec::new();
        let mut params: Vec<Value> = Vec::new();
        let mut tuple: Option<Telescope> = None;
        match ty.kind() {
            ValueKind::TypeCon(type_con, args) => {
                let Some(decl) = signature.type_con(*type_con) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let count = store.telescope_len(decl.params) as usize;
                params = args.iter().take(count).cloned().collect();
                for &ctor in &decl.ctors {
                    let has_branch = branches.iter().any(|branch| branch.ctor == Some(ctor));
                    let fits =
                        has_branch || (data.default.is_some() && self.fits(scope, &ty, ctor)?);
                    if fits {
                        let marks = self.ctor_marks(ctor, at)?;
                        fitting.push(marks.get(count..).unwrap_or(&[]).to_vec());
                    }
                }
            }
            ValueKind::TupleTy(telescope, _) => {
                let marks = binders(self.kernel, telescope, at)?
                    .iter()
                    .map(|binder| binder.mark)
                    .collect();
                fitting.push(marks);
                tuple = Some(telescope.clone());
            }
            _ => return Err(self.refuse(at, Why::Malformed)),
        }
        let subsingleton = match fitting.as_slice() {
            [] => true,
            [only] => only.iter().all(|&mark| mark == Mark::Erased),
            _ => false,
        };

        // Rule 5 of `lang.md` 1.3: an erased value is looked at only when
        // there is nothing to look at, and a value of a type with no size has
        // no tag to tell two constructors apart.
        if mark == Mark::Erased {
            let allowed =
                subsingleton || (fitting.len() <= 1 && self.no_size_in(scope, &ty)? == Some(true));
            if !allowed {
                return Err(self.refuse(at, Why::ErasedMatch));
            }
        } else if fitting.len() > 1 && self.no_size_in(scope, &ty)? == Some(true) {
            return Err(self.refuse(at, Why::ErasedMatch));
        }
        let takes_apart = mark != Mark::Erased && !subsingleton;

        let mut arms = Vec::with_capacity(branches.len() + 1);
        for branch in &branches {
            let (fields, env) = match (branch.ctor, &tuple) {
                (Some(ctor), _) => {
                    let found = signature
                        .ctor(ctor)
                        .and_then(|decl| store.telescope(decl.fields));
                    let Some(fields) = found else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    (fields.to_vec(), Env::new().extend(&params))
                }
                (None, Some(telescope)) => {
                    (binders(self.kernel, telescope, at)?, telescope.env.clone())
                }
                (None, None) => return Err(self.refuse(at, Why::Malformed)),
            };
            let base = scope.depth();
            let mut inner = scope.clone();
            let mut vars = Vec::with_capacity(fields.len());
            for binder in &fields {
                let ty = eval(self.kernel, &env.extend(&vars), binder.ty)?;
                vars.push(Value::var(inner.depth()));
                inner = inner.push(
                    Local {
                        ty,
                        mark: times(mark, binder.mark),
                        definition: None,
                    },
                    None,
                );
            }
            let mut flow = self.count(&inner, branch.body, scale)?;
            let bound: Vec<Binder> = fields
                .iter()
                .map(|binder| Binder {
                    mark: times(mark, binder.mark),
                    ..*binder
                })
                .collect();
            self.check_binders(&mut flow, base, &bound, at)?;
            if takes_apart && let Root::Path(lvl, path) = &root {
                let taken = self.use_path(scope, *lvl, path, Count::at(scale), scrutinee_at)?;
                flow = Flow::of(taken).then(flow);
            }
            arms.push((flow, self.origin(branch.body)));
        }
        if let Some(default) = data.default {
            let flow = self.count(scope, default, scale)?;
            arms.push((flow, self.origin(default)));
        }
        Ok(before.then(Flow::join(arms)))
    }

    /// Whether a constructor with no branch of its own fits the scrutinee's
    /// type, and so is one the catch-all stands for. When that cannot be
    /// told yet it is taken to fit, which only ever refuses more.
    fn fits(&mut self, scope: &Scope, ty: &Value, ctor: CtorId) -> Result<bool, Refusal> {
        match matching::fits(self.kernel, &scope.typing, ty, ctor) {
            Ok(Fit::Fits(_)) => Ok(true),
            Ok(Fit::NoFit) => Ok(false),
            Err(refusal) if refusal.why == Why::NotBuilt => Ok(true),
            Err(refusal) => Err(refusal),
        }
    }

    /// Checks the binders of `list`, bound from the level `base` on, against
    /// their uses, innermost first, and takes them out of the counts. `place`
    /// is where a binder that is never used stands.
    fn check_binders(
        &mut self,
        flow: &mut Flow,
        base: Lvl,
        list: &[Binder],
        place: Origin,
    ) -> Result<(), Refusal> {
        for (number, binder) in list.iter().enumerate().rev() {
            let offset = u32::try_from(number).unwrap_or(u32::MAX);
            let lvl = Lvl(base.0.saturating_add(offset));
            self.check_binder(flow, lvl, binder.mark, place)?;
        }
        Ok(())
    }

    /// Checks one binder against its uses (`lang.md` 1.1) and takes it out
    /// of the counts.
    fn check_binder(
        &mut self,
        flow: &mut Flow,
        lvl: Lvl,
        mark: Mark,
        place: Origin,
    ) -> Result<(), Refusal> {
        let (returns, never) = flow.take(lvl);
        let blame = returns
            .as_ref()
            .and_then(|tree| misfit(tree, mark, true))
            .or_else(|| never.as_ref().and_then(|tree| misfit(tree, mark, false)));
        match blame {
            Some(at) => Err(self.refuse(known(at, place), Why::Marks)),
            None => Ok(()),
        }
    }

    // ---- paths ------------------------------------------------------------

    /// What `term` is as a path: a variable under projections, a global, or
    /// something else.
    fn root(&self, scope: &Scope, term: TermId, at: Origin) -> Result<Root, Refusal> {
        let store = self.kernel.store;
        let mut fields = Vec::new();
        let mut current = term;
        loop {
            match store.term(current) {
                Some(Term::Proj(base, field, _)) => {
                    fields.push(field);
                    current = base;
                }
                Some(Term::Var(ix)) => {
                    let Some(lvl) = scope.level(ix) else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    fields.reverse();
                    return Ok(Root::Path(lvl, fields));
                }
                Some(Term::Global(id)) => return Ok(Root::Global(id)),
                _ => return Ok(Root::Other),
            }
        }
    }

    /// One use of the path `lvl.path`, counted `count` times, at `at`.
    fn use_path(
        &mut self,
        scope: &Scope,
        lvl: Lvl,
        path: &[u32],
        count: Count,
        at: Origin,
    ) -> Result<Counts, Refusal> {
        let shapes = self.shapes(scope, lvl, path, at)?;
        let mut tree = Tree::Leaf(Uses::none(Origin::CHECKER));
        if !add_at(&mut tree, path, Uses::once(count, at), &shapes) {
            return Err(self.refuse(at, Why::Malformed));
        }
        let mut counts = Counts::new();
        counts.insert(lvl, tree);
        Ok(counts)
    }

    /// The mark of the path `lvl.path`: the variable's times each field's on
    /// the way (`lang.md` 2.4).
    fn path_mark(
        &mut self,
        scope: &Scope,
        lvl: Lvl,
        path: &[u32],
        at: Origin,
    ) -> Result<Mark, Refusal> {
        let Some(local) = scope.typing.at_level(lvl) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let mut mark = local.mark;
        let shapes = self.shapes(scope, lvl, path, at)?;
        for (field, shape) in path.iter().zip(&shapes) {
            match shape.iter().find(|(number, _)| number == field) {
                Some(&(_, field_mark)) => mark = times(mark, field_mark),
                None => return Err(self.refuse(at, Why::Malformed)),
            }
        }
        Ok(mark)
    }

    /// The fields at each step of the path `lvl.path`, the root's first.
    fn shapes(
        &mut self,
        scope: &Scope,
        lvl: Lvl,
        path: &[u32],
        at: Origin,
    ) -> Result<Vec<Shape>, Refusal> {
        if path.is_empty() {
            return Ok(Vec::new());
        }
        let (Some(local), Some(value)) = (scope.typing.at_level(lvl), scope.value(lvl)) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let ty = local.ty.clone();
        let depth = scope.depth();
        let mut node = self.node(&ty, value)?;
        let mut shapes = Vec::with_capacity(path.len());
        for (step, &field) in path.iter().enumerate() {
            let Some(shape) = self.shape(depth, &node, at)? else {
                return Err(self.refuse(at, Why::Malformed));
            };
            shapes.push(shape);
            if step + 1 < path.len() {
                node = self.child(&node, field, at)?;
            }
        }
        Ok(shapes)
    }

    /// The node of a value of type `ty`: a record in memory when `ty` is the
    /// address or the permission of one (`lang.md` 2.10).
    fn node(&mut self, ty: &Value, value: Value) -> Result<Node, Refusal> {
        let builtins = *self.kernel.signature.builtins();
        let ty = whnf(self.kernel, ty)?;
        if let ValueKind::Global(head, spine) = ty.kind()
            && (Some(*head) == builtins.ptr || Some(*head) == builtins.cell_perm)
            && let [Elim::App(args)] = spine.as_slice()
            && let Some(record) = args.first()
        {
            let record = whnf(self.kernel, record)?;
            return Ok(Node::Memory { record });
        }
        Ok(Node::Value { ty, value })
    }

    /// The fields of a record type in weak head normal form, and the
    /// environment their types stand in: a tuple type, or a type with one
    /// constructor that refines no index (`lang.md` 2.10).
    fn fields_of(&mut self, ty: &Value, at: Origin) -> Result<Option<(Vec<Binder>, Env)>, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        match ty.kind() {
            ValueKind::TupleTy(telescope, _) => Ok(Some((
                binders(self.kernel, telescope, at)?,
                telescope.env.clone(),
            ))),
            ValueKind::TypeCon(id, args) => {
                let found = signature.type_con(*id).and_then(|decl| {
                    let [only] = decl.ctors.as_slice() else {
                        return None;
                    };
                    let ctor = signature.ctor(*only)?;
                    let params = store.telescope_len(decl.params) as usize;
                    let plain = ctor.result_indices.is_empty() && args.len() == params;
                    let fields = store.telescope(ctor.fields)?;
                    plain.then(|| fields.to_vec())
                });
                Ok(found.map(|fields| (fields, Env::new().extend(args))))
            }
            _ => Ok(None),
        }
    }

    /// The fields a path can reach from `node`, with their marks. In memory
    /// those are the fields with a cell: not erased, of a type that mentions
    /// no earlier field and has a size (`lang.md` 2.10, 3.3). `None` when the
    /// node is no record.
    fn shape(&mut self, depth: Lvl, node: &Node, at: Origin) -> Result<Option<Shape>, Refusal> {
        match node {
            Node::Value { ty, .. } => Ok(self.fields_of(ty, at)?.map(|(fields, _)| {
                fields
                    .iter()
                    .zip(0u32..)
                    .map(|(binder, number)| (number, binder.mark))
                    .collect()
            })),
            Node::Memory { record } => {
                let Some((fields, env)) = self.fields_of(record, at)? else {
                    return Ok(None);
                };
                let mut shape = Vec::new();
                for (binder, number) in fields.iter().zip(0u32..) {
                    if binder.mark == Mark::Erased || self.mentions(binder.ty, number, 0)? {
                        continue;
                    }
                    let ty = self.field_in_memory(&env, binder, number)?;
                    // Whether a type has a size is not always told yet; a
                    // field is then taken to have a cell, as typing does.
                    if self.no_size(depth, &ty, &[])? != Some(true) {
                        shape.push((number, binder.mark));
                    }
                }
                Ok(Some(shape))
            }
        }
    }

    /// The type of field `number` of a record in memory. Its type mentions no
    /// earlier field, so what stands for them is never read.
    fn field_in_memory(
        &mut self,
        env: &Env,
        binder: &Binder,
        number: u32,
    ) -> Result<Value, Refusal> {
        let first = self.kernel.cache.placeholders(number);
        let unread: Vec<Value> = (0..number)
            .map(|at| Value::var(Lvl(first.0.saturating_add(at))))
            .collect();
        eval(self.kernel, &env.extend(&unread), binder.ty)
    }

    /// The node of field `field` of `node`.
    fn child(&mut self, node: &Node, field: u32, at: Origin) -> Result<Node, Refusal> {
        match node {
            Node::Value { ty, value } => {
                let Some((fields, env)) = self.fields_of(ty, at)? else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let Some(binder) = fields.get(field as usize) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let mut earlier = Vec::with_capacity(field as usize);
                for number in 0..field {
                    earlier.push(eval::project(self.kernel, value, number, at)?);
                }
                let field_ty = eval(self.kernel, &env.extend(&earlier), binder.ty)?;
                let field_value = eval::project(self.kernel, value, field, at)?;
                self.node(&field_ty, field_value)
            }
            Node::Memory { record } => {
                let Some((fields, env)) = self.fields_of(record, at)? else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let Some(binder) = fields.get(field as usize) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let field_ty = self.field_in_memory(&env, binder, field)?;
                let record = whnf(self.kernel, &field_ty)?;
                Ok(Node::Memory { record })
            }
        }
    }

    /// True when `term`, read under `depth` binders of its own, mentions one
    /// of the `count` variables just outside them. A term the store does not
    /// hold counts as mentioning them.
    fn mentions(&mut self, term: TermId, count: u32, depth: u32) -> Result<bool, Refusal> {
        if count == 0 {
            return Ok(false);
        }
        enter(self.kernel, Origin::CHECKER)?;
        let found = self.mentions_term(term, count, depth);
        leave(self.kernel);
        found
    }

    fn mentions_term(&mut self, term: TermId, count: u32, depth: u32) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let Some(node) = store.term(term) else {
            return Ok(true);
        };
        let deeper = |by: u32| depth.saturating_add(by);
        let found = match node {
            Term::Var(ix) => ix.0 >= depth && ix.0 - depth < count,
            Term::Global(_)
            | Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(_)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Str(_)
            // The goal and the hypotheses of a decided hole are closed.
            | Term::Decided(_) => false,
            Term::Pi(id, body) | Term::Lam(id, body) => match self.telescope_mentions(id, count, depth)? {
                None => true,
                Some(len) => self.mentions(body, count, deeper(len))?,
            },
            Term::TupleTy(id, _) => self.telescope_mentions(id, count, depth)?.is_none(),
            Term::App(fun, args) => {
                self.mentions(fun, count, depth)? || self.any(store.terms(args), count, depth)?
            }
            Term::Let(id) => match store.let_data(id) {
                None => true,
                Some(data) => {
                    self.mentions(data.ty, count, depth)?
                        || self.mentions(data.value, count, depth)?
                        || self.mentions(data.body, count, deeper(1))?
                }
            },
            Term::Tuple(ty, fields) => {
                self.mentions(ty, count, depth)? || self.any(store.terms(fields), count, depth)?
            }
            Term::Proj(base, ..) => self.mentions(base, count, depth)?,
            Term::Match(id) => match store.match_data(id) {
                None => true,
                Some(data) => {
                    let mut found = self.mentions(data.scrutinee, count, depth)?
                        || self.mentions(data.motive, count, deeper(1))?;
                    for branch in store.branches(data.branches) {
                        if found {
                            break;
                        }
                        let bound = match branch.ctor {
                            Some(ctor) => signature
                                .ctor(ctor)
                                .map(|decl| store.telescope_len(decl.fields)),
                            None => Some(branch.names.len()),
                        };
                        found = match bound {
                            None => true,
                            Some(bound) => self.mentions(branch.body, count, deeper(bound))?,
                        };
                    }
                    if let (false, Some(default)) = (found, data.default) {
                        found = self.mentions(default, count, depth)?;
                    }
                    found
                }
            },
            Term::Fix(id) => match store.fix_data(id) {
                None => true,
                Some(data) => match self.telescope_mentions(data.telescope, count, depth)? {
                    None => true,
                    Some(len) => {
                        self.mentions(data.result, count, deeper(len))?
                            || self.mentions(data.body, count, deeper(len).saturating_add(1))?
                    }
                },
            },
            Term::Join(id) => match store.join_data(id) {
                None => true,
                Some(data) => {
                    self.mentions(data.record, count, depth)?
                        || self.mentions(data.ptr, count, depth)?
                        || self.mentions(data.state, count, depth)?
                        || self.any(store.terms(data.perms), count, depth)?
                }
            },
        };
        Ok(found)
    }

    /// The length of a telescope none of whose types mentions the variables,
    /// or `None` when one does or the store does not hold it.
    fn telescope_mentions(
        &mut self,
        id: TelescopeId,
        count: u32,
        depth: u32,
    ) -> Result<Option<u32>, Refusal> {
        let Some(list) = self.kernel.store.telescope(id) else {
            return Ok(None);
        };
        for (binder, at) in list.iter().zip(0u32..) {
            if self.mentions(binder.ty, count, depth.saturating_add(at))? {
                return Ok(None);
            }
        }
        Ok(Some(u32::try_from(list.len()).unwrap_or(u32::MAX)))
    }

    fn any(&mut self, terms: &[TermId], count: u32, depth: u32) -> Result<bool, Refusal> {
        for &term in terms {
            if self.mentions(term, count, depth)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // ---- types ------------------------------------------------------------

    /// The type of a term that typing checked already. The common heads are
    /// read directly, so that nothing is checked twice; the rest asks typing.
    fn type_of(&mut self, scope: &Scope, term: TermId) -> Result<Value, Refusal> {
        let store = self.kernel.store;
        let at = self.origin(term);
        let Some(node) = store.term(term) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let env = scope.typing.env().clone();
        match node {
            Term::Var(ix) => match scope.typing.at_index(ix) {
                Some(local) => Ok(local.ty.clone()),
                None => Err(self.refuse(at, Why::Malformed)),
            },
            Term::Global(id) => match self.kernel.signature.global(id) {
                Some(decl) => eval(self.kernel, &Env::new(), decl.ty),
                None => Err(self.refuse(at, Why::Malformed)),
            },
            Term::App(fun, args) => {
                let fun_ty = match store.term(fun) {
                    // A bare constructor or type former is typed without a
                    // check of anything.
                    Some(Term::Ctor(_) | Term::TypeCon(_)) => {
                        typing::type_of(self.kernel, &scope.typing, fun)?
                    }
                    _ => self.type_of(scope, fun)?,
                };
                let fun_ty = whnf(self.kernel, &fun_ty)?;
                let ValueKind::Pi(_, closure) = fun_ty.kind() else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let mut values = Vec::with_capacity(args.len() as usize);
                for &arg in store.terms(args) {
                    values.push(eval(self.kernel, &env, arg)?);
                }
                open(self.kernel, closure, &values, at)
            }
            Term::Fix(id) => {
                let Some(data) = store.fix_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                if data.kind == FixKind::Loop && store.telescope_len(data.telescope) == 0 {
                    return eval(self.kernel, &env, data.result);
                }
                self.fix_type(scope, id, at)
            }
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let ty = eval(self.kernel, &env, data.ty)?;
                let value = eval(self.kernel, &env, data.value)?;
                let inner = scope.push(
                    Local {
                        ty,
                        mark: Mark::Many,
                        definition: Some(value),
                    },
                    None,
                );
                self.type_of(&inner, data.body)
            }
            Term::Match(id) => {
                let Some(data) = store.match_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let scrutinee = eval(self.kernel, &env, data.scrutinee)?;
                eval(self.kernel, &env.push(scrutinee), data.motive)
            }
            _ => typing::type_of(self.kernel, &scope.typing, term),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALL: [Count; 3] = [Count::Zero, Count::One, Count::Many];

    #[test]
    fn counts_add_as_the_table_of_multiplicities_says() {
        use Count::{Many, One, Zero};
        // Row by row, the `+` table of `lang.md` 1.1.
        let table = [[Zero, One, Many], [One, Many, Many], [Many, Many, Many]];
        for (left, row) in ALL.iter().zip(table) {
            for (right, sum) in ALL.iter().zip(row) {
                assert_eq!(left.plus(*right), sum, "{left:?} + {right:?}");
            }
        }
    }

    #[test]
    fn counts_multiply_as_the_table_of_multiplicities_says() {
        use Count::{Many, One, Zero};
        let marks = [Mark::Erased, Mark::One, Mark::Many];
        // Row by row, the `x` table of `lang.md` 1.1, the count on the left.
        let table = [[Zero, Zero, Zero], [Zero, One, Many], [Zero, Many, Many]];
        for (count, row) in ALL.iter().zip(table) {
            for (mark, product) in marks.iter().zip(row) {
                assert_eq!(count.times(*mark), product, "{count:?} x {mark:?}");
            }
        }
    }

    #[test]
    fn a_count_fits_a_mark_as_the_rules_say() {
        assert!(Count::Zero.fits(Mark::Erased));
        assert!(!Count::One.fits(Mark::Erased));
        assert!(Count::One.fits(Mark::One));
        assert!(!Count::Zero.fits(Mark::One));
        assert!(!Count::Many.fits(Mark::One));
        for count in ALL {
            assert!(count.fits(Mark::Many));
        }
    }

    #[test]
    fn marks_multiply_like_counts() {
        assert_eq!(times(Mark::One, Mark::Many), Mark::Many);
        assert_eq!(times(Mark::Many, Mark::Erased), Mark::Erased);
        assert_eq!(times(Mark::One, Mark::One), Mark::One);
    }

    #[test]
    fn two_uses_are_blamed_at_the_later_one() {
        let first = Uses::once(Count::One, Origin(3));
        let second = Uses::once(Count::One, Origin(7));
        let both = first.add(second);
        assert_eq!(both.most, Count::Many);
        assert_eq!(both.most_at, Origin(7));
        assert_eq!(second.add(first).most_at, Origin(7));
    }

    #[test]
    fn a_branch_that_does_not_use_a_leaf_is_blamed_for_it() {
        let used = Uses::once(Count::One, Origin(3));
        let unused = Uses::none(Origin(9));
        let joined = used.join(unused);
        assert_eq!(joined.least, Count::Zero);
        assert_eq!(joined.most, Count::One);
        let leaf = Tree::Leaf(joined);
        assert_eq!(misfit(&leaf, Mark::One, true), Some(Origin(9)));
        // On a path that never returns the unused value is excused.
        assert_eq!(misfit(&leaf, Mark::One, false), None);
        assert_eq!(misfit(&leaf, Mark::Many, true), None);
    }

    #[test]
    fn a_whole_use_of_a_record_uses_each_field_at_its_own_mark() {
        let shape = vec![(0, Mark::One), (1, Mark::Erased), (2, Mark::Many)];
        let mut tree = Tree::Leaf(Uses::none(Origin::CHECKER));
        assert!(add_at(
            &mut tree,
            &[0],
            Uses::once(Count::One, Origin(2)),
            &[shape]
        ));
        assert!(add_at(
            &mut tree,
            &[],
            Uses::once(Count::One, Origin(4)),
            &[]
        ));
        let Tree::Node(children) = &tree else {
            panic!("a path splits the leaf into fields");
        };
        let leaf = |at: usize| match children.get(at).map(|child| &child.tree) {
            Some(Tree::Leaf(uses)) => Some(uses.most),
            _ => None,
        };
        // The owned field was moved out and then used again with the whole.
        assert_eq!(leaf(0), Some(Count::Many));
        // An erased field is not there at runtime, so the whole does not use it.
        assert_eq!(leaf(1), Some(Count::Zero));
        assert_eq!(leaf(2), Some(Count::Many));
        assert_eq!(misfit(&tree, Mark::One, true), Some(Origin(4)));
    }

    #[test]
    fn a_path_that_never_returns_adds_nothing_to_the_join() {
        let mut uses = Counts::new();
        uses.insert(Lvl(0), Tree::Leaf(Uses::once(Count::One, Origin(1))));
        let joined = Flow::join(vec![
            (Flow::of(uses), Origin(1)),
            (Flow::stops(), Origin(2)),
        ]);
        let mut joined = joined;
        let (returns, never) = joined.take(Lvl(0));
        assert!(returns.is_some_and(|tree| misfit(&tree, Mark::One, true).is_none()));
        assert!(never.is_none());
        // A `match` with no branch never returns at all.
        let stops = Flow::join(Vec::new());
        assert!(stops.returns.is_none());
    }
}
