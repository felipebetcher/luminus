//! The uses of every binder against the class of its type, and the erased
//! fragment (`lang.md` 1.1 to 1.3, 2.5, 2.10). The uses of each binder are
//! counted along every path and checked against the class it is held at,
//! read off its type at the instance where it is bound: a binder held `1` or
//! `tracked` is used exactly once, a `0` binder never where a use is counted,
//! a `*` binder any number of times. What is written at the head of a
//! binder's type comes first: `0 T` only mentions the value, `tracked T` owns
//! it out of the program, and `1 T` uses it once (`lang.md` 1.2). A class not
//! known counts as rule 2 of 1.3 says.
//!
//! One walk over the body of a global does it. A use of a variable or of a
//! path of it counts the scale of its position: the product of the classes of
//! the positions around it, where a position that runs or is tracked counts
//! 1, and an erased position is `0` and is not walked at all. The body of a
//! tracked function is counted as the body of one that runs is, with its
//! binders held as the fields of a value held `tracked` are (2.4), wherever
//! the function stands. Counts add along a path and are joined across the branches of a
//! `match`. A variable that holds a record is counted field by field
//! (`lang.md` 2.10): the use of a path lands on that field, and the use of
//! the whole lands on every field, times the field's own class.
//!
//! A path that ends in a `match` with no branch never returns (`lang.md`
//! 2.6). What such a path leaves unused is excused there, and only that: a
//! second use on the way, or a runtime use of an erased binder, is still
//! refused. So the walk keeps two sets of counts, the ones of the paths that
//! return and the ones of the paths that never do.

use std::collections::BTreeMap;

use lus_core::check::Kind;
use lus_core::ids::{
    Class, CtorId, FixId, GlobalId, Ix, Lvl, MatchId, Origin, PlaceId, TelescopeId, TermId,
};
use lus_core::term::{Binder, FixKind, Form, PiClass, Place, Range, Term};

use crate::cells::{self, Held};
use crate::class::{self, open_binders};
use crate::eval::{self, binder_type, binders, enter, eval, leave, open, whnf, whnf_term};
use crate::matching::{self, Fit};
use crate::size;
use crate::typing::{self, Closedness, Context, Local};
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// Checks the uses of every binder of the global `id` against the classes of
/// their types (`Why::Marks`, `Why::Capture`), and its entry in the table of
/// erased definitions (`Why::ErasedUse`, `Why::ErasedMatch`, `Why::Erased`).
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

    /// The count of this use in a position of class `class`: the product of
    /// `lang.md` 1.1. A use in a position that is tracked counts as one in a
    /// position that runs.
    pub fn times(self, class: Class) -> Count {
        match (self, class) {
            (Count::Zero, _) | (_, Class::Zero) => Count::Zero,
            (count, Class::One | Class::Tracked) => count,
            (_, Class::Many) => Count::Many,
        }
    }

    /// True when a binder whose uses have the limit `limit` may be used this
    /// many times.
    pub fn fits(self, limit: Limit) -> bool {
        match limit {
            Limit::Zero => self == Count::Zero,
            Limit::One => self == Count::One,
            Limit::AtMostOne => self != Count::Many,
            Limit::Many => true,
        }
    }

    /// The count of one use at the scale `scale`.
    fn at(scale: Class) -> Count {
        Count::One.times(scale)
    }
}

/// What the uses of a binder must add up to on a path that returns: none for
/// a `0` binder, exactly one for a binder held `1` or `tracked`, any number
/// for a `*` one. A
/// writer lends its cell back when it ends, so it may be used once or not at
/// all (`lang.md` 4.6).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Limit {
    /// Never used at runtime.
    Zero,
    /// Used exactly once.
    One,
    /// Used once or not at all.
    AtMostOne,
    /// Used any number of times.
    Many,
}

impl Limit {
    /// The limit of a binder of class `class`.
    pub fn of(class: Class) -> Limit {
        match class {
            Class::Zero => Limit::Zero,
            Class::One | Class::Tracked => Limit::One,
            Class::Many => Limit::Many,
        }
    }

    /// The limit of a field held at `class` in a whole with this limit: the
    /// product of `lang.md` 1.1, where a field of a value used at most once
    /// is used at most once as well.
    fn times(self, class: Class) -> Limit {
        match (self, class) {
            (Limit::Zero, _) | (_, Class::Zero) => Limit::Zero,
            (limit, Class::One | Class::Tracked) => limit,
            (_, Class::Many) => Limit::Many,
        }
    }
}

/// The scale of a position held at `right` inside a position of the scale
/// `left` (`lang.md` 1.1). An erased position stays erased. Inside one that
/// runs once the position is as its binder holds it. Inside a tracked one
/// nothing is in the program: what a binder of class `*` is given there is
/// only mentioned, and the rest is tracked (2.4). Inside one counted `*`
/// every use is counted `*`.
pub fn times(left: Class, right: Class) -> Class {
    match (left, right) {
        (Class::Zero, _) | (_, Class::Zero) | (Class::Tracked, Class::Many) => Class::Zero,
        (Class::One, right) => right,
        (Class::Tracked, Class::One | Class::Tracked) => Class::Tracked,
        (Class::Many, _) => Class::Many,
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
    /// Where a path names the variable at runtime without using it up: a
    /// read, a write or a lend of a cell it heads (`lang.md` 2.10, 4.6). It
    /// adds to no count, but a variable that is erased or captured may not be
    /// named.
    touched: Option<Origin>,
}

impl Uses {
    /// No use, on a path that `at` stands for.
    fn none(at: Origin) -> Uses {
        Uses {
            least: Count::Zero,
            most: Count::Zero,
            unused_at: at,
            most_at: Origin::CHECKER,
            touched: None,
        }
    }

    /// A mention at `at` that uses nothing up.
    fn mention(at: Origin) -> Uses {
        Uses {
            touched: Some(at),
            ..Uses::none(Origin::CHECKER)
        }
    }

    /// One use at `at`, counted `count` times.
    fn once(count: Count, at: Origin) -> Uses {
        Uses {
            least: count,
            most: count,
            unused_at: Origin::CHECKER,
            most_at: at,
            touched: None,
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
            touched: self.touched.or(other.touched),
        }
    }

    /// These uses in a position of class `class`.
    fn times(self, class: Class) -> Uses {
        Uses {
            least: self.least.times(class),
            most: self.most.times(class),
            touched: if class == Class::Zero {
                None
            } else {
                self.touched
            },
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
            touched: self.touched.or(other.touched),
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

/// One field of a record in a tree: its number, its class, and its uses.
#[derive(Clone, Debug)]
struct Child {
    field: u32,
    class: Class,
    tree: Tree,
}

/// The fields of a record a path can reach, each with its class.
type Shape = Vec<(u32, Class)>;

/// A leaf read as the fields of `like`: a use of the whole is a use of every
/// field, times the field's own class.
fn split(uses: Uses, like: &[Child]) -> Vec<Child> {
    like.iter()
        .map(|child| Child {
            field: child.field,
            class: child.class,
            tree: Tree::Leaf(uses.times(child.class)),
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
                .map(|&(field, class)| Child {
                    field,
                    class,
                    tree: Tree::Leaf(leaf.times(class)),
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

/// The place of the first leaf whose uses do not fit its limit, which is the
/// binder's limit times the classes of the fields down to it. On a path that
/// returns a `1` leaf must be used, and on one that never returns it may be
/// left unused (`lang.md` 2.6).
fn misfit(tree: &Tree, limit: Limit, returns: bool) -> Option<Origin> {
    match tree {
        Tree::Leaf(uses) => {
            let too_many = match limit {
                Limit::Zero => uses.most != Count::Zero,
                Limit::One | Limit::AtMostOne => uses.most == Count::Many,
                Limit::Many => false,
            };
            if too_many {
                return Some(uses.most_at);
            }
            // A mention at runtime is a use of what is erased.
            if limit == Limit::Zero && uses.touched.is_some() {
                return uses.touched;
            }
            (returns && limit == Limit::One && uses.least == Count::Zero).then_some(uses.unused_at)
        }
        Tree::Node(children) => children
            .iter()
            .find_map(|child| misfit(&child.tree, limit.times(child.class), returns)),
    }
}

/// The place of the first use a leaf of the tree has, when it has one.
fn first_use(tree: &Tree) -> Option<Origin> {
    match tree {
        Tree::Leaf(uses) => (uses.most != Count::Zero)
            .then_some(uses.most_at)
            .or(uses.touched),
        Tree::Node(children) => children.iter().find_map(|child| first_use(&child.tree)),
    }
}

/// True when some leaf of the tree is used.
fn used(tree: &Tree) -> bool {
    first_use(tree).is_some()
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

    /// Every use in a position of class `class`.
    fn times(self, class: Class) -> Flow {
        let change = move |uses: Uses| uses.times(class);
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

    /// Every variable used on some path, with the trees of its uses.
    fn used(&self) -> impl Iterator<Item = (&Lvl, &Tree)> {
        self.returns
            .iter()
            .chain(self.never.iter())
            .flat_map(|counts| counts.iter())
            .filter(|(_, tree)| used(tree))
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

/// What a local of the walk is bound as: a value of a class, or the name a
/// loop or a local function calls itself by. A self name is a code address,
/// so a lambda that calls it captures nothing (`lang.md` 2.5).
#[derive(Clone, Copy, Debug)]
enum Bound {
    Value(Class),
    Loop,
    Function,
}

impl Bound {
    /// The class the local is counted at. A self name is a function value.
    fn class(self) -> Class {
        match self {
            Bound::Value(class) => class,
            Bound::Loop | Bound::Function => Class::Many,
        }
    }
}

/// The locals in scope for the walk: the context typing reads, and for each
/// level what it is bound as.
#[derive(Clone, Default)]
struct Scope {
    typing: Context,
    bound: Vec<Bound>,
}

impl Scope {
    fn push(&self, ty: Value, definition: Option<Value>, bound: Bound) -> Scope {
        let mut list = self.bound.clone();
        list.push(bound);
        // What is held at `0`, and the name of a local function, are no
        // runtime variables (`lang.md` 2.15).
        let closedness = match bound {
            Bound::Value(Class::Zero) | Bound::Function => Closedness::Closed,
            Bound::Value(_) | Bound::Loop => Closedness::ByType,
        };
        Scope {
            typing: self.typing.push_as(Local { ty, definition }, closedness),
            bound: list,
        }
    }

    fn depth(&self) -> Lvl {
        self.typing.depth()
    }

    fn level(&self, ix: Ix) -> Option<Lvl> {
        Lvl::of_index(self.depth(), ix)
    }

    fn bound(&self, lvl: Lvl) -> Option<Bound> {
        self.bound.get(lvl.0 as usize).copied()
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

/// What holds the binders an argument list is given to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Holder {
    /// A function of that kind (`lang.md` 1.2): one that runs holds each
    /// binder at the class it is declared of, a tracked one as the fields of
    /// a value held `tracked` are, and an erased one at `0`.
    Function(Kind),
    /// A constructor or a tuple, whose value is built held at that class
    /// (`lang.md` 2.4).
    Built(Class),
}

/// How a global is mentioned: called, with its arguments, or as a value.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mention {
    Call,
    Value,
}

struct Walk<'k, 'a> {
    kernel: &'k mut Kernel<'a>,
    /// Whether runtime code may call each `0 function` declaration asked
    /// about so far.
    runs: BTreeMap<GlobalId, bool>,
    /// The kind of the function whose body is being counted: one that runs,
    /// or a tracked one (`lang.md` 1.2). An erased one is not counted.
    kind: Kind,
    /// The tracked functions typing met in the global being checked. Each is
    /// counted apart, so the walk passes over it where it stands.
    tracked: Vec<(TermId, Context)>,
}

impl<'k, 'a> Walk<'k, 'a> {
    fn new(kernel: &'k mut Kernel<'a>) -> Self {
        Walk {
            kernel,
            runs: BTreeMap::new(),
            kind: Kind::Runs,
            tracked: Vec::new(),
        }
    }

    fn origin(&self, term: TermId) -> Origin {
        self.kernel.store.origin(term).unwrap_or(Origin::CHECKER)
    }

    fn refuse(&self, at: Origin, why: Why) -> Refusal {
        self.kernel.refuse(at, why)
    }

    fn counting(&mut self, cx: &Context, binder: &Binder, ty: &Value) -> Result<Class, Refusal> {
        class::counting(self.kernel, cx, binder.written, ty)
    }

    /// The class a binder declared of class `declared` is held at in the
    /// function being counted (`lang.md` 1.2): a tracked function holds its
    /// binders as the fields of a value held `tracked` are, one declared `*`
    /// at `0` and one declared `1` or `tracked` at `tracked`.
    fn holds(&self, declared: Class) -> Class {
        match self.kind {
            Kind::Tracked => class::held(Class::Tracked, declared),
            Kind::Runs | Kind::Erased => declared,
        }
    }

    /// The scale the body of the function being counted stands at: one call
    /// of it, which runs or is tracked.
    fn body_scale(&self) -> Class {
        match self.kind {
            Kind::Tracked => Class::Tracked,
            Kind::Runs | Kind::Erased => Class::One,
        }
    }

    /// The class a value built at the scale `scale` is held at (`lang.md`
    /// 2.4): its fields are held as the fields of a value of that class are.
    fn built_at(scale: Class) -> Class {
        match scale {
            Class::Tracked => Class::Tracked,
            Class::Zero => Class::Zero,
            Class::One | Class::Many => Class::One,
        }
    }

    // ---- a global ---------------------------------------------------------

    /// A definition is erased, is tracked or runs by its type (`lang.md`
    /// 1.2), and one that may not end runs whatever its type (2.8). The table
    /// of kinds follows that: it may not call erased a definition that runs,
    /// whose body would not be counted and whose code would run, nor say that
    /// one whose type is erased and that ends runs, and it says a function is
    /// tracked exactly when it is written `tracked function`. Where the type
    /// leaves the class open, the table decides, and a definition it says
    /// runs is counted at runtime, which is the stricter check: what passes
    /// there passes erased too (1.2). An erased body stands in an erased
    /// position, where nothing is counted; one that runs is counted at `*`;
    /// and a tracked one counts its tokens, and ends. A declaration has no
    /// body to count.
    fn global(&mut self, id: GlobalId) -> Result<(), Refusal> {
        let signature = self.kernel.signature;
        let info = self.kernel.info;
        let Some(decl) = signature.global(id).copied() else {
            return Err(self.refuse(Origin::CHECKER, Why::Malformed));
        };
        let Some(body) = decl.body else {
            return Ok(());
        };
        let place = self.origin(body);
        let may_not_end = info.may_not_end.get(id.index() as usize) == Some(&true);
        let ty = eval(self.kernel, &Env::new(), decl.ty)?;
        // A definition written `0 T` is a ghost constant: erased whatever the
        // class of `T` (`lang.md` 1.2).
        let by_type = if signature.is_ghost(id) {
            Some(Kind::Erased)
        } else {
            class::kind_by_type(self.kernel, &ty)?
        };
        self.tracked = self
            .kernel
            .tracked_functions
            .iter()
            .filter(|(global, _, _)| *global == id)
            .map(|(_, term, cx)| (*term, cx.clone()))
            .collect();
        let table = info.erased.get(id.index() as usize).copied();
        match table.unwrap_or_default() {
            Kind::Erased => {
                if may_not_end || matches!(by_type, Some(Kind::Runs | Kind::Tracked)) {
                    return Err(self.refuse(place, Why::Erased));
                }
            }
            Kind::Tracked => {
                // A tracked function ends, and only what is written
                // `tracked function` is one.
                if may_not_end || by_type != Some(Kind::Tracked) {
                    return Err(self.refuse(place, Why::Erased));
                }
                // Its body is counted with the tracked functions typing
                // met. A body that is no function written there stands in a
                // tracked position.
                if !self.tracked.iter().any(|(term, _)| *term == body) {
                    self.kind = Kind::Tracked;
                    let counted = self.count(&Scope::default(), body, Class::Tracked);
                    self.kind = Kind::Runs;
                    counted?;
                }
            }
            Kind::Runs => {
                // A definition whose type says it is erased, and that ends,
                // is erased: a table that says it runs would give code to a
                // value that has none. So would one for a tracked function.
                let erased = by_type == Some(Kind::Erased) && !may_not_end;
                if erased || by_type == Some(Kind::Tracked) {
                    return Err(self.refuse(place, Why::Erased));
                }
                self.count(&Scope::default(), body, Class::Many)?;
            }
        }
        for (term, cx) in self.tracked.clone() {
            self.count_tracked(term, &cx)?;
        }
        Ok(())
    }

    /// Counts the body of a tracked function typing met, typed in `cx`
    /// (`lang.md` 2.5). What it mentions from outside is erased there: a use
    /// of a variable of the scope around it that is counted is refused, as a
    /// capture is.
    fn count_tracked(&mut self, term: TermId, cx: &Context) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let at = self.origin(term);
        let scope = Scope {
            typing: cx.clone(),
            bound: vec![Bound::Value(Class::Many); cx.depth().0 as usize],
        };
        let (telescope, fix, body) = match store.term(term) {
            Some(Term::Lam(telescope, body)) => (telescope, None, body),
            Some(Term::Fix(id)) => match store.fix_data(id) {
                Some(data) => (data.telescope, Some(id), data.body),
                None => return Err(self.refuse(at, Why::Malformed)),
            },
            _ => return Err(self.refuse(at, Why::Malformed)),
        };
        let outer = std::mem::replace(&mut self.kind, Kind::Tracked);
        let counted = self.count_function(&scope, telescope, fix, body, Class::Tracked, at);
        self.kind = outer;
        counted.map(|_| ())
    }

    /// A mention of a global in a runtime position. A definition the table
    /// calls erased is refused, and so is one written `0 function`, which is
    /// erased whatever the table says (`lang.md` 1.2, 2.5). A declaration
    /// whose type is erased, a `0 function` or a value of class `0`, has no
    /// code: it is refused as a value, and called only when runtime code may
    /// call it (`lang.md` 2.2).
    fn mention(&mut self, id: GlobalId, how: Mention, at: Origin) -> Result<(), Refusal> {
        let info = self.kernel.info;
        let Some(decl) = self.kernel.signature.global(id).copied() else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let ty = eval(self.kernel, &Env::new(), decl.ty)?;
        if decl.body.is_some() {
            let written_zero = matches!(
                whnf(self.kernel, &ty)?.kind(),
                ValueKind::Pi(_, _, PiClass::Zero)
            );
            if written_zero
                || info.erased.get(id.index() as usize) == Some(&lus_core::check::Kind::Erased)
            {
                return Err(self.refuse(at, Why::ErasedUse));
            }
            return Ok(());
        }
        if class::erased_by_type(self.kernel, &ty)? != Some(true) {
            return Ok(());
        }
        // An erased function is mentioned in erased positions only
        // (`lang.md` 1.2). While the signature says that only tokens act, a
        // `0 function` declaration still moves what it takes, and code that
        // runs calls one that handles nothing with a size.
        let moves = !self.kernel.signature.resources_act();
        if how == Mention::Value || !moves || !self.declared_runs(id, &ty, at)? {
            return Err(self.refuse(at, Why::ErasedUse));
        }
        Ok(())
    }

    /// Whether runtime code may call the declaration `id` of the erased type
    /// `ty`: every binder of the call that is not `0`, and the result, have
    /// no size, with every binder a hypothesis for the others and for the
    /// result (`lang.md` 2.2, 3.3). Then the call is nothing.
    fn declared_runs(&mut self, id: GlobalId, ty: &Value, at: Origin) -> Result<bool, Refusal> {
        if let Some(&answer) = self.runs.get(&id) {
            return Ok(answer);
        }
        let normal = whnf(self.kernel, ty)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            return Ok(false);
        };
        let list = binders(self.kernel, telescope, at)?;
        let (inner, vars) = open_binders(self.kernel, &Context::new(), telescope)?;
        let mut known = Vec::new();
        let mut judged = Vec::new();
        let mut before = Context::new();
        for (number, binder) in list.iter().enumerate() {
            let earlier = vars.get(..number).unwrap_or(&[]);
            let binder_ty = binder_type(self.kernel, telescope, binder, earlier)?;
            if size::is_hypothesis(self.kernel, &binder_ty)? {
                known.push(binder_ty.clone());
            }
            if self.counting(&before, binder, &binder_ty)? != Class::Zero {
                judged.push(binder_ty.clone());
            }
            before = before.push(Local {
                ty: binder_ty,
                definition: None,
            });
        }
        judged.push(open(self.kernel, closure, &vars, at)?);
        let mut answer = true;
        for ty in &judged {
            if !size::no_size(self.kernel, &inner, ty, &known)? {
                answer = false;
                break;
            }
        }
        self.runs.insert(id, answer);
        Ok(answer)
    }

    /// The size judgment in a scope, with the hypotheses about sizes among its
    /// locals as what is known.
    fn no_size_in(&mut self, scope: &Scope, ty: &Value) -> Result<bool, Refusal> {
        let mut known = Vec::new();
        for level in 0..scope.depth().0 {
            let Some(local) = scope.typing.at_level(Lvl(level)) else {
                continue;
            };
            let local_ty = local.ty.clone();
            if size::is_hypothesis(self.kernel, &local_ty)? {
                known.push(local_ty);
            }
        }
        size::no_size(self.kernel, &scope.typing, ty, &known)
    }

    // ---- terms ------------------------------------------------------------

    /// The uses in `term` at the scale `scale`. An erased position is not
    /// walked: it uses nothing and nothing in it runs.
    fn count(&mut self, scope: &Scope, term: TermId, scale: Class) -> Result<Flow, Refusal> {
        if scale == Class::Zero {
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
        scale: Class,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let Some(node) = store.term(term) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        // A tracked function is counted apart, in a scope where everything
        // around it is erased (`lang.md` 2.5).
        if self.tracked.iter().any(|(tracked, _)| *tracked == term) {
            return Ok(Flow::empty());
        }
        // A tracked function emits no code, so no cell is lent, read or
        // written where it counts a use, and no array is made (`lang.md`
        // 2.5).
        let runs = matches!(
            node,
            Term::Lend(..) | Term::Read(_) | Term::Write(..) | Term::List(..) | Term::Repeat(..)
        );
        if runs && self.kind == Kind::Tracked {
            return Err(self.refuse(at, Why::Action));
        }
        match node {
            Term::Form(id) => {
                let Some(form) = store.form(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                // The cell of a local lives in the frame, which a tracked
                // function has none of (`lang.md` 2.5, 2.10).
                if matches!(form, Form::Cell(_) | Form::End(..)) && self.kind == Kind::Tracked {
                    return Err(self.refuse(at, Why::Action));
                }
                // Each part that stands where the form does is used there:
                // a token a form takes is used once by it, and the record
                // whose field is addressed is read. A type, and the content
                // a mend names, are erased (`lang.md` 1.3, 2.10).
                let mut flow = Flow::empty();
                for part in store.form_code_parts(form) {
                    flow = flow.then(self.count(scope, part, scale)?);
                }
                Ok(flow)
            }
            // A type, a place and the content of a cell are erased
            // (`lang.md` 1.3, 2.10).
            Term::Array(..) | Term::Ref(..) | Term::Mut(..) | Term::Place(_) | Term::Val(_) => {
                Ok(Flow::empty())
            }
            // A lend, a read and a write name the variable that heads the
            // cell without using it up: a `1` pointer is still freed once
            // after a read through it, and a writer is used through its
            // paths any number of times (`lang.md` 2.10, 4.6). A write uses
            // its value. Which cell holds what is the content's rule.
            Term::Lend(_, cell) => Ok(self.name_cell(scope, cell, at)),
            // A local that is no array has no twin to say what its cell
            // holds, so a read of it, or of a field of it, is a use of that
            // path at the class of its content: reading a `1` value out
            // copies it (`lang.md` 2.10).
            Term::Read(cell) => match self.local_path(scope, cell, at)? {
                Some((lvl, path)) => {
                    let counts = self.use_path(scope, lvl, &path, Count::at(scale), at)?;
                    Ok(Flow::of(counts))
                }
                None => Ok(self.name_cell(scope, cell, at)),
            },
            Term::Write(cell, value) => {
                let named = self.name_cell(scope, cell, at);
                let written = self.count(scope, value, scale)?;
                Ok(named.then(written))
            }
            Term::List(_, items) => {
                let mut flow = Flow::empty();
                for &item in store.terms(items) {
                    flow = flow.then(self.count(scope, item, scale)?);
                }
                Ok(flow)
            }
            // `[e; n]` at runtime stores the one value of `e` in `n` cells:
            // an item of class `1` is used `n` times, whatever `n`, and `0`
            // or more than one use of it is refused (`lang.md` 2.10, 1.1).
            Term::Repeat(elem, item, _) => {
                if scale != Class::Zero {
                    let ty = eval(self.kernel, scope.typing.env(), elem)?;
                    let class = class::class_of(self.kernel, &scope.typing, &ty)?.counted();
                    if matches!(class, Class::One | Class::Tracked) {
                        return Err(self.refuse(at, Why::Marks));
                    }
                }
                self.count(scope, item, scale)
            }
            // The checker computes the term of a `const` and it never runs:
            // it counts `0`, and what runs is the value form (`lang.md`
            // 2.15).
            Term::Const(_, form) => self.count(scope, form, scale),
            Term::Var(_) | Term::Proj(..) => match self.root(scope, term, at)? {
                Root::Path(lvl, path) => {
                    let counts = self.use_path(scope, lvl, &path, Count::at(scale), at)?;
                    Ok(Flow::of(counts))
                }
                Root::Global(id) => {
                    self.mention(id, Mention::Value, at)?;
                    Ok(Flow::empty())
                }
                // At runtime a projection reads a path (`lang.md` 2.10);
                // anything else is taken apart by a binding first.
                Root::Other => Err(self.refuse(at, Why::Malformed)),
            },
            Term::Global(id) => {
                self.mention(id, Mention::Value, at)?;
                Ok(Flow::empty())
            }
            Term::Meta(_) => Err(self.refuse(at, Why::Meta)),
            // Types are erased (`lang.md` 1.3), and so is a proof.
            Term::TypeCon(_)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Decided(_)
            | Term::Ctor(_)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Integer(..)
            | Term::Str(_) => Ok(Flow::empty()),
            Term::Lam(telescope, body) => {
                self.count_function(scope, telescope, None, body, scale, at)
            }
            Term::App(fun, args) => self.count_app(scope, fun, args, scale, at),
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let ty = eval(self.kernel, scope.typing.env(), data.ty)?;
                let declared = class::counting(self.kernel, &scope.typing, data.written, &ty)?;
                // Where nothing is in the program, in a tracked position and
                // in a tracked function, a binding declared `*` is held at
                // `0` (`lang.md` 1.2, 2.4).
                let tracked = scale == Class::Tracked || self.kind == Kind::Tracked;
                let class = match tracked {
                    true => class::held(Class::Tracked, declared),
                    false => declared,
                };
                // A binding written `0` whose value may not end, or writes a
                // cell, runs, and a value used once that it returns has no
                // binder to go to: it is dropped (`lang.md` 2.5, 2.7).
                if class == Class::Zero
                    && (typing::may_not_end(self.kernel, data.value)
                        || typing::writes(self.kernel, &scope.typing, data.value)?)
                    && matches!(
                        class::class_of(self.kernel, &scope.typing, &ty)?.counted(),
                        Class::One | Class::Tracked
                    )
                {
                    return Err(self.refuse(at, Why::Marks));
                }
                // The value runs once and is counted once, unless it flows
                // into the binder as it is (`lang.md` 2.7); one that may not
                // end runs where it is written, whatever the class of the
                // binding (2.8), and so does a call that is no term (rule 6
                // of 1.3).
                let in_code = self.kernel.code_bindings.contains(&id);
                let runs = typing::binding_scale_in(
                    self.kernel,
                    &scope.typing,
                    tracked,
                    Some(in_code),
                    data.written,
                    &ty,
                    data.value,
                )?;
                let value = eval(self.kernel, scope.typing.env(), data.value)?;
                let lvl = scope.depth();
                let inner = scope.push(ty.clone(), Some(value), Bound::Value(class));
                let mut body = self.count(&inner, data.body, scale)?;
                // An owned binding that nothing uses is refused at the
                // binding (`lang.md` 1.2).
                let limit = self.limit_of(&inner, lvl, class)?;
                self.check_binder(&mut body, lvl, limit, at)?;
                let value = self.count(scope, data.value, times(scale, runs))?;
                Ok(value.then(body))
            }
            Term::Tuple(ty, fields) => {
                let tuple_ty = whnf_term(self.kernel, scope.typing.env(), ty)?;
                let ValueKind::TupleTy(telescope, _) = tuple_ty.kind() else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let fields = store.terms(fields);
                // Each field is counted at the class it is held at where the
                // tuple is built (`lang.md` 2.4).
                let built = Holder::Built(Self::built_at(scale));
                let classes = self.telescope_classes(scope, telescope, fields, built, at)?;
                let mut flow = Flow::empty();
                for (&field, &class) in fields.iter().zip(&classes) {
                    flow = flow.then(self.count(scope, field, times(scale, class))?);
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
        }
    }

    /// The classes of the binders of a telescope at the values given for
    /// them, each binder's type with the values before it: the class each
    /// argument is held at, at this instance (`lang.md` 1.3, rule 2), by
    /// what holds the binders.
    fn telescope_classes(
        &mut self,
        scope: &Scope,
        telescope: &Telescope,
        args: &[TermId],
        holder: Holder,
        at: Origin,
    ) -> Result<Vec<Class>, Refusal> {
        let list = binders(self.kernel, telescope, at)?;
        if list.len() != args.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut values = Vec::with_capacity(args.len());
        let mut classes = Vec::with_capacity(args.len());
        for (binder, &arg) in list.iter().zip(args) {
            let ty = binder_type(self.kernel, telescope, binder, &values)?;
            // A key is erased at the call, but its value is used where the
            // callee uses the key at runtime, so its argument counts at the
            // class of its type: a value form, or a `const` whose term counts
            // `0` (`lang.md` 2.15).
            classes.push(self.held_by(&scope.typing, holder, binder, &ty)?);
            values.push(eval(self.kernel, scope.typing.env(), arg)?);
        }
        Ok(classes)
    }

    /// The class a binder of type `ty` is held at by what holds it
    /// (`lang.md` 1.2, 2.4).
    fn held_by(
        &mut self,
        cx: &Context,
        holder: Holder,
        binder: &Binder,
        ty: &Value,
    ) -> Result<Class, Refusal> {
        match holder {
            Holder::Function(Kind::Runs) => self.counting(cx, binder, ty),
            Holder::Function(Kind::Tracked) => {
                Ok(class::held(Class::Tracked, self.counting(cx, binder, ty)?))
            }
            Holder::Function(Kind::Erased) => Ok(Class::Zero),
            Holder::Built(whole) => class::field_held(self.kernel, cx, whole, binder.written, ty),
        }
    }

    /// A call: the head at the scale, and each argument at the scale times
    /// the class of its binder at this call. The parameters of a constructor
    /// are types and are not counted; a loop's first values go to its state.
    fn count_app(
        &mut self,
        scope: &Scope,
        fun: TermId,
        args: Range<TermId>,
        scale: Class,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let args = store.terms(args).to_vec();
        let classes = match store.term(fun) {
            Some(Term::Fix(id))
                if store.fix_data(id).map(|data| data.kind) == Some(FixKind::Loop) =>
            {
                let fix_at = self.origin(fun);
                return self.count_loop(scope, id, &args, scale, fix_at);
            }
            Some(Term::TypeCon(_) | Term::Decided(_)) => return Ok(Flow::empty()),
            Some(Term::Ctor(ctor)) => self.ctor_classes(scope, ctor, &args, scale, at)?,
            _ => {
                let (telescope, kind) = self.head_function(scope, fun, at)?;
                self.telescope_classes(scope, &telescope, &args, Holder::Function(kind), at)?
            }
        };
        if classes.len() != args.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut flow = match store.term(fun) {
            Some(Term::Global(id)) => {
                let fun_at = self.origin(fun);
                self.mention(id, Mention::Call, fun_at)?;
                Flow::empty()
            }
            _ => self.count(scope, fun, scale)?,
        };
        for (&arg, &class) in args.iter().zip(&classes) {
            flow = flow.then(self.count(scope, arg, times(scale, class))?);
        }
        Ok(flow)
    }

    /// The classes a constructor takes its arguments at: its type's
    /// parameters erased, then its fields, each at its type under the
    /// parameters and the fields before it, at the class it is held at where
    /// the value is built (`lang.md` 2.4).
    fn ctor_classes(
        &mut self,
        scope: &Scope,
        ctor: CtorId,
        args: &[TermId],
        scale: Class,
        at: Origin,
    ) -> Result<Vec<Class>, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let found = signature.ctor(ctor).and_then(|decl| {
            let owner = signature.type_con(decl.type_con)?;
            let params = store.telescope(owner.params)?.len();
            let fields = store.telescope(decl.fields)?.to_vec();
            Some((params, fields))
        });
        let Some((params, fields)) = found else {
            return Err(self.refuse(at, Why::Malformed));
        };
        if args.len() != params + fields.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut classes = vec![Class::Zero; params];
        let mut values = Vec::with_capacity(args.len());
        for &arg in args.iter().take(params) {
            values.push(eval(self.kernel, scope.typing.env(), arg)?);
        }
        for (binder, &arg) in fields.iter().zip(args.iter().skip(params)) {
            let ty = eval(self.kernel, &Env::new().extend(&values), binder.ty)?;
            let built = Holder::Built(Self::built_at(scale));
            classes.push(self.held_by(&scope.typing, built, binder, &ty)?);
            values.push(eval(self.kernel, scope.typing.env(), arg)?);
        }
        Ok(classes)
    }

    /// The binders a head takes its arguments with, and the kind it holds
    /// them as, read off its function type, or off the telescope of a lambda
    /// or a local function written there, which runs where it is called.
    /// While the signature says that only tokens act, a `0 function` still
    /// takes each argument at the class of its binder, as one that runs
    /// does.
    fn head_function(
        &mut self,
        scope: &Scope,
        fun: TermId,
        at: Origin,
    ) -> Result<(Telescope, Kind), Refusal> {
        let store = self.kernel.store;
        let env = scope.typing.env().clone();
        match store.term(fun) {
            Some(Term::Lam(telescope, _)) => {
                return Ok((Telescope::of_term(env, telescope), Kind::Runs));
            }
            Some(Term::Fix(id)) => {
                if let Some(data) = store.fix_data(id) {
                    return Ok((Telescope::of_term(env, data.telescope), Kind::Runs));
                }
            }
            _ => {}
        }
        let ty = self.type_of(scope, fun)?;
        let ty = whnf(self.kernel, &ty)?;
        // A tracked function is written so. Whether any other is erased is
        // read off its whole type, and only once an erased function holds
        // every binder at `0`.
        let kind = match ty.kind() {
            ValueKind::Pi(_, _, PiClass::Tracked) => Kind::Tracked,
            _ if self.kernel.signature.resources_act() => {
                class::kind_of_function(self.kernel, &scope.typing, &ty)?.unwrap_or(Kind::Runs)
            }
            _ => Kind::Runs,
        };
        match ty.kind() {
            ValueKind::Pi(telescope, _, _) => Ok((telescope.clone(), kind)),
            _ => Err(self.refuse(at, Why::Malformed)),
        }
    }

    /// Goes under the binders of a telescope of the walk's own scope, each a
    /// local held at the class of its type there, as the function being
    /// counted holds it.
    fn open_state(
        &mut self,
        scope: &Scope,
        telescope: TelescopeId,
        at: Origin,
    ) -> Result<(Scope, Vec<Class>), Refusal> {
        let Some(list) = self.kernel.store.telescope(telescope) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let mut inner = scope.clone();
        let mut classes = Vec::with_capacity(list.len());
        for binder in list {
            let ty = eval(self.kernel, inner.typing.env(), binder.ty)?;
            let declared = self.counting(&inner.typing, binder, &ty)?;
            let class = self.holds(declared);
            classes.push(class);
            inner = inner.push(ty, None, Bound::Value(class));
            // A key is no runtime variable, whatever its class (`lang.md`
            // 2.15).
            if binder.key {
                let lvl = Lvl(inner.depth().0.saturating_sub(1));
                inner.typing = inner.typing.with_closedness(lvl, Closedness::Key);
            }
        }
        Ok((inner, classes))
    }

    /// A function, or a local function that may call itself: its body is
    /// counted apart, once for one call, with its binders at their classes.
    /// It mentions at runtime no variable of class `1` or `*` bound outside
    /// it (`Why::Capture`): a function value is a code address and nothing
    /// stands behind it (`lang.md` 2.5). Seen from outside, what is left is
    /// the self names it calls, used once for each time the function value
    /// is, and any number of times when it calls itself.
    fn count_function(
        &mut self,
        scope: &Scope,
        telescope: TelescopeId,
        fix: Option<FixId>,
        body: TermId,
        scale: Class,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let base = scope.depth();
        let (mut inner, classes) = self.open_state(scope, telescope, at)?;
        let itself = match fix {
            Some(id) => {
                let ty = self.fix_type(scope, id, at)?;
                let lvl = inner.depth();
                inner = inner.push(ty, None, Bound::Function);
                Some(lvl)
            }
            None => None,
        };
        let mut flow = self.count(&inner, body, self.body_scale())?;
        let mut recursive = false;
        if let Some(lvl) = itself {
            let (returns, never) = flow.take(lvl);
            recursive = returns.as_ref().is_some_and(used) || never.as_ref().is_some_and(used);
        }
        self.check_binders(&mut flow, &inner, base, &classes, at)?;
        self.check_captures(scope, &flow)?;
        let mut flow = flow.captured();
        if recursive {
            flow = flow.times(Class::Many);
        }
        Ok(flow.times(scale))
    }

    /// Refuses the first runtime use, in a function's body, of a variable of
    /// class `1` or `*` bound outside the function. A variable of class `0`
    /// is not captured: a runtime use of it is refused at its binder.
    fn check_captures(&mut self, scope: &Scope, flow: &Flow) -> Result<(), Refusal> {
        for (lvl, tree) in flow.used() {
            let captured = match scope.bound(*lvl) {
                Some(Bound::Value(class)) => class != Class::Zero,
                Some(Bound::Loop | Bound::Function) => false,
                None => true,
            };
            if captured && let Some(place) = first_use(tree) {
                return Err(self.refuse(place, Why::Capture));
            }
        }
        Ok(())
    }

    /// A loop run where it is written (`lang.md` 2.14). Its body is counted
    /// once, with the state at the classes of its types; a call of its name
    /// passes each argument at the class of the state it goes to, and each
    /// first value is counted the same way. The body runs any number of
    /// times, so what it takes from outside is used any number of times.
    fn count_loop(
        &mut self,
        scope: &Scope,
        id: FixId,
        firsts: &[TermId],
        scale: Class,
        at: Origin,
    ) -> Result<Flow, Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let base = scope.depth();
        let (mut inner, classes) = self.open_state(scope, data.telescope, at)?;
        if classes.len() != firsts.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let ty = self.fix_type(scope, id, at)?;
        let itself = inner.depth();
        inner = inner.push(ty, None, Bound::Loop);
        let mut flow = self.count(&inner, data.body, self.body_scale())?;
        flow.take(itself);
        self.check_binders(&mut flow, &inner, base, &classes, at)?;
        let mut out = flow.captured().times(Class::Many).times(scale);
        let state = Telescope::of_term(scope.typing.env().clone(), data.telescope);
        let holder = Holder::Function(self.kind);
        let first_classes = self.telescope_classes(scope, &state, firsts, holder, at)?;
        for (&first, &class) in firsts.iter().zip(&first_classes) {
            out = out.then(self.count(scope, first, times(scale, class))?);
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
            PiClass::Computed,
        )))
    }

    /// A `match`. Taking the scrutinee apart is one use of it, in each
    /// branch, and each field comes into scope at the class it is held at in
    /// a value held as the scrutinee is, by the class of its type at this
    /// instance (`lang.md` 2.4, 2.6). A catch-all takes nothing apart. In a
    /// function that runs, a scrutinee that is not in the program, erased or
    /// held `tracked`, may be matched only under rule 5 of `lang.md` 1.3: an
    /// erased one is then looked at with no use, and one held `tracked` is
    /// used once. A tracked function admits any `match`.
    fn count_match(
        &mut self,
        scope: &Scope,
        id: MatchId,
        scale: Class,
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
        let whole = match &root {
            Root::Path(lvl, path) => self.path_class(scope, *lvl, path, scrutinee_at)?,
            Root::Global(global) => {
                self.mention(*global, Mention::Value, scrutinee_at)?;
                Class::Many
            }
            // A value made on the spot is owned by the match alone.
            Root::Other => {
                before = self.count(scope, data.scrutinee, scale)?;
                Class::One
            }
        };
        let ty = self.type_of(scope, data.scrutinee)?;
        let ty = whnf(self.kernel, &ty)?;
        // A token made on the spot is held `tracked`, and so is what is made
        // where nothing is in the program.
        let whole = match root {
            Root::Other => {
                let class = class::class_of(self.kernel, &scope.typing, &ty)?.counted();
                if class == Class::Tracked || scale == Class::Tracked {
                    Class::Tracked
                } else {
                    whole
                }
            }
            _ => whole,
        };
        let branches = store.branches(data.branches).to_vec();

        // The fields of each constructor that fits, opened at this instance.
        // A constructor with no branch of its own fits only through the
        // catch-all.
        let mut fitting: Vec<(Option<CtorId>, Scope, Vec<Class>)> = Vec::new();
        match ty.kind() {
            ValueKind::TypeCon(type_con, args) => {
                let Some(decl) = signature.type_con(*type_con) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let count = store.telescope_len(decl.params) as usize;
                let params: Vec<Value> = args.iter().take(count).cloned().collect();
                for &ctor in &decl.ctors {
                    let has_branch = branches.iter().any(|branch| branch.ctor == Some(ctor));
                    let fits =
                        has_branch || (data.default.is_some() && self.fits(scope, &ty, ctor)?);
                    if fits {
                        let Some(fields) = signature.ctor(ctor).map(|decl| decl.fields) else {
                            return Err(self.refuse(at, Why::Malformed));
                        };
                        let telescope = Telescope::of_term(Env::new().extend(&params), fields);
                        let (inner, classes) = self.open_fields(scope, &telescope, whole)?;
                        fitting.push((Some(ctor), inner, classes));
                    }
                }
            }
            ValueKind::TupleTy(telescope, _) => {
                let (inner, classes) = self.open_fields(scope, telescope, whole)?;
                fitting.push((None, inner, classes));
            }
            _ => return Err(self.refuse(at, Why::Malformed)),
        }
        let subsingleton = match fitting.as_slice() {
            [] => true,
            [(_, _, classes)] => classes.iter().all(|&class| class == Class::Zero),
            _ => false,
        };

        // Rule 5 of `lang.md` 1.3: a value that is not in the program is
        // looked at only when there is nothing to look at, and a value of a
        // type with no size has no tag to tell two constructors apart. A
        // tracked function runs nothing, and admits any `match`.
        let allowed = match whole {
            _ if self.kind == Kind::Tracked => true,
            Class::Zero => subsingleton || (fitting.len() <= 1 && self.no_size_in(scope, &ty)?),
            Class::Tracked => fitting.len() <= 1,
            Class::One | Class::Many => fitting.len() <= 1 || !self.no_size_in(scope, &ty)?,
        };
        if !allowed {
            return Err(self.refuse(at, Why::ErasedMatch));
        }
        // Taking a value apart consumes it (`lang.md` 2.6), even when no field
        // of it runs: only an erased value is looked at with no use.
        let takes_apart = whole != Class::Zero;

        let mut arms = Vec::with_capacity(branches.len() + 1);
        for branch in &branches {
            let opened = fitting
                .iter()
                .find(|(ctor, _, _)| *ctor == branch.ctor)
                .map(|(_, inner, classes)| (inner.clone(), classes.clone()));
            let Some((inner, mut classes)) = opened else {
                return Err(self.refuse(at, Why::Malformed));
            };
            let base = scope.depth();
            let inner = self.open_hypotheses(&inner, branch.hypotheses, &mut classes)?;
            let mut flow = self.count(&inner, branch.body, scale)?;
            self.check_binders(&mut flow, &inner, base, &classes, at)?;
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

    /// The fields of a constructor or a tuple, opened after the scope as a
    /// branch binds them: each at the class it is held at in a value held at
    /// `whole`, by the class of its type at this instance (`lang.md` 2.4).
    fn open_fields(
        &mut self,
        scope: &Scope,
        telescope: &Telescope,
        whole: Class,
    ) -> Result<(Scope, Vec<Class>), Refusal> {
        let list = binders(self.kernel, telescope, Origin::CHECKER)?;
        let mut inner = scope.clone();
        let mut vars = Vec::with_capacity(list.len());
        let mut classes = Vec::with_capacity(list.len());
        for binder in &list {
            let ty = binder_type(self.kernel, telescope, binder, &vars)?;
            let class = class::field_held(self.kernel, &inner.typing, whole, binder.written, &ty)?;
            classes.push(class);
            vars.push(Value::var(inner.depth()));
            inner = inner.push(ty, None, Bound::Value(class));
        }
        Ok((inner, classes))
    }

    /// The hypotheses of a branch, opened after its fields: erased binders,
    /// each counted at `0` (`lang.md` 2.6). Their classes join `classes`.
    fn open_hypotheses(
        &mut self,
        scope: &Scope,
        hypotheses: TelescopeId,
        classes: &mut Vec<Class>,
    ) -> Result<Scope, Refusal> {
        let Some(list) = self.kernel.store.telescope(hypotheses) else {
            return Err(self.refuse(Origin::CHECKER, Why::Malformed));
        };
        let mut inner = scope.clone();
        for binder in list {
            let ty = eval(self.kernel, inner.typing.env(), binder.ty)?;
            classes.push(Class::Zero);
            inner = inner.push(ty, None, Bound::Value(Class::Zero));
        }
        Ok(inner)
    }

    /// Whether a constructor with no branch of its own fits the scrutinee's
    /// type, and so is one the catch-all stands for.
    fn fits(&mut self, scope: &Scope, ty: &Value, ctor: CtorId) -> Result<bool, Refusal> {
        Ok(
            match matching::fits(self.kernel, &scope.typing, ty, ctor)? {
                Fit::Fits(_) => true,
                Fit::NoFit => false,
            },
        )
    }

    /// Checks the binders bound from the level `base` on, each of the class
    /// in `classes`, against their uses, innermost first, and takes them out
    /// of the counts. `place` is where a binder that is never used stands.
    fn check_binders(
        &mut self,
        flow: &mut Flow,
        scope: &Scope,
        base: Lvl,
        classes: &[Class],
        place: Origin,
    ) -> Result<(), Refusal> {
        for (number, class) in classes.iter().enumerate().rev() {
            let offset = u32::try_from(number).unwrap_or(u32::MAX);
            let lvl = Lvl(base.0.saturating_add(offset));
            let limit = self.limit_of(scope, lvl, *class)?;
            self.check_binder(flow, lvl, limit, place)?;
        }
        Ok(())
    }

    /// What the uses of the binder at `lvl` must add up to: as its class
    /// says, and at most once for a writer, which lends its cell back when it
    /// ends and so may die unused (`lang.md` 4.6).
    fn limit_of(&mut self, scope: &Scope, lvl: Lvl, class: Class) -> Result<Limit, Refusal> {
        if class != Class::One {
            return Ok(Limit::of(class));
        }
        let Some(local) = scope.typing.at_level(lvl) else {
            return Ok(Limit::of(class));
        };
        let ty = whnf(self.kernel, &local.ty.clone())?;
        Ok(if matches!(ty.kind(), ValueKind::Mut(..)) {
            Limit::AtMostOne
        } else {
            Limit::of(class)
        })
    }

    /// Checks one binder against its uses (`lang.md` 1.1) and takes it out
    /// of the counts.
    fn check_binder(
        &mut self,
        flow: &mut Flow,
        lvl: Lvl,
        limit: Limit,
        place: Origin,
    ) -> Result<(), Refusal> {
        let (returns, never) = flow.take(lvl);
        let blame = returns
            .as_ref()
            .and_then(|tree| misfit(tree, limit, true))
            .or_else(|| never.as_ref().and_then(|tree| misfit(tree, limit, false)));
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

    /// The variable that heads a place, when a local does: the cell of a
    /// local, or a cell reached from one.
    fn head(&self, scope: &Scope, cell: PlaceId) -> Option<Lvl> {
        match self.kernel.store.place(cell)? {
            Place::Cell(ix) => scope.level(ix),
            Place::Val(inner) | Place::Proj(inner, ..) | Place::Index(inner, _) => {
                self.head(scope, inner)
            }
            Place::Abstract(_) | Place::Term(_) | Place::Static => None,
        }
    }

    /// The variable and the fields of a place that is a path of a local
    /// with no twin: a variable under projections, whose cell holds no
    /// array. A place with a `.deref` or an index step, or of an array,
    /// is `None`: its content has a twin.
    fn local_path(
        &mut self,
        scope: &Scope,
        cell: PlaceId,
        at: Origin,
    ) -> Result<Option<(Lvl, Vec<u32>)>, Refusal> {
        let store = self.kernel.store;
        let mut fields = Vec::new();
        let mut current = cell;
        let lvl = loop {
            match store.place(current) {
                Some(Place::Proj(inner, field, _)) => {
                    fields.push(field);
                    current = inner;
                }
                Some(Place::Cell(ix)) => match scope.level(ix) {
                    Some(lvl) => break lvl,
                    None => return Err(self.refuse(at, Why::Malformed)),
                },
                _ => return Ok(None),
            }
        };
        fields.reverse();
        let Held::Cell(ty) = cells::check_place(self.kernel, &scope.typing, cell, at)? else {
            return Ok(None);
        };
        let ty = whnf(self.kernel, &ty)?;
        if matches!(ty.kind(), ValueKind::Array(..)) {
            return Ok(None);
        }
        Ok(Some((lvl, fields)))
    }

    /// The uses of a runtime mention of a cell: the variable that heads it
    /// is named and not used up.
    fn name_cell(&self, scope: &Scope, cell: PlaceId, at: Origin) -> Flow {
        match self.head(scope, cell) {
            Some(lvl) => {
                let mut counts = Counts::new();
                counts.insert(lvl, Tree::Leaf(Uses::mention(at)));
                Flow::of(counts)
            }
            None => Flow::empty(),
        }
    }

    /// True when a place mentions one of the `count` variables past the first
    /// `depth`, in its head or in an index.
    fn place_mentions(&mut self, cell: PlaceId, count: u32, depth: u32) -> Result<bool, Refusal> {
        let Some(node) = self.kernel.store.place(cell) else {
            return Ok(true);
        };
        enter(self.kernel, Origin::CHECKER)?;
        let found = match node {
            Place::Cell(ix) | Place::Abstract(ix) => ix.0 >= depth && ix.0 - depth < count,
            Place::Val(inner) | Place::Proj(inner, ..) => {
                self.place_mentions(inner, count, depth)?
            }
            Place::Index(inner, index) => {
                self.place_mentions(inner, count, depth)? || self.mentions(index, count, depth)?
            }
            Place::Term(term) => self.mentions(term, count, depth)?,
            Place::Static => false,
        };
        leave(self.kernel);
        Ok(found)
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

    /// The class the path `lvl.path` is held at: each field as it is held in
    /// a value held as the one before it is (`lang.md` 2.4).
    fn path_class(
        &mut self,
        scope: &Scope,
        lvl: Lvl,
        path: &[u32],
        at: Origin,
    ) -> Result<Class, Refusal> {
        let Some(bound) = scope.bound(lvl) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let mut class = bound.class();
        let shapes = self.shapes(scope, lvl, path, at)?;
        for (field, shape) in path.iter().zip(&shapes) {
            match shape.iter().find(|(number, _)| number == field) {
                Some(&(_, held)) => class = held,
                None => return Err(self.refuse(at, Why::Malformed)),
            }
        }
        Ok(class)
    }

    /// The fields at each step of the path `lvl.path`, the root's first, each
    /// with the class it is held at.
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
        let mut whole = scope.bound(lvl).map_or(Class::One, Bound::class);
        let mut node = self.node(&ty, value)?;
        let mut shapes = Vec::with_capacity(path.len());
        for (step, &field) in path.iter().enumerate() {
            let Some(shape) = self.shape(scope, &node, whole, at)? else {
                return Err(self.refuse(at, Why::Malformed));
            };
            if let Some(&(_, held)) = shape.iter().find(|(number, _)| *number == field) {
                whole = held;
            }
            shapes.push(shape);
            if step + 1 < path.len() {
                node = self.child(&node, field, at)?;
            }
        }
        Ok(shapes)
    }

    /// The node of a value of type `ty`: a record in memory when `ty` is the
    /// address of one (`lang.md` 2.10).
    fn node(&mut self, ty: &Value, value: Value) -> Result<Node, Refusal> {
        let builtins = *self.kernel.signature.builtins();
        let ty = whnf(self.kernel, ty)?;
        if let ValueKind::Global(head, spine) = ty.kind()
            && Some(*head) == builtins.ptr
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

    /// The fields a path can reach from `node`, which is held at `whole`,
    /// each with the class it is held at. Of a value those are its fields,
    /// each by the class of its type under the fields before it (`lang.md`
    /// 2.4). In memory they are the fields with a cell: not erased, of a type
    /// that mentions no earlier field and has a size (`lang.md` 2.10, 3.3).
    /// `None` when the node is no record.
    fn shape(
        &mut self,
        scope: &Scope,
        node: &Node,
        whole: Class,
        at: Origin,
    ) -> Result<Option<Shape>, Refusal> {
        match node {
            Node::Value { ty, value } => {
                let Some((fields, env)) = self.fields_of(ty, at)? else {
                    return Ok(None);
                };
                let mut shape = Vec::with_capacity(fields.len());
                let mut earlier = Vec::with_capacity(fields.len());
                for (binder, number) in fields.iter().zip(0u32..) {
                    let field_ty = eval(self.kernel, &env.extend(&earlier), binder.ty)?;
                    // A value in the program holds each field at the class of
                    // its type, whatever the class of the variable itself.
                    let whole = match whole {
                        Class::Many => Class::One,
                        whole => whole,
                    };
                    let held = class::field_held(
                        self.kernel,
                        &scope.typing,
                        whole,
                        binder.written,
                        &field_ty,
                    )?;
                    shape.push((number, held));
                    earlier.push(eval::project(self.kernel, value, number, at)?);
                }
                Ok(Some(shape))
            }
            Node::Memory { record } => {
                let Some((fields, env)) = self.fields_of(record, at)? else {
                    return Ok(None);
                };
                let mut shape = Vec::new();
                for (binder, number) in fields.iter().zip(0u32..) {
                    if self.mentions(binder.ty, number, 0)? {
                        continue;
                    }
                    let ty = self.field_in_memory(&env, binder, number)?;
                    let class = self.counting(&scope.typing, binder, &ty)?;
                    if class != Class::Zero && !size::no_size(self.kernel, &scope.typing, &ty, &[])?
                    {
                        shape.push((number, class));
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
            Term::Form(_) => match store.flat_parts(node) {
                Some(parts) => self.any(&parts, count, depth)?,
                None => true,
            },
            Term::Array(elem, len) => {
                self.mentions(elem, count, depth)? || self.mentions(len, count, depth)?
            }
            Term::Ref(ty, cell) | Term::Mut(ty, cell) => {
                self.mentions(ty, count, depth)? || self.place_mentions(cell, count, depth)?
            }
            Term::Lend(_, cell) | Term::Read(cell) | Term::Val(cell) | Term::Place(cell) => {
                self.place_mentions(cell, count, depth)?
            }
            Term::Write(cell, value) => {
                self.place_mentions(cell, count, depth)? || self.mentions(value, count, depth)?
            }
            Term::List(elem, items) => {
                let mut found = self.mentions(elem, count, depth)?;
                for &item in store.terms(items) {
                    found = found || self.mentions(item, count, depth)?;
                }
                found
            }
            Term::Repeat(elem, item, times) => {
                self.mentions(elem, count, depth)?
                    || self.mentions(item, count, depth)?
                    || self.mentions(times, count, depth)?
            }
            Term::Const(written, form) => {
                self.mentions(written, count, depth)? || self.mentions(form, count, depth)?
            }
            Term::Var(ix) => ix.0 >= depth && ix.0 - depth < count,
            Term::Global(_)
            | Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(..)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Integer(..)
            | Term::Str(_)
            // The goal and the hypotheses of a decided hole are closed.
            | Term::Decided(_) => false,
            Term::Pi(id, body, _) | Term::Lam(id, body) => match self.telescope_mentions(id, count, depth)? {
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
                        // The hypotheses stand after the fields, and the
                        // body after them (`lang.md` 2.6).
                        found = match bound {
                            None => true,
                            Some(bound) => match self.telescope_mentions(
                                branch.hypotheses,
                                count,
                                deeper(bound),
                            )? {
                                None => true,
                                Some(len) => self.mentions(
                                    branch.body,
                                    count,
                                    deeper(bound).saturating_add(len),
                                )?,
                            },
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
                let ValueKind::Pi(_, closure, _) = fun_ty.kind() else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let mut values = Vec::with_capacity(args.len() as usize);
                for &arg in store.terms(args) {
                    values.push(eval(self.kernel, &env, arg)?);
                }
                open(self.kernel, closure, &values, at)
            }
            // Typing checked that the value form has the type of the term,
            // and reading it runs nothing again.
            Term::Const(_, form) => self.type_of(scope, form),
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
                let inner = scope.push(ty, Some(value), Bound::Value(Class::Many));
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
    const CLASSES: [Class; 4] = [Class::Zero, Class::One, Class::Many, Class::Tracked];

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
        // Row by row, the `x` table of `lang.md` 1.1, the count on the left.
        // A position that is tracked counts as one that runs.
        let table = [
            [Zero, Zero, Zero, Zero],
            [Zero, One, Many, One],
            [Zero, Many, Many, Many],
        ];
        for (count, row) in ALL.iter().zip(table) {
            for (class, product) in CLASSES.iter().zip(row) {
                assert_eq!(count.times(*class), product, "{count:?} x {class:?}");
            }
        }
    }

    #[test]
    fn a_count_fits_a_class_as_the_rules_say() {
        assert!(Count::Zero.fits(Limit::of(Class::Zero)));
        assert!(!Count::One.fits(Limit::of(Class::Zero)));
        // A variable held `1` or `tracked` reaches exactly 1.
        for class in [Class::One, Class::Tracked] {
            assert!(Count::One.fits(Limit::of(class)));
            assert!(!Count::Zero.fits(Limit::of(class)));
            assert!(!Count::Many.fits(Limit::of(class)));
        }
        for count in ALL {
            assert!(count.fits(Limit::of(Class::Many)));
        }
    }

    #[test]
    fn a_writer_is_used_once_or_not_at_all() {
        assert!(Count::Zero.fits(Limit::AtMostOne));
        assert!(Count::One.fits(Limit::AtMostOne));
        assert!(!Count::Many.fits(Limit::AtMostOne));
        let unused = Tree::Leaf(Uses::none(Origin(4)));
        assert_eq!(misfit(&unused, Limit::AtMostOne, true), None);
        assert_eq!(misfit(&unused, Limit::One, true), Some(Origin(4)));
        let twice =
            Tree::Leaf(Uses::once(Count::One, Origin(2)).add(Uses::once(Count::One, Origin(6))));
        assert_eq!(misfit(&twice, Limit::AtMostOne, true), Some(Origin(6)));
        // A field of a writer is written at most once too.
        assert_eq!(Limit::AtMostOne.times(Class::One), Limit::AtMostOne);
        assert_eq!(Limit::AtMostOne.times(Class::Tracked), Limit::AtMostOne);
        assert_eq!(Limit::AtMostOne.times(Class::Many), Limit::Many);
        assert_eq!(Limit::AtMostOne.times(Class::Zero), Limit::Zero);
    }

    #[test]
    fn classes_multiply_like_counts() {
        assert_eq!(times(Class::One, Class::Many), Class::Many);
        assert_eq!(times(Class::Many, Class::Zero), Class::Zero);
        assert_eq!(times(Class::One, Class::One), Class::One);
    }

    /// The scale of a position inside another, the outer one on the left and
    /// the class the binder is held at across: `0`, `1`, `*`, `tracked`.
    #[test]
    fn a_position_inside_a_tracked_one_is_tracked_or_erased() {
        use Class::{Many, One, Tracked, Zero};
        let table = [
            (Zero, [Zero, Zero, Zero, Zero]),
            (One, [Zero, One, Many, Tracked]),
            (Many, [Zero, Many, Many, Many]),
            (Tracked, [Zero, Tracked, Zero, Tracked]),
        ];
        for (outer, row) in table {
            for (held, scale) in [Zero, One, Many, Tracked].into_iter().zip(row) {
                assert_eq!(times(outer, held), scale, "{outer:?} x {held:?}");
            }
        }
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
        assert_eq!(misfit(&leaf, Limit::One, true), Some(Origin(9)));
        // On a path that never returns the unused value is excused.
        assert_eq!(misfit(&leaf, Limit::One, false), None);
        assert_eq!(misfit(&leaf, Limit::Many, true), None);
    }

    #[test]
    fn a_whole_use_of_a_record_uses_each_field_at_its_own_class() {
        let shape = vec![(0, Class::One), (1, Class::Zero), (2, Class::Many)];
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
        assert_eq!(misfit(&tree, Limit::One, true), Some(Origin(4)));
        assert_eq!(first_use(&tree), Some(Origin(4)));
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
        assert!(returns.is_some_and(|tree| misfit(&tree, Limit::One, true).is_none()));
        assert!(never.is_none());
        // A `match` with no branch never returns at all.
        let stops = Flow::join(Vec::new());
        assert!(stops.returns.is_none());
    }
}
