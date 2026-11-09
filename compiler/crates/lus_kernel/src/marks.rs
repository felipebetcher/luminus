//! The uses of every binder against the class of its type, and the erased
//! fragment (`lang.md` 1.1 to 1.3, 2.5, 2.10). The uses of each binder are
//! counted along every path and checked against the class it is held at,
//! read off its type at the instance where it is bound: a binder held `linear` or
//! `tracked` is used exactly once, a `ghost` binder never where a use is counted,
//! a `free` binder any number of times. What is written at the head of a
//! binder's type comes first: `ghost T` only mentions the value, `tracked T` owns
//! it out of the program, and `linear T` uses it once (`lang.md` 1.2). A class not
//! known counts as rule 2 of 1.3 says.
//!
//! One walk over the body of a global does it. A use of a variable or of a
//! path of it counts the scale of its position: the product of the classes of
//! the positions around it, where a position that runs or is tracked counts
//! 1, and an erased position is `ghost` and is not walked at all. The body of a
//! tracked function is counted as the body of one that runs is, with its
//! binders held as the fields of a value held `tracked` are (2.4), wherever
//! the function stands. Counts add along a path and are joined across the branches of a
//! `match`. A variable that holds a record is counted field by field
//! (`lang.md` 2.10): the use of a path lands on that field, and the use of
//! the whole lands on every field, times the field's own class.
//!
//! A branch of a `match` is counted with what it says the scrutinee is
//! (`lang.md` 2.6): a type that is a `match` on the scrutinee computes there.
//! A value that is a record only inside the branch has its paths counted in
//! the branch, and leaves it as one whole use or none (2.10).
//!
//! A path that ends in a `match` with no branch never returns (`lang.md`
//! 2.6). What such a path leaves unused is excused there, and only that: a
//! second use on the way, or a runtime use of an erased binder, is still
//! refused. So the walk keeps two sets of counts, the ones of the paths that
//! return and the ones of the paths that never do.

use lus_term::store::Terms;
use std::collections::BTreeMap;

use lus_term::check::{CheckCode, CheckError, Datum, Kind};
use lus_term::ids::{
    Class, CtorId, FixId, GlobalId, Ix, LetId, Lvl, Mark, MatchId, Name, Origin, TelescopeId,
    TermId,
};
use lus_term::term::{Binder, FixKind, Form, MatchData, PiClass, Range, Term};

use crate::class;
use crate::eval::{self, binder_type, binders, enter, eval, leave, whnf, whnf_term};
use crate::held::{self, Held};
use crate::matching::{self, BranchField};
use crate::size;
use crate::typing::{self, Closedness, Context, Local};
use crate::value::{Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, action, statics};

/// Checks the uses of every binder of the global `id` against the classes of
/// their types (`Why::Marks`, `Why::Capture`), and its entry in the table of
/// erased definitions (`Why::ErasedUse`, `Why::ErasedMatch`, `Why::Erased`).
///
/// # Cost
///
/// One walk of the body of `id`, as a tree: a term shared in the store is
/// counted once for each place it stands, since the walk keeps no table of seen
/// terms. At each node the uses are kept as a map from variable to a tree of
/// uses, and every sequence of terms (the statements of a block, the arguments
/// of a call) adds two such maps, and every `match` joins one per branch, so a
/// node costs the number of variables its parts use, and a block of `n`
/// statements that use `v` variables costs `n * v` in all. Each binder pushed
/// onto the scope clones the list of how the locals are bound, so a chain of
/// `d` nested bindings costs `d` squared there. The type of every binding is
/// evaluated, and so is the value of every binding and every argument of every
/// call: for `f(g(h(x)))` the innermost argument is evaluated once by each
/// enclosing call, so a chain of calls nested to depth `d` costs `d` squared.
/// Each term it passes asks [`class::counting`], which reads the type of a
/// binder with [`class::class_of`]. Every tracked function typing met in the
/// global is counted apart, and each node of the body is compared with the list
/// of them, so the walk costs the nodes times the number of tracked functions
/// of the global. The cache of values is cleared before and after.
///
/// # Invariants
///
/// Sets `kernel.global` to `id`. Never writes the store or the table of kinds:
/// it reads `kernel.info` as the earlier checks left it.
///
/// # Mirrors
///
/// `lus_core::check::usage::check_global`, the uses of every binder against
/// the class it is held at, `lang.md` 1.1 to 1.3, 2.5 and 2.10.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_marks<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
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
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Mirrors
    ///
    /// `lus_core::check::count::Count::add`, the sum of two uses one after
    /// the other, `lang.md` 1.1.
    ///
    /// # Called by
    ///
    /// [`Uses::add`].
    pub fn plus(self, other: Count) -> Count {
        match (self, other) {
            (Count::Zero, count) | (count, Count::Zero) => count,
            _ => Count::Many,
        }
    }

    /// The count of this use in a position of class `class`: the product of
    /// `lang.md` 1.1. A use in a position that is tracked counts as one in a
    /// position that runs.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Mirrors
    ///
    /// `lus_core::check::count::Count::times`, the product of `lang.md` 1.1.
    /// The core has a count for a path that never returns; the kernel keeps
    /// those paths in a second set of counts instead.
    ///
    /// # Called by
    ///
    /// [`Uses::times`], [`Count::at`].
    pub fn times(self, class: Class) -> Count {
        match (self, class) {
            (Count::Zero, _) | (_, Class::Zero) => Count::Zero,
            (count, Class::One | Class::Tracked) => count,
            (_, Class::Many) => Count::Many,
        }
    }

    /// True when a binder whose uses have the limit `limit` may be used this
    /// many times.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Mirrors
    ///
    /// `lus_core::check::count::Count::fits`, whether a binder takes the
    /// count, `lang.md` 1.1. The core also has the limit of at most one and the
    /// count of a path that never returns.
    ///
    /// # Called by
    ///
    /// Only the tests: [`misfit`] reads the limit of a leaf itself.
    pub fn fits(self, limit: Limit) -> bool {
        match limit {
            Limit::Zero => self == Count::Zero,
            Limit::One => self == Count::One,
            Limit::Many => true,
        }
    }

    /// The count of one use at the scale `scale`.
    fn at(scale: Class) -> Count {
        Count::One.times(scale)
    }
}

/// What the uses of a binder must add up to on a path that returns: none for
/// a `ghost` binder, exactly one for a binder held `linear` or `tracked`, any number
/// for a `free` one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Limit {
    /// Never used at runtime.
    Zero,
    /// Used exactly once.
    One,
    /// Used any number of times.
    Many,
}

impl Limit {
    /// The limit of a binder of class `class`.
    ///
    /// # Cost
    ///
    /// Constant time.
    ///
    /// # Mirrors
    ///
    /// `lus_core::check::count::Limit::from`, the limit of a binder of a
    /// class, `lang.md` 1.1. The core has a fourth limit, at most one, which
    /// the kernel does not have.
    ///
    /// # Called by
    ///
    /// [`Walk::count_term`], [`Walk::check_binders`].
    pub fn of(class: Class) -> Limit {
        match class {
            Class::Zero => Limit::Zero,
            Class::One | Class::Tracked => Limit::One,
            Class::Many => Limit::Many,
        }
    }

    /// The limit of a field held at `class` in a whole with this limit: the
    /// product of `lang.md` 1.1.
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
/// nothing is in the program: what a binder of class `free` is given there is
/// only mentioned, and the rest is tracked (2.4). Inside one counted `free`
/// every use is counted `free`.
///
/// # Cost
///
/// Constant time.
///
/// # Mirrors
///
/// `lus_core::check::count::class_times`, the product of two positions,
/// `lang.md` 1.1 and 2.4. The two disagree on a position held at the class of
/// many uses inside one that is tracked: this gives the erased class, the core
/// the class of many uses.
///
/// # Called by
///
/// [`Walk::count_term`], [`Walk::count_app`], [`Walk::count_loop`].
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

/// The earlier of two places that are in the source.
fn earlier(left: Origin, right: Origin) -> Origin {
    match (left.is_checker(), right.is_checker()) {
        (true, _) => right,
        (_, true) => left,
        _ if right.0 < left.0 => right,
        _ => left,
    }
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
    /// The first use among those the most counts, which a refusal of too
    /// many uses names beside the last.
    first_at: Origin,
}

impl Uses {
    /// No use, on a path that `at` stands for.
    fn none(at: Origin) -> Uses {
        Uses {
            least: Count::Zero,
            most: Count::Zero,
            unused_at: at,
            most_at: Origin::CHECKER,
            first_at: Origin::CHECKER,
        }
    }

    /// One use at `at`, counted `count` times.
    fn once(count: Count, at: Origin) -> Uses {
        Uses {
            least: count,
            most: count,
            unused_at: Origin::CHECKER,
            most_at: at,
            first_at: at,
        }
    }

    /// These uses and then those, on one path.
    fn add(self, other: Uses) -> Uses {
        let (most_at, first_at) = match (self.most, other.most) {
            (Count::Zero, _) => (other.most_at, other.first_at),
            (_, Count::Zero) => (self.most_at, self.first_at),
            // The second of two uses one after the other is the one too many.
            _ => (
                known(other.most_at, self.most_at),
                known(self.first_at, other.first_at),
            ),
        };
        Uses {
            least: self.least.plus(other.least),
            most: self.most.plus(other.most),
            unused_at: known(self.unused_at, other.unused_at),
            most_at,
            first_at,
        }
    }

    /// These uses in a position of class `class`.
    fn times(self, class: Class) -> Uses {
        Uses {
            least: self.least.times(class),
            most: self.most.times(class),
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
        let (most, most_at, first_at) = match self.most.cmp(&other.most) {
            std::cmp::Ordering::Less => (other.most, other.most_at, other.first_at),
            std::cmp::Ordering::Greater => (self.most, self.most_at, self.first_at),
            std::cmp::Ordering::Equal => (
                self.most,
                later(self.most_at, other.most_at),
                earlier(self.first_at, other.first_at),
            ),
        };
        Uses {
            least,
            most,
            unused_at,
            most_at,
            first_at,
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
    /// The field's name, as the type that made the child declares it: a
    /// type a branch refined may not read so where the binder is checked.
    name: Name,
    tree: Tree,
}

/// The fields of a record a path can reach, each with its class and its
/// name.
type Shape = Vec<(u32, Class, Name)>;

/// A leaf read as the fields of `like`: a use of the whole is a use of every
/// field, times the field's own class.
fn split(uses: Uses, like: &[Child]) -> Vec<Child> {
    like.iter()
        .map(|child| Child {
            field: child.field,
            class: child.class,
            name: child.name,
            tree: Tree::Leaf(uses.times(child.class)),
        })
        .collect()
}

/// Two trees of one variable put together leaf by leaf with `operation`.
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
                .map(|&(field, class, name)| Child {
                    field,
                    class,
                    name,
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

/// A leaf whose uses do not fit its limit: where it is blamed, the fields
/// down to it, and what it was used.
#[derive(Clone, Debug)]
struct Misfit {
    /// The use that made it too many, or the branch that left it unused.
    at: Origin,
    /// The fields from the binder down to the leaf, outermost first.
    path: Vec<u32>,
    /// How many times the leaf was used: `Zero` when it was left unused.
    count: Count,
    /// The first use: when there were too many, or, on a leaf one path left
    /// unused, the use on another path.
    first: Origin,
    /// Whether no path used the leaf at all.
    never: bool,
    /// The names of the fields of `path`, as the tree knows them.
    names: Vec<Name>,
    /// The class the last field of `path` is held at inside its record,
    /// when the path has a field.
    held: Option<Class>,
}

/// The first leaf whose uses do not fit its limit, which is the binder's
/// limit times the classes of the fields down to it. On a path that returns
/// a `linear` leaf must be used, and on one that never returns it may be left
/// unused (`lang.md` 2.6).
fn misfit(tree: &Tree, limit: Limit, returns: bool) -> Option<Misfit> {
    match tree {
        Tree::Leaf(uses) => {
            let too_many = match limit {
                Limit::Zero => uses.most != Count::Zero,
                Limit::One => uses.most == Count::Many,
                Limit::Many => false,
            };
            if too_many {
                return Some(Misfit {
                    at: uses.most_at,
                    path: Vec::new(),
                    count: uses.most,
                    first: uses.first_at,
                    never: false,
                    names: Vec::new(),
                    held: None,
                });
            }
            (returns && limit == Limit::One && uses.least == Count::Zero).then_some(Misfit {
                at: uses.unused_at,
                path: Vec::new(),
                count: Count::Zero,
                first: uses.first_at,
                never: uses.most == Count::Zero,
                names: Vec::new(),
                held: None,
            })
        }
        Tree::Node(children) => children.iter().find_map(|child| {
            let mut found = misfit(&child.tree, limit.times(child.class), returns)?;
            found.path.insert(0, child.field);
            found.names.insert(0, child.name);
            found.held.get_or_insert(child.class);
            Some(found)
        }),
    }
}

/// The place of the first use a leaf of the tree has, with the fields down
/// to that leaf, when it has one.
fn first_path(tree: &Tree) -> Option<(Origin, Vec<u32>)> {
    match tree {
        Tree::Leaf(uses) => (uses.most != Count::Zero).then(|| (uses.most_at, Vec::new())),
        Tree::Node(children) => children.iter().find_map(|child| {
            let (at, mut path) = first_path(&child.tree)?;
            path.insert(0, child.field);
            Some((at, path))
        }),
    }
}

/// What LUS4003 says of a value in the program of a type with no tag
/// (rule 5 of `lang.md` 1.3).
const NO_TAG: &str = "a value of a type with no size, or of a type whose indices leave one \
     constructor at each instance, has no tag to tell its constructors apart: runtime code \
     may take it apart only where one constructor fits its type";

/// What LUS4003 says of a value held `tracked` (rule 5 of `lang.md` 1.3).
const TRACKED_HAS_NO_TAG: &str = "a value held `tracked` has no tag to tell its constructors \
     apart: a function that runs may take it apart only where one constructor fits its type";

/// What LUS4004 calls the function that captures (`lang.md` 2.5).
const CAPTURED_BY: &str = "the function that captures it";

/// What LUS4004 says (`lang.md` 2.5 and 4.5).
const PASS_AS_STATE: &str = "a function value is a code address and holds nothing: pass it as \
     state, an argument the function takes and gives back";

/// The place of the first use a leaf of the tree has, when it has one.
fn first_use(tree: &Tree) -> Option<Origin> {
    match tree {
        Tree::Leaf(uses) => (uses.most != Count::Zero).then_some(uses.most_at),
        Tree::Node(children) => children.iter().find_map(|child| first_use(&child.tree)),
    }
}

/// True when some leaf of the tree is used on every path.
fn always_used(tree: &Tree) -> bool {
    match tree {
        Tree::Leaf(uses) => uses.least != Count::Zero,
        Tree::Node(children) => children.iter().any(|child| always_used(&child.tree)),
    }
}

/// True when some leaf of the tree is used.
fn used(tree: &Tree) -> bool {
    first_use(tree).is_some()
}

/// True when the node that `path` names, or a node above it, is used: a
/// use of a node is a use of every field under it.
fn used_at(tree: &Tree, path: &[u32]) -> bool {
    match (tree, path.split_first()) {
        (Tree::Leaf(uses), _) => uses.most != Count::Zero,
        (Tree::Node(_), None) => used(tree),
        (Tree::Node(children), Some((&first, rest))) => children
            .iter()
            .find(|child| child.field == first)
            .is_some_and(|child| used_at(&child.tree, rest)),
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

    /// What the term uses on a path that gets past it, which is what is
    /// spent where the term after it runs.
    fn spent(&self) -> Counts {
        self.returns.clone().unwrap_or_default()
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

    /// How the local is closed: what is held at `ghost`, and the name of a
    /// local function, are no runtime variables (`lang.md` 2.15).
    fn closedness(self) -> Closedness {
        match self {
            Bound::Value(Class::Zero) | Bound::Function => Closedness::Closed,
            Bound::Value(_) | Bound::Loop => Closedness::ByType,
        }
    }
}

/// The locals in scope for the walk: the context typing reads, and for each
/// level what it is bound as.
#[derive(Clone, Default)]
struct Scope {
    typing: Context,
    bound: Vec<Bound>,
    /// The name of each local as the source wrote it, and where it is bound,
    /// for what a refusal shows.
    names: Vec<(Name, Origin)>,
}

impl Scope {
    fn push(
        &self,
        name: (Name, Origin),
        ty: Value,
        definition: Option<Value>,
        bound: Bound,
    ) -> Scope {
        let mut list = self.bound.clone();
        list.push(bound);
        let mut names = self.names.clone();
        names.push(name);
        Scope {
            typing: self
                .typing
                .push_as(Local { ty, definition }, bound.closedness()),
            bound: list,
            names,
        }
    }

    fn name(&self, lvl: Lvl) -> Name {
        self.names
            .get(lvl.0 as usize)
            .map_or(Name(0), |(name, _)| *name)
    }

    /// Where the local at `lvl` is bound, or the checker's place when it is
    /// not known.
    fn place(&self, lvl: Lvl) -> Origin {
        self.names
            .get(lvl.0 as usize)
            .map_or(Origin::CHECKER, |(_, at)| *at)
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

/// A node of a path: a value whose fields are read by projection, with its
/// type in weak head normal form (`lang.md` 2.10).
struct Node {
    ty: Value,
    value: Value,
}

/// What holds the binders an argument list is given to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Holder {
    /// A function of that kind (`lang.md` 1.2): one that runs holds each
    /// binder at the class it is declared of, a tracked one as the fields of
    /// a value held `tracked` are, and an erased one at `ghost`.
    Function(Kind),
    /// A constructor or a tuple, whose value is built held at that class
    /// (`lang.md` 2.4).
    Built(Class),
}

/// Where a term stands against the value the body of its function ends in
/// (`lang.md` 1.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stands {
    /// Not where the body ends.
    Inside,
    /// Where the body ends, which is the result: it leaves the function.
    Result,
    /// Where the body ends, when the result is of class `ghost`: the value is
    /// erased, and the statements before it run.
    Erased,
}

struct Walk<'k, 'a, S: Terms> {
    kernel: &'k mut Kernel<'a, S>,
    /// The kind of the function whose body is being counted: one that runs,
    /// or a tracked one (`lang.md` 1.2). An erased one is not counted.
    kind: Kind,
    /// The tracked functions typing met in the global being checked. Each is
    /// counted apart, so the walk passes over it where it stands.
    tracked: Vec<(TermId, Context)>,
    /// The bindings at the start of `main` that put a token `main` holds in
    /// scope, each with the kind of the token, when the global being
    /// checked has some (`lang.md` 4.2).
    held: Vec<(LetId, Held)>,
    /// True inside the body of such a binding and outside any function
    /// written there: what `main` holds at its `}`, where the `Mask` of the
    /// first thread may be left (`lang.md` 4.2).
    leaves_root: bool,
    /// What the values bound before the term being counted used, on the
    /// path to it, outermost first. A `match` on an address reads what its
    /// access states, which holds only while no value before it took the
    /// access (`lang.md` 2.6).
    spent: Vec<Counts>,
}

/// What a value that has no use holds, where `main` may leave the `Mask`
/// of the first thread (`lang.md` 4.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Left {
    /// Nothing that has to be used.
    Nothing,
    /// A `Mask` of the first thread or an access to a cell of static
    /// memory, and nothing else that has to be used.
    Root,
    /// Something that has to be used.
    Owed,
}

/// How deep a record is read for the `Mask`s of the first thread it holds.
const LEFT_DEPTH: u32 = 32;

impl<'k, 'a, S: Terms> Walk<'k, 'a, S> {
    fn new(kernel: &'k mut Kernel<'a, S>) -> Self {
        Walk {
            kernel,
            kind: Kind::Runs,
            tracked: Vec::new(),
            held: Vec::new(),
            leaves_root: false,
            spent: Vec::new(),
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
    /// binders as the fields of a value held `tracked` are, one declared `free`
    /// at `ghost` and one declared `linear` or `tracked` at `tracked`.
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
    /// position, where nothing is counted; one that runs is counted at `free`;
    /// and a tracked one counts its tokens, and ends. A declaration has no
    /// body to count.
    fn global(&mut self, id: GlobalId) -> Result<(), Refusal> {
        let signature = self.kernel.signature;
        let info = self.kernel.info;
        let Some(decl) = signature.global(id).copied() else {
            return Err(self.refuse(Origin::CHECKER, Why::Malformed));
        };
        let Some(body) = decl.body() else {
            return Ok(());
        };
        let place = self.origin(body);
        let may_not_end = crate::listed_endless(info, id);
        let ty = eval(self.kernel, &Env::new(), decl.ty)?;
        // A definition written `ghost T` is a ghost constant: erased whatever the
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
        let table = crate::listed_kind(info, id);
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
                self.held = held::bindings_of_main(self.kernel, id)?;
                self.count(&Scope::default(), body, Class::Many)?;
                self.held = Vec::new();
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
            names: vec![(Name(0), Origin::CHECKER); cx.depth().0 as usize],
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
    /// calls erased is refused, and so is one written `ghost function`, which is
    /// erased whatever the table says (`lang.md` 1.2, 2.5). A declaration
    /// whose type is erased, a `ghost function` or a value of class `ghost`, has no
    /// code: it is mentioned in erased positions only (`lang.md` 1.2, 2.2).
    fn mention(&mut self, id: GlobalId, at: Origin) -> Result<(), Refusal> {
        let info = self.kernel.info;
        let Some(decl) = self.kernel.signature.global(id).copied() else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let ty = eval(self.kernel, &Env::new(), decl.ty)?;
        if decl.has_body() {
            let written_zero = matches!(
                whnf(self.kernel, &ty)?.kind(),
                ValueKind::Pi(_, _, PiClass::Zero)
            );
            if written_zero || crate::listed_kind(info, id) == Some(lus_term::check::Kind::Erased) {
                return Err(self.erased_use(id, at));
            }
            return Ok(());
        }
        if class::erased_by_type(self.kernel, &ty)? != Some(true) {
            return Ok(());
        }
        // An erased function is mentioned in erased positions only
        // (`lang.md` 1.2).
        Err(self.erased_use(id, at))
    }

    /// LUS4002 at `at`, a mention of the erased global `id` where code runs.
    fn erased_use(&self, id: GlobalId, at: Origin) -> Refusal {
        let error = CheckError::new(at, CheckCode::ErasedDefinitionAtRuntime)
            .with("definition", Datum::Global(id));
        self.kernel.refuse_with(at, Why::ErasedUse, error)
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
        let flow = self.count_term(scope, term, scale, at, Stands::Inside);
        leave(self.kernel);
        flow
    }

    /// [`Self::count`] of a term that stands as `stands` says.
    fn count_at_end(
        &mut self,
        scope: &Scope,
        term: TermId,
        scale: Class,
        stands: Stands,
    ) -> Result<Flow, Refusal> {
        match stands {
            Stands::Inside => self.count(scope, term, scale),
            Stands::Erased => self.count_tail(scope, term, scale),
            Stands::Result => {
                if scale == Class::Zero {
                    return Ok(Flow::empty());
                }
                let at = self.origin(term);
                enter(self.kernel, at)?;
                let flow = self.count_term(scope, term, scale, at, Stands::Result);
                leave(self.kernel);
                flow
            }
        }
    }

    /// [`Self::count`] of the value a body ends in, where the result of its
    /// function is of class `ghost` (`lang.md` 1.2): through bindings and
    /// branches the statements are counted, and the value they end in is
    /// erased. What is no value, a loop or a call, runs and is counted.
    fn count_tail(&mut self, scope: &Scope, term: TermId, scale: Class) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let value = match store.term(term) {
            Some(Term::Let(_) | Term::Match(_)) => false,
            Some(
                Term::Var(_)
                | Term::Proj(..)
                | Term::Global(..)
                | Term::Tuple(..)
                | Term::Decided(_)
                | Term::Ctor(..)
                | Term::Nat(_)
                | Term::Integer(..)
                | Term::Str(_),
            ) => true,
            Some(Term::App(head, _)) if matches!(store.term(head), Some(Term::Ctor(..))) => true,
            _ => return self.count(scope, term, scale),
        };
        if scale == Class::Zero || value {
            return Ok(Flow::empty());
        }
        let at = self.origin(term);
        enter(self.kernel, at)?;
        let flow = self.count_term(scope, term, scale, at, Stands::Erased);
        leave(self.kernel);
        flow
    }

    /// The counts of `term`, which stands as `stands` says.
    fn count_term(
        &mut self,
        scope: &Scope,
        term: TermId,
        scale: Class,
        at: Origin,
        stands: Stands,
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
        // A tracked function emits no code, so no array is made where it
        // counts a use (`lang.md` 2.5).
        let runs = matches!(node, Term::List(..) | Term::Repeat(..));
        if runs && self.kind == Kind::Tracked {
            return Err(typing::action_refused(
                self.kernel,
                at,
                Vec::new(),
                typing::NO_CODE_HERE,
            ));
        }
        match node {
            Term::Form(id) => {
                let Some(form) = store.form(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                // The cell of a local lives in the frame, which a tracked
                // function has none of (`lang.md` 2.5, 2.10).
                if matches!(form, Form::Cell(_) | Form::End(..)) && self.kind == Kind::Tracked {
                    let note = typing::NO_CODE_HERE;
                    return Err(typing::action_refused(self.kernel, at, Vec::new(), note));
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
            // A type is erased (`lang.md` 1.3).
            Term::Array(..) => Ok(Flow::empty()),
            Term::List(_, items) => {
                let mut flow = Flow::empty();
                for &item in store.terms(items) {
                    flow = flow.then(self.count(scope, item, scale)?);
                }
                Ok(flow)
            }
            // `[e; n]` at runtime stores the one value of `e` in `n` cells:
            // an item of class `linear` is used `n` times, whatever `n`, and `ghost`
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
            // The checker runs the term of a `constant` as code, and its tokens
            // move and are counted there (`lang.md` 2.15). It is closed, so
            // it uses nothing of the scope, and what runs is the value form.
            // A `cast` compiles to its value: its two types and its proof
            // are erased, and use nothing (`lang.md` 1.5).
            Term::Cast(range) => match crate::eval::cast_parts(self.kernel.store, range) {
                Some(parts) => self.count(scope, parts.value, scale),
                None => Err(self.refuse(at, Why::Malformed)),
            },
            // A proof is erased, and so is every part of it.
            Term::Ap(_) => Ok(Flow::empty()),
            Term::Const(written, form) => {
                if scale != Class::Zero {
                    self.count(scope, written, Class::One)?;
                }
                self.count(scope, form, scale)
            }
            // A float literal uses nothing (`lang.md` 2.11), and neither does
            // a vector constant (`lang.md` 2.15).
            Term::Proj(..)
                if crate::floats::is_literal_term(self.kernel, term)
                    || crate::vectors::is_value_term(self.kernel, term) =>
            {
                Ok(Flow::empty())
            }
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
            Term::Global(id, ..) => {
                self.mention(id, at)?;
                Ok(Flow::empty())
            }
            Term::Meta(_) | Term::MetaIn(..) => Err(self.refuse(at, Why::Meta)),
            // Types are erased (`lang.md` 1.3), and so is a proof.
            Term::TypeCon(..)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Decided(_)
            | Term::Ctor(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_) => Ok(Flow::empty()),
            Term::Lam(telescope, body) => {
                self.count_function(scope, telescope, None, body, scale, at)
            }
            // The address of an element at a number inside static memory
            // is a value form (`lang.md` 2.15): `at_cell` names it and is
            // not called, so nothing is used and nothing erased runs.
            Term::App(..) if statics::is_address_form(self.kernel, term)? => Ok(Flow::empty()),
            Term::App(fun, args) => self.count_app(scope, fun, args, scale, at),
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let ty = eval(self.kernel, scope.typing.env(), data.ty)?;
                let declared = class::counting(self.kernel, &scope.typing, data.written, &ty)?;
                // Where nothing is in the program, in a tracked position and
                // in a tracked function, a binding declared `free` is held at
                // `ghost` (`lang.md` 1.2, 2.4).
                let tracked = scale == Class::Tracked || self.kind == Kind::Tracked;
                // The result of a tracked function is held as a value held
                // `tracked` is: a field of it declared `free` is held at
                // `ghost` (`lang.md` 1.2).
                let class = match tracked || self.tracked_call(scope, data.value)? {
                    true => class::held(Class::Tracked, declared),
                    false => declared,
                };
                // A binding written `ghost` whose value may not end runs, and a
                // value used once that it returns has no binder to go to: it
                // is dropped (`lang.md` 2.7, 2.8).
                if class == Class::Zero
                    && typing::may_not_end(self.kernel, data.value)
                    && matches!(
                        class::class_of(self.kernel, &scope.typing, &ty)?.counted(),
                        Class::One | Class::Tracked
                    )
                {
                    let error = CheckError::new(at, CheckCode::Usage)
                        .with("path", Datum::Path(data.name, Vec::new()))
                        .with("mark", Datum::Mark(Mark::One))
                        .with("count", Datum::Text("0 times"));
                    return Err(self.kernel.refuse_with(at, Why::Marks, error));
                }
                // The value runs once and is counted once, unless it flows
                // into the binder as it is (`lang.md` 2.7); one that may not
                // end runs where it is written, whatever the class of the
                // binding (2.8), and so does a call that is no term (rule 6
                // of 1.3).
                let in_code = self
                    .kernel
                    .code_bindings
                    .contains(&(self.kernel.global, id));
                let runs = typing::binding_scale_in(
                    self.kernel,
                    &scope.typing,
                    tracked,
                    Some(in_code),
                    data.written,
                    &ty,
                    data.value,
                )?;
                let env = scope.typing.env();
                let value = match action::bound_new_value(self.kernel, env, data.value, at)? {
                    Some(value) => value,
                    None => eval(self.kernel, env, data.value)?,
                };
                let lvl = scope.depth();
                let inner = scope.push(
                    (data.name, at),
                    ty.clone(),
                    Some(value),
                    Bound::Value(class),
                );
                // A binding at the start of `main` binds a token `main`
                // holds, and from there on `main` may leave one: the mask
                // ends with the thread, and a cell or a register does not
                // end (`lang.md` 4.2, 4.8).
                let outer = self.leaves_root;
                for kind in Held::ALL {
                    if !self.held.contains(&(id, kind)) {
                        continue;
                    }
                    if !kind.is_bound_type(self.kernel, scope.depth(), &ty)? {
                        return Err(self.refuse(at, kind.why()));
                    }
                    self.leaves_root = true;
                }
                // A value built where a binder held `tracked` takes it is a
                // value held `tracked`: its fields are held as 2.4 says, and
                // one declared `free` is only mentioned (`lang.md` 2.4).
                let built = matches!(store.term(data.value), Some(Term::Tuple(..)))
                    || matches!(
                        store.term(data.value),
                        Some(Term::App(head, _)) if matches!(store.term(head), Some(Term::Ctor(..)))
                    );
                let value_scale = match class == Class::Tracked && built {
                    true => times(scale, Class::Tracked),
                    false => times(scale, runs),
                };
                // The value stands outside the binding, where `main` holds
                // what it held before it.
                let marked = std::mem::replace(&mut self.leaves_root, outer);
                let value = self.count(scope, data.value, value_scale);
                self.leaves_root = marked;
                let value = match value {
                    Ok(value) => value,
                    Err(refusal) => {
                        self.leaves_root = outer;
                        return Err(refusal);
                    }
                };
                // The body runs after the value: what the value used is
                // spent where the body stands.
                self.spent.push(value.spent());
                let body = self.count_at_end(&inner, data.body, scale, stands);
                self.spent.pop();
                let mut body = body?;
                // An owned binding that nothing uses is refused at the
                // binding (`lang.md` 1.2).
                self.check_binder(&inner, &mut body, lvl, Limit::of(class), at)?;
                self.leaves_root = outer;
                Ok(value.then(body))
            }
            Term::Tuple(ty, fields) => {
                let tuple_ty = whnf_term(self.kernel, scope.typing.env(), ty)?;
                let ValueKind::TupleTy(telescope, _) = tuple_ty.kind() else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let fields = store.terms(fields);
                // Each field is counted at the class it is held at where the
                // tuple is built (`lang.md` 2.4). The tuple a body ends in is
                // its result, and leaves the function: the caller holds a
                // field at its class, and in the program the field counts
                // once there, as a result does (`lang.md` 1.2).
                let built = Holder::Built(Self::built_at(scale));
                let classes = self.telescope_classes(scope, telescope, fields, built, at)?;
                let mut flow = Flow::empty();
                for (&field, &class) in fields.iter().zip(&classes) {
                    let class = match (stands, class) {
                        (Stands::Result, Class::Many) => Class::One,
                        (_, class) => class,
                    };
                    flow = flow.then(self.count(scope, field, times(scale, class))?);
                }
                Ok(flow)
            }
            Term::Match(id) => self.count_match(scope, id, scale, at, stands),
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
            // class of its type: a value form, or a `constant` whose term counts
            // `ghost` (`lang.md` 2.15).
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
        let mut callee = Kind::Runs;
        let classes = match store.term(fun) {
            Some(Term::Fix(id))
                if store.fix_data(id).map(|data| data.kind) == Some(FixKind::Loop) =>
            {
                let fix_at = self.origin(fun);
                return self.count_loop(scope, id, &args, scale, fix_at);
            }
            Some(Term::TypeCon(..) | Term::Decided(_)) => return Ok(Flow::empty()),
            Some(Term::Ctor(ctor, ..)) => self.ctor_classes(scope, ctor, &args, scale, at)?,
            _ => {
                let (telescope, kind) = self.head_function(scope, fun, at)?;
                callee = kind;
                self.telescope_classes(scope, &telescope, &args, Holder::Function(kind), at)?
            }
        };
        if classes.len() != args.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut flow = match store.term(fun) {
            Some(Term::Global(id, ..)) => {
                let fun_at = self.origin(fun);
                self.mention(id, fun_at)?;
                Flow::empty()
            }
            // The type of a tracked or an erased function is of class `ghost`
            // (rule 2 of 1.3): the function value is only mentioned by its
            // call, wherever it is held, and the call counts the tokens of
            // its arguments (rule 6 of 1.3).
            _ if callee != Kind::Runs => Flow::empty(),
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
            let params = store.telescope(owner.own_params)?.len();
            let fields = store.telescope(decl.own_fields)?.to_vec();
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
        let ty = typing::checked_type(self.kernel, &scope.typing, fun)?;
        let ty = whnf(self.kernel, &ty)?;
        // A tracked function is written so. Whether any other is erased is
        // read off its whole type.
        let kind = match ty.kind() {
            ValueKind::Pi(_, _, PiClass::Tracked) => Kind::Tracked,
            _ => class::kind_of_function(self.kernel, &scope.typing, &ty)?.unwrap_or(Kind::Runs),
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
            let place = self.kernel.store.origin(binder.ty).unwrap_or(at);
            inner = inner.push((binder.name, place), ty, None, Bound::Value(class));
            // A key is no runtime variable, whatever its class (`lang.md`
            // 2.15).
            if binder.key {
                let lvl = Lvl(inner.depth().0.saturating_sub(1));
                inner.typing = inner.typing.with_closedness(lvl, Closedness::Key);
            }
        }
        Ok((inner, classes))
    }

    /// The binders of the value of the definition from `base` that its
    /// declared type calls through, each held in the program with a type that
    /// takes and gives nothing used once, standing as `Closedness::Called`.
    fn called_binders(
        &mut self,
        inner: Scope,
        (base, telescope): (Lvl, TelescopeId),
        classes: &[Class],
        at: Origin,
    ) -> Result<Scope, Refusal> {
        let store = self.kernel.store;
        let Some(decl) = self.kernel.signature.global(self.kernel.global).copied() else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let Some(Term::Pi(declared, result, _)) = store.term(decl.ty) else {
            return Ok(inner);
        };
        if store.telescope_len(declared) != store.telescope_len(telescope) {
            return Ok(inner);
        }
        let called = crate::action::called_through(self.kernel, declared, result);
        let binders = store
            .telescope(telescope)
            .map(<[_]>::to_vec)
            .unwrap_or_default();
        let mut inner = inner;
        for (place, binder) in binders.iter().enumerate() {
            let class = classes.get(place).copied().unwrap_or(Class::Zero);
            if !called.get(place).copied().unwrap_or(false)
                || binder.key
                || !matches!(class, Class::One | Class::Many)
            {
                continue;
            }
            let lvl = Lvl(base
                .0
                .saturating_add(u32::try_from(place).unwrap_or(u32::MAX)));
            let Some(local) = inner.typing.at_level(lvl) else {
                continue;
            };
            let ty = local.ty.clone();
            if class::takes_or_gives_once_in(self.kernel, &inner.typing, &ty)? {
                continue;
            }
            inner.typing = inner.typing.with_closedness(lvl, Closedness::Called);
        }
        Ok(inner)
    }

    /// A function, or a local function that may call itself: its body is
    /// counted apart, once for one call, with its binders at their classes.
    /// It mentions at runtime no variable of class `linear` or `free` bound outside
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
        // A binder the declared type of the definition calls through is a
        // function value whose calls are terms, read as typing reads it
        // (rule 6 of `lang.md` 1.3).
        if fix.is_none() && typing::own_body(self.kernel, telescope, body) {
            inner = self.called_binders(inner, (base, telescope), &classes, at)?;
        }
        let itself = match fix {
            Some(id) => {
                let ty = typing::self_type(self.kernel, &scope.typing, id, at)?;
                let lvl = inner.depth();
                let name = self
                    .kernel
                    .store
                    .fix_data(id)
                    .map_or(Name(0), |data| data.name);
                inner = inner.push((name, at), ty, None, Bound::Function);
                Some(lvl)
            }
            None => None,
        };
        // Only `main` itself leaves the `Mask` of the first thread: a
        // function written in it gives back what it took or made
        // (`lang.md` 4.2).
        let leaves = std::mem::replace(&mut self.leaves_root, false);
        // A result of class `ghost` is erased: the value the body ends in is
        // not counted, and its statements are (`lang.md` 1.2).
        let result = typing::checked_type(self.kernel, &inner.typing, body)?;
        let erased = class::class_of(self.kernel, &inner.typing, &result)? == class::Class4::Zero;
        let stands = match erased {
            true => Stands::Erased,
            false => Stands::Result,
        };
        let mut flow = self.count_at_end(&inner, body, self.body_scale(), stands)?;
        let mut recursive = false;
        if let Some(lvl) = itself {
            let (returns, never) = flow.take(lvl);
            recursive = returns.as_ref().is_some_and(used) || never.as_ref().is_some_and(used);
        }
        self.check_binders(&inner, &mut flow, base, &classes, at)?;
        self.leaves_root = leaves;
        self.check_captures(scope, &flow, at)?;
        let mut flow = flow.captured();
        if recursive {
            flow = flow.times(Class::Many);
        }
        Ok(flow.times(scale))
    }

    /// Refuses the first runtime use, in a function's body, of a variable of
    /// class `linear` or `free` bound outside the function. A variable of class `ghost`
    /// is not captured: a runtime use of it is refused at its binder. A key
    /// is no capture: the function is built once for each of its values
    /// (`lang.md` 2.5, 2.15).
    /// `function` is where the function stands, which the refusal names.
    fn check_captures(
        &mut self,
        scope: &Scope,
        flow: &Flow,
        function: Origin,
    ) -> Result<(), Refusal> {
        let mut found = None;
        for (lvl, tree) in flow.used() {
            let key = scope.typing.closedness(*lvl) == Closedness::Key;
            let captured = match scope.bound(*lvl) {
                Some(Bound::Value(class)) => class != Class::Zero && !key,
                Some(Bound::Loop | Bound::Function) => false,
                None => true,
            };
            if captured && let Some((place, path)) = first_path(tree) {
                found = Some((*lvl, place, path));
                break;
            }
        }
        let Some((lvl, place, path)) = found else {
            return Ok(());
        };
        let fields = self.field_names(scope, lvl, &path);
        let mut error = CheckError::new(place, CheckCode::CapturesARuntimeVariable)
            .with("variable", Datum::Path(scope.name(lvl), fields));
        if !function.is_checker() {
            error = error.at(function, CAPTURED_BY);
        }
        Err(self
            .kernel
            .refuse_with(place, Why::Capture, error.note(PASS_AS_STATE)))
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
        let ty = typing::self_type(self.kernel, &scope.typing, id, at)?;
        let itself = inner.depth();
        inner = inner.push((data.name, at), ty, None, Bound::Loop);
        // What the body binds, its state included, ends where the loop
        // exits or turns, and that is no `}` of `main`: a `Mask` left
        // there is not left by `main` (`lang.md` 4.2).
        let leaves = std::mem::replace(&mut self.leaves_root, false);
        // A loop is a function, and the value it exits with is its result
        // (`lang.md` 2.14).
        let counted = self.count_at_end(&inner, data.body, self.body_scale(), Stands::Result);
        let checked = counted.and_then(|mut flow| {
            flow.take(itself);
            self.check_binders(&inner, &mut flow, base, &classes, at)?;
            Ok(flow)
        });
        self.leaves_root = leaves;
        let flow = checked?;
        let mut out = flow.captured().times(Class::Many).times(scale);
        let state = Telescope::of_term(scope.typing.env().clone(), data.telescope);
        let holder = Holder::Function(self.kind);
        let first_classes = self.telescope_classes(scope, &state, firsts, holder, at)?;
        for (&first, &class) in firsts.iter().zip(&first_classes) {
            out = out.then(self.count(scope, first, times(scale, class))?);
        }
        Ok(out)
    }

    /// A `match`. Taking the scrutinee apart is one use of it, in each
    /// branch, and each field comes into scope at the class it is held at in
    /// a value held as the scrutinee is, by the class of its type at this
    /// instance (`lang.md` 2.4, 2.6). A catch-all takes nothing apart. In a
    /// function that runs, a scrutinee that is not in the program, erased or
    /// held `tracked`, may be matched only under rule 5 of `lang.md` 1.3: an
    /// erased one is then looked at with no use, and one held `tracked` is
    /// used once. A tracked function admits any `match`. A `match` on an
    /// address uses its address, and takes apart the erased value in the
    /// cell with no use and under no rule 5 (`lang.md` 2.6).
    fn count_match(
        &mut self,
        scope: &Scope,
        id: MatchId,
        scale: Class,
        at: Origin,
        stands: Stands,
    ) -> Result<Flow, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let Some(data) = store.match_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let scrutinee_at = self.origin(data.scrutinee);
        let mut before = Flow::empty();
        // A `match` on an address takes apart the value in the cell, which
        // is erased: the tag is read through the address, a value held at
        // `free` and only mentioned where nothing is in the program, and the
        // access is only mentioned (`lang.md` 2.4, 2.6). Its fields are
        // held at `ghost`.
        let (root, whole) = match data.place {
            Some(place) => {
                // The access states what the cell holds only while it is the
                // token the path has: one a value before the `match` took
                // states what the cell held then (`lang.md` 2.6).
                let access_at = self.origin(place.access);
                let Root::Path(lvl, path) = self.root(scope, place.access, access_at)? else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                if self
                    .spent
                    .iter()
                    .any(|counts| counts.get(&lvl).is_some_and(|tree| used_at(tree, &path)))
                {
                    let found = Misfit {
                        at: access_at,
                        path: path.clone(),
                        count: Count::Many,
                        first: Origin::CHECKER,
                        never: false,
                        names: Vec::new(),
                        held: None,
                    };
                    let limit = Limit::of(scope.bound(lvl).map_or(Class::One, Bound::class));
                    return Err(self.usage(scope, lvl, limit, found, access_at));
                }
                before = self.count(scope, place.at, times(scale, Class::Many))?;
                (None, Class::Zero)
            }
            None => {
                let root = self.root(scope, data.scrutinee, scrutinee_at)?;
                let whole = match &root {
                    Root::Path(lvl, path) => self.path_class(scope, *lvl, path, scrutinee_at)?,
                    Root::Global(global) => {
                        self.mention(*global, scrutinee_at)?;
                        Class::Many
                    }
                    // A value made on the spot is owned by the match alone.
                    Root::Other => {
                        before = self.count(scope, data.scrutinee, scale)?;
                        Class::One
                    }
                };
                (Some(root), whole)
            }
        };
        let ty = typing::checked_type(self.kernel, &scope.typing, data.scrutinee)?;
        let ty = whnf(self.kernel, &ty)?;
        // A token made on the spot is held `tracked`, and so is what is made
        // where nothing is in the program.
        let whole = match root {
            Some(Root::Other) => {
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
            ValueKind::TypeCon(..) => {
                let matching::Reached { ctors, params } =
                    matching::reached(self.kernel, &scope.typing, &data, &ty, at)?;
                for (ctor, has_branch) in ctors {
                    let (inner, classes) = if has_branch {
                        let taking = Some((ctor, params.as_slice()));
                        self.open_branch(scope, &data, &ty, taking, whole, at)?
                    } else {
                        let Some(fields) = signature.ctor(ctor).map(|decl| decl.own_fields) else {
                            return Err(self.refuse(at, Why::Malformed));
                        };
                        let telescope = Telescope::of_term(Env::new().extend(&params), fields);
                        self.open_fields(scope, &telescope, whole)?
                    };
                    fitting.push((Some(ctor), inner, classes));
                }
            }
            // A catch-all takes the tuple as it is and refines nothing.
            ValueKind::TupleTy(telescope, _) if branches.is_empty() => {
                let (inner, classes) = self.open_fields(scope, telescope, whole)?;
                fitting.push((None, inner, classes));
            }
            ValueKind::TupleTy(..) => {
                let (inner, classes) = self.open_branch(scope, &data, &ty, None, whole, at)?;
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
        // type whose layout has no byte, or of several constructors that need
        // no tag, has no tag to tell two constructors apart, unless one
        // constructor only is ever built. A tracked function runs
        // nothing, and admits any `match`. A key is a closed value in each copy
        // of the body, so a `match` on it, or on a path on it, is decided there
        // and compiles to the branch taken (`lang.md` 2.15). A `match` on an
        // address reads the tag from the cell, so the rule does not apply to
        // the value it takes apart (`lang.md` 2.6).
        let on_key = matches!(root, Some(Root::Path(lvl, _))
            if matches!(scope.typing.closedness(lvl), Closedness::Key));
        let allowed = match whole {
            _ if self.kind == Kind::Tracked => true,
            _ if data.place.is_some() => true,
            Class::Zero if on_key => true,
            Class::Zero => {
                subsingleton
                    || (fitting.len() <= 1 && size::no_byte(self.kernel, &scope.typing, &ty)?)
            }
            Class::Tracked => fitting.len() <= 1,
            // A type whose other constructors are never built is the one
            // that is, so there is nothing to tell apart.
            Class::One | Class::Many => {
                fitting.len() <= 1
                    || size::built_alone(self.kernel, &scope.typing, &ty)?
                    || !(size::no_byte(self.kernel, &scope.typing, &ty)?
                        || size::untagged(self.kernel, scope.depth(), &ty)?)
            }
        };
        if !allowed {
            return Err(self.erased_match(scope, root.as_ref(), whole, &ty, at));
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
            let mut flow = self.count_at_end(&inner, branch.body, scale, stands)?;
            self.check_binders(&inner, &mut flow, base, &classes, at)?;
            self.leave_branch(scope, &mut flow, self.origin(branch.body))?;
            if takes_apart && let Some(Root::Path(lvl, path)) = &root {
                let taken = self.use_path(scope, *lvl, path, Count::at(scale), scrutinee_at)?;
                flow = Flow::of(taken).then(flow);
            }
            arms.push((flow, self.origin(branch.body)));
        }
        if let Some(default) = data.default {
            let flow = self.count_at_end(scope, default, scale, stands)?;
            arms.push((flow, self.origin(default)));
        }
        Ok(before.then(Flow::join(arms)))
    }

    /// The scope of a branch that takes the scrutinee apart: the scope
    /// around the `match` as the branch reads it (`lang.md` 2.6), then the
    /// fields, each at the class it is held at in a value held at `whole`,
    /// by the class of its type in the branch (2.4). `taking` is the
    /// constructor with the parameters of its type, or `None` for a tuple.
    fn open_branch(
        &mut self,
        scope: &Scope,
        data: &MatchData,
        ty: &Value,
        taking: Option<(CtorId, &[Value])>,
        whole: Class,
        at: Origin,
    ) -> Result<(Scope, Vec<Class>), Refusal> {
        let mut each = |kernel: &mut Kernel<'_, S>, cx: &Context, field: &BranchField| {
            let class = class::field_held(kernel, cx, whole, field.written, &field.ty)?;
            Ok((Bound::Value(class).closedness(), class))
        };
        let (typing, classes) =
            matching::open_branch(self.kernel, &scope.typing, data, ty, taking, at, &mut each)?;
        let mut bound = scope.bound.clone();
        bound.extend(classes.iter().map(|&class| Bound::Value(class)));
        let mut names = scope.names.clone();
        let named = self.branch_names(data, taking.map(|(ctor, _)| ctor), classes.len());
        names.extend(named.into_iter().map(|name| (name, Origin::CHECKER)));
        Ok((
            Scope {
                typing,
                bound,
                names,
            },
            classes,
        ))
    }

    /// What a branch leaves of the locals around it (`lang.md` 2.10). A
    /// branch may make the type of a value a record: its paths are counted
    /// in the branch, against the fields the type has there. Outside the
    /// branch the value is no record, and counts as a whole: used once
    /// where the branch used a field, and not used where it used none.
    /// `scope` is the one around the `match`, and `place` is the branch.
    fn leave_branch(
        &mut self,
        scope: &Scope,
        flow: &mut Flow,
        place: Origin,
    ) -> Result<(), Refusal> {
        if let Some(counts) = flow.returns.take() {
            flow.returns = Some(self.wholes(scope, counts, true, place)?);
        }
        if let Some(counts) = flow.never.take() {
            flow.never = Some(self.wholes(scope, counts, false, place)?);
        }
        Ok(())
    }

    /// The counts of one set of paths of a branch, each local read as the
    /// scope around the `match` has it.
    fn wholes(
        &mut self,
        scope: &Scope,
        counts: Counts,
        returns: bool,
        place: Origin,
    ) -> Result<Counts, Refusal> {
        let mut out = Counts::new();
        for (lvl, tree) in counts {
            let tree = match tree {
                Tree::Node(_) if lvl < scope.depth() => {
                    let (Some(local), Some(value), Some(bound)) = (
                        scope.typing.at_level(lvl),
                        scope.value(lvl),
                        scope.bound(lvl),
                    ) else {
                        return Err(self.refuse(place, Why::Malformed));
                    };
                    let ty = local.ty.clone();
                    let node = self.node(&ty, value)?;
                    let limit = Limit::of(bound.class());
                    let at = (scope, lvl, Vec::new());
                    self.whole(tree, &node, limit, returns, place, at)?
                }
                tree => tree,
            };
            out.insert(lvl, tree);
        }
        Ok(out)
    }

    /// The uses a branch counted at `node`, as the scope around the `match`
    /// reads them. Where the node is a record there, its fields are read
    /// one by one. Where it is none, every path the branch counted has to
    /// fit there, and the node is one leaf.
    /// `binder` is the scope around the `match`, the level of the local and
    /// the fields from it down to `node`, which a refusal names.
    fn whole(
        &mut self,
        tree: Tree,
        node: &Node,
        limit: Limit,
        returns: bool,
        place: Origin,
        binder: (&Scope, Lvl, Vec<u32>),
    ) -> Result<Tree, Refusal> {
        let Tree::Node(children) = tree else {
            return Ok(tree);
        };
        let (scope, lvl, prefix) = binder;
        if self.fields_of(&node.ty, place)?.is_some() {
            let mut fields = Vec::with_capacity(children.len());
            for child in children {
                let field = self.child(node, child.field, place)?;
                let limit = limit.times(child.class);
                let mut path = prefix.clone();
                path.push(child.field);
                let tree = self.whole(
                    child.tree,
                    &field,
                    limit,
                    returns,
                    place,
                    (scope, lvl, path),
                )?;
                fields.push(Child { tree, ..child });
            }
            return Ok(Tree::Node(fields));
        }
        let tree = Tree::Node(children);
        if let Some(mut found) = misfit(&tree, limit, returns) {
            let mut path = prefix;
            path.append(&mut found.path);
            found.path = path;
            return Err(self.usage(scope, lvl, limit, found, place));
        }
        let uses = match first_use(&tree) {
            Some(at) => Uses {
                least: match always_used(&tree) {
                    true => Count::One,
                    false => Count::Zero,
                },
                most: Count::One,
                unused_at: place,
                most_at: at,
                first_at: at,
            },
            None => Uses::none(place),
        };
        Ok(Tree::Leaf(uses))
    }

    /// The fields of a constructor or a tuple, opened after the scope as a
    /// catch-all that stands for it reads them: each at the class it is held
    /// at in a value held at `whole`, by the class of its type at this
    /// instance (`lang.md` 2.4).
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
            inner = inner.push(
                (binder.name, Origin::CHECKER),
                ty,
                None,
                Bound::Value(class),
            );
        }
        Ok((inner, classes))
    }

    /// The hypotheses of a branch, opened after its fields: erased binders,
    /// each counted at `ghost` (`lang.md` 2.6). Their classes join `classes`.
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
            let place = (binder.name, Origin::CHECKER);
            inner = inner.push(place, ty, None, Bound::Value(Class::Zero));
        }
        Ok(inner)
    }

    /// Checks the binders bound from the level `base` on, each of the class
    /// in `classes`, against their uses, innermost first, and takes them out
    /// of the counts. `scope` has them in scope, and `place` is where a
    /// binder that is never used stands.
    fn check_binders(
        &mut self,
        scope: &Scope,
        flow: &mut Flow,
        base: Lvl,
        classes: &[Class],
        place: Origin,
    ) -> Result<(), Refusal> {
        for (number, class) in classes.iter().enumerate().rev() {
            let offset = u32::try_from(number).unwrap_or(u32::MAX);
            let lvl = Lvl(base.0.saturating_add(offset));
            self.check_binder(scope, flow, lvl, Limit::of(*class), place)?;
        }
        Ok(())
    }

    /// Checks one binder against its uses (`lang.md` 1.1) and takes it out
    /// of the counts. `scope` has the binder in scope. Where `main` may
    /// leave the `Mask` of the first thread, what is left unused is
    /// read again by its type (`lang.md` 4.2).
    fn check_binder(
        &mut self,
        scope: &Scope,
        flow: &mut Flow,
        lvl: Lvl,
        limit: Limit,
        place: Origin,
    ) -> Result<(), Refusal> {
        let (returns, never) = flow.take(lvl);
        let mut blame = returns.as_ref().and_then(|tree| misfit(tree, limit, true));
        if blame.is_some()
            && self.leaves_root
            && let Some(tree) = &returns
        {
            blame = self.misfit_but_roots(scope, lvl, tree, limit, place)?;
        }
        let blame = blame.or_else(|| never.as_ref().and_then(|tree| misfit(tree, limit, false)));
        match blame {
            // A value left unused is often the other half of one used too
            // many times around it: that one is said first.
            Some(found) if found.count == Count::Zero => match self.used_twice(scope, flow, lvl) {
                Some((outer, outer_limit, twice)) => {
                    Err(self.usage(scope, outer, outer_limit, twice, place))
                }
                None => Err(self.usage(scope, lvl, limit, found, place)),
            },
            Some(found) => Err(self.usage(scope, lvl, limit, found, place)),
            None => Ok(()),
        }
    }

    /// LUS4003 at `at`, a `match` where code runs on a value with no tag to
    /// read: the value, the class it is held at, and its type, with what
    /// rule 5 of `lang.md` 1.3 says of it.
    fn erased_match(
        &mut self,
        scope: &Scope,
        root: Option<&Root>,
        whole: Class,
        ty: &Value,
        at: Origin,
    ) -> Refusal {
        let mut error = CheckError::new(at, CheckCode::RuntimeMatchOnErased);
        if let Some(Root::Path(lvl, path)) = root {
            let fields = self.field_names(scope, *lvl, path);
            error = error.with("value", Datum::Path(scope.name(*lvl), fields));
        }
        let mark = match whole {
            Class::Zero => Mark::Erased,
            Class::One => Mark::One,
            Class::Many => Mark::Many,
            Class::Tracked => Mark::Tracked,
        };
        if whole != Class::Zero {
            error = error.with("class", Datum::Mark(mark));
        }
        let shown = match whnf(self.kernel, ty) {
            Ok(normal) => match normal.kind() {
                ValueKind::TypeCon(id, ..) => Datum::TypeCon(*id),
                _ => Datum::Text("a tuple"),
            },
            Err(_) => Datum::Text("a tuple"),
        };
        error = error.with("type", shown);
        error = match whole {
            Class::One | Class::Many => error.note(NO_TAG),
            Class::Tracked => error.note(TRACKED_HAS_NO_TAG),
            Class::Zero => error,
        };
        self.kernel.refuse_with(at, Why::ErasedMatch, error)
    }

    /// The cell of static memory whose access the value at `node` is, or
    /// holds in a field, `depth` records down.
    fn static_in(&mut self, node: &Node, depth: u32) -> Result<Option<GlobalId>, Refusal> {
        if let Some(cell) = held::static_cell(self.kernel, &node.ty)? {
            return Ok(Some(cell));
        }
        if depth == 0 {
            return Ok(None);
        }
        let Some((fields, _)) = self.fields_of(&node.ty, Origin::CHECKER)? else {
            return Ok(None);
        };
        for field in 0..fields.len() {
            let child = self.child(node, field as u32, Origin::CHECKER)?;
            if let Some(cell) = self.static_in(&child, depth - 1)? {
                return Ok(Some(cell));
            }
        }
        Ok(None)
    }

    /// Whether `value` is a call of a function of a tracked function type.
    fn tracked_call(&mut self, scope: &Scope, value: TermId) -> Result<bool, Refusal> {
        let Some(Term::App(fun, _)) = self.kernel.store.term(value) else {
            return Ok(false);
        };
        // A decided hole, a constructor or a type former is no function: its
        // application is a proof or a value, and a decided hole is checked
        // where it stands, with its locals given.
        if matches!(
            self.kernel.store.term(fun),
            Some(Term::Decided(_) | Term::Ctor(..) | Term::TypeCon(..))
        ) {
            return Ok(false);
        }
        let ty = typing::type_of(self.kernel, &scope.typing, fun)?;
        Ok(matches!(
            whnf(self.kernel, &ty)?.kind(),
            ValueKind::Pi(_, _, PiClass::Tracked)
        ))
    }

    /// A local bound before `lvl` that the path so far uses more times than
    /// its class lets it: what the values of the bindings around spent, and
    /// then `flow`. With its limit and where.
    fn used_twice(&self, scope: &Scope, flow: &Flow, lvl: Lvl) -> Option<(Lvl, Limit, Misfit)> {
        let mut counts = Counts::new();
        for spent in &self.spent {
            counts = add_counts(counts, spent.clone());
        }
        let counts = add_counts(counts, flow.returns.clone()?);
        counts.iter().find_map(|(outer, tree)| {
            if *outer >= lvl {
                return None;
            }
            let limit = Limit::of(scope.bound(*outer)?.class());
            let found = misfit(tree, limit, false)?;
            (found.count != Count::Zero).then_some((*outer, limit, found))
        })
    }

    /// LUS4001 for the local at `lvl` of `scope`, whose uses did not fit
    /// `limit` at `found`; `place` stands for it where its leaf names no
    /// place. It names the path, the class it is held at and how many
    /// times it was used, and the first use beside one too many (`lang.md`
    /// section 8).
    fn usage(
        &mut self,
        scope: &Scope,
        lvl: Lvl,
        limit: Limit,
        found: Misfit,
        place: Origin,
    ) -> Refusal {
        // A value no path uses stands where it is bound (`lang.md` section 8).
        let at = match found.never && !scope.place(lvl).is_checker() {
            true => scope.place(lvl),
            false => known(found.at, place),
        };
        // The mark of what was left: the field's own class inside the
        // record, or the binder's.
        let class = found.held.or_else(|| scope.bound(lvl).map(Bound::class));
        let mark = match class {
            Some(Class::Zero) => Mark::Erased,
            Some(Class::Tracked) => Mark::Tracked,
            Some(Class::Many) => Mark::Many,
            Some(Class::One) => Mark::One,
            None => match limit {
                Limit::Zero => Mark::Erased,
                Limit::One => Mark::One,
                Limit::Many => Mark::Many,
            },
        };
        let count = match found.count {
            Count::Zero => "0 times",
            Count::One => "once",
            Count::Many => "more than once",
        };
        let mut fields = self.field_names(scope, lvl, &found.path);
        // A field the type in scope does not name, the tree may.
        fields.resize(found.path.len(), Name(0));
        for (name, known) in fields.iter_mut().zip(&found.names) {
            if *name == Name(0) {
                *name = *known;
            }
        }
        let mut error = CheckError::new(at, CheckCode::Usage)
            .with("path", Datum::Path(scope.name(lvl), fields))
            .with("mark", Datum::Mark(mark))
            .with("count", Datum::Text(count));
        if found.count == Count::Many && !found.first.is_checker() && found.first != at {
            error = error.at(found.first, "first use");
        }
        // Branches that disagree: where another path used it (`lang.md` 1.1).
        if found.count == Count::Zero && !found.never && !found.first.is_checker() {
            error = error.at(found.first, "used here");
        }
        self.kernel.refuse_with(at, Why::Marks, error)
    }

    /// The names of the fields of `path` in the value of the local at `lvl`,
    /// as the types of the records along it declare them. A field whose name
    /// cannot be read stands as no name.
    fn field_names(&mut self, scope: &Scope, lvl: Lvl, path: &[u32]) -> Vec<Name> {
        let mut names = Vec::with_capacity(path.len());
        let (Some(local), Some(value)) = (scope.typing.at_level(lvl), scope.value(lvl)) else {
            return names;
        };
        let ty = local.ty.clone();
        let Ok(mut node) = self.node(&ty, value) else {
            return names;
        };
        for &field in path {
            names.push(self.field_name(&node.ty, field).unwrap_or(Name(0)));
            match self.child(&node, field, Origin::CHECKER) {
                Ok(next) => node = next,
                Err(_) => break,
            }
        }
        names
    }

    /// The name of the field `field` of a record of type `ty`: a field of a
    /// tuple type, or of the one constructor of a type former.
    fn field_name(&mut self, ty: &Value, field: u32) -> Option<Name> {
        let ty = whnf(self.kernel, ty).ok()?;
        let telescope = match ty.kind() {
            ValueKind::TupleTy(telescope, _) => telescope.clone(),
            ValueKind::TypeCon(id, ..) => {
                let decl = self.kernel.signature.type_con(*id)?;
                let [ctor] = decl.ctors.as_slice() else {
                    return None;
                };
                let fields = self.kernel.signature.ctor(*ctor)?.own_fields;
                let list = self.kernel.store.telescope(fields)?;
                return list.get(field as usize).map(|binder| binder.name);
            }
            _ => return None,
        };
        let list = binders(self.kernel, &telescope, Origin::CHECKER).ok()?;
        list.get(field as usize).map(|binder| binder.name)
    }

    /// The names of the fields a branch binds: as its pattern names them, and
    /// where it names fewer, as the constructor declares them.
    fn branch_names(&self, data: &MatchData, ctor: Option<CtorId>, count: usize) -> Vec<Name> {
        let store = self.kernel.store;
        let written: Vec<Name> = store
            .branches(data.branches)
            .iter()
            .find(|branch| branch.ctor == ctor)
            .map(|branch| store.names(branch.names).to_vec())
            .unwrap_or_default();
        let declared: Vec<Name> = ctor
            .and_then(|ctor| self.kernel.signature.ctor(ctor))
            .and_then(|decl| store.telescope(decl.own_fields))
            .map(|list| list.iter().map(|binder| binder.name).collect())
            .unwrap_or_default();
        (0..count)
            .map(|at| {
                written
                    .get(at)
                    .or_else(|| declared.get(at))
                    .copied()
                    .unwrap_or(Name(0))
            })
            .collect()
    }

    /// [`misfit`] on the paths that return of the binder at `lvl`, where a
    /// value of type `Mask(first, .Top)` may have no use (`lang.md` 4.2, 4.8):
    /// the binder itself, or a field of the record it holds.
    fn misfit_but_roots(
        &mut self,
        scope: &Scope,
        lvl: Lvl,
        tree: &Tree,
        limit: Limit,
        at: Origin,
    ) -> Result<Option<Misfit>, Refusal> {
        let (Some(local), Some(value), Some(bound)) = (
            scope.typing.at_level(lvl),
            scope.value(lvl),
            scope.bound(lvl),
        ) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let ty = local.ty.clone();
        let node = self.node(&ty, value)?;
        match self.misfit_left(scope, tree, limit, &node, bound.class(), at) {
            // A cell of static memory left holding a value used once:
            // LUS4006 names the cell and the binder of its access.
            Err(refusal) if refusal.why == Why::Dies && refusal.error.is_none() => {
                let mut error = CheckError::new(refusal.origin, CheckCode::CellCannotDie);
                if let Some(cell) = self.static_in(&node, LEFT_DEPTH)? {
                    error = error.with("cell", Datum::Global(cell));
                }
                let error = error.with("path", Datum::Path(scope.name(lvl), Vec::new()));
                Err(self.kernel.refuse_with(refusal.origin, Why::Dies, error))
            }
            found => found,
        }
    }

    fn misfit_left(
        &mut self,
        scope: &Scope,
        tree: &Tree,
        limit: Limit,
        node: &Node,
        whole: Class,
        at: Origin,
    ) -> Result<Option<Misfit>, Refusal> {
        match tree {
            Tree::Leaf(uses) => {
                if let Some(blame) = misfit(tree, limit, false) {
                    return Ok(Some(blame));
                }
                let unused = limit == Limit::One && uses.least == Count::Zero;
                if !unused
                    || self.may_be_left(scope, node, whole, limit, LEFT_DEPTH, at)? == Left::Root
                {
                    return Ok(None);
                }
                Ok(Some(Misfit {
                    at: uses.unused_at,
                    path: Vec::new(),
                    count: Count::Zero,
                    first: uses.first_at,
                    never: uses.most == Count::Zero,
                    names: Vec::new(),
                    held: None,
                }))
            }
            Tree::Node(children) => {
                for child in children {
                    let field = self.child(node, child.field, at)?;
                    let limit = limit.times(child.class);
                    let blame =
                        self.misfit_left(scope, &child.tree, limit, &field, child.class, at)?;
                    if let Some(mut found) = blame {
                        found.path.insert(0, child.field);
                        return Ok(Some(found));
                    }
                }
                Ok(None)
            }
        }
    }

    /// Whether a value at `node`, held at `whole` with the limit `limit`
    /// and used nowhere, may be left by `main`: it is the `Mask` of the
    /// first thread or the access to a cell of static memory, or a record
    /// that holds one and each of whose other fields has nothing to use
    /// (`lang.md` 2.10, 4.2). An access to a cell of static memory whose
    /// content is used once is refused, `Why::Dies`.
    fn may_be_left(
        &mut self,
        scope: &Scope,
        node: &Node,
        whole: Class,
        limit: Limit,
        depth: u32,
        at: Origin,
    ) -> Result<Left, Refusal> {
        if limit != Limit::One {
            return Ok(Left::Nothing);
        }
        if held::may_leave(self.kernel, scope.depth(), &node.ty)? {
            // A cell of static memory does not end, so a value used once
            // left in it at the `}` of `main` is dropped (`lang.md` 4.2).
            if held::dies_in_static(self.kernel, &scope.typing, &node.ty)? {
                return Err(self.refuse(at, Why::Dies));
            }
            return Ok(Left::Root);
        }
        if depth == 0 {
            return Ok(Left::Owed);
        }
        let Some(shape) = self.shape(scope, node, whole, at)? else {
            return Ok(Left::Owed);
        };
        let mut found = Left::Owed;
        for (field, held, _) in shape {
            let child = self.child(node, field, at)?;
            match self.may_be_left(scope, &child, held, limit.times(held), depth - 1, at)? {
                Left::Owed => return Ok(Left::Owed),
                Left::Root => found = Left::Root,
                Left::Nothing => {}
            }
        }
        Ok(found)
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
                Some(Term::Global(id, ..)) => return Ok(Root::Global(id)),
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
            match shape.iter().find(|(number, _, _)| number == field) {
                Some(&(_, held, _)) => class = held,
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
            if let Some(&(_, held, _)) = shape.iter().find(|(number, _, _)| *number == field) {
                whole = held;
            }
            shapes.push(shape);
            if step + 1 < path.len() {
                node = self.child(&node, field, at)?;
            }
        }
        Ok(shapes)
    }

    /// The node of a value of type `ty`.
    fn node(&mut self, ty: &Value, value: Value) -> Result<Node, Refusal> {
        let ty = whnf(self.kernel, ty)?;
        Ok(Node { ty, value })
    }

    /// The fields of a record type in weak head normal form, and the
    /// environment their types stand in: a tuple type, or a type with one
    /// constructor, which may refine an index: the type of a field names the
    /// parameters and the fields before it, never an index (`lang.md` 2.10).
    fn fields_of(&mut self, ty: &Value, at: Origin) -> Result<Option<(Vec<Binder>, Env)>, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        match ty.kind() {
            // A tuple type that typing computed, the type of a cut or of the
            // cell of a field (`lang.md` 2.10), is the type of no local, so
            // no path reaches one. A local's type is written, or is the type
            // of a field taken apart: a constructor's, a written tuple
            // type's, or a piece of a cut, which is a shell, an access, a
            // device or a token of the record. Evaluation types nothing, so
            // no written type evaluates to one. Its binders have no term to
            // read.
            ValueKind::TupleTy(telescope, _) if telescope.made.is_some() => {
                Err(self.refuse(at, Why::Malformed))
            }
            ValueKind::TupleTy(telescope, _) => Ok(Some((
                binders(self.kernel, telescope, at)?,
                telescope.env.clone(),
            ))),
            ValueKind::TypeCon(id, args, ..) => {
                let found = signature.type_con(*id).and_then(|decl| {
                    let [only] = decl.ctors.as_slice() else {
                        return None;
                    };
                    let ctor = signature.ctor(*only)?;
                    let params = store.telescope_len(decl.own_params) as usize;
                    let indices = store.telescope_len(decl.own_indices) as usize;
                    let whole = args.len() == params.saturating_add(indices);
                    let fields = store.telescope(ctor.own_fields)?;
                    let given = args.get(..params)?;
                    whole.then(|| (fields.to_vec(), Env::new().extend(given)))
                });
                Ok(found)
            }
            _ => Ok(None),
        }
    }

    /// The fields a path can reach from `node`, which is held at `whole`,
    /// each with the class it is held at: by the class of its type under the
    /// fields before it (`lang.md` 2.4). `None` when the node is no record.
    fn shape(
        &mut self,
        scope: &Scope,
        node: &Node,
        whole: Class,
        at: Origin,
    ) -> Result<Option<Shape>, Refusal> {
        let Some((fields, env)) = self.fields_of(&node.ty, at)? else {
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
            let held =
                class::field_held(self.kernel, &scope.typing, whole, binder.written, &field_ty)?;
            shape.push((number, held, binder.name));
            earlier.push(eval::project(self.kernel, &node.value, number, at)?);
        }
        Ok(Some(shape))
    }

    /// The node of field `field` of `node`.
    fn child(&mut self, node: &Node, field: u32, at: Origin) -> Result<Node, Refusal> {
        let Some((fields, env)) = self.fields_of(&node.ty, at)? else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let Some(binder) = fields.get(field as usize) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let mut earlier = Vec::with_capacity(field as usize);
        for number in 0..field {
            earlier.push(eval::project(self.kernel, &node.value, number, at)?);
        }
        let field_ty = eval(self.kernel, &env.extend(&earlier), binder.ty)?;
        let field_value = eval::project(self.kernel, &node.value, field, at)?;
        self.node(&field_ty, field_value)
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
        // A variable held `linear` or `tracked` reaches exactly 1.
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
    fn classes_multiply_like_counts() {
        assert_eq!(times(Class::One, Class::Many), Class::Many);
        assert_eq!(times(Class::Many, Class::Zero), Class::Zero);
        assert_eq!(times(Class::One, Class::One), Class::One);
    }

    /// The scale of a position inside another, the outer one on the left and
    /// the class the binder is held at across: `ghost`, `linear`, `free`, `tracked`.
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

    /// The use too many is the second one the path meets, wherever its
    /// term was written: a term the checker made may stand before it.
    #[test]
    fn two_uses_are_blamed_at_the_second_one_on_the_path() {
        let first = Uses::once(Count::One, Origin(3));
        let second = Uses::once(Count::One, Origin(7));
        let both = first.add(second);
        assert_eq!(both.most, Count::Many);
        assert_eq!(both.most_at, Origin(7));
        assert_eq!(both.first_at, Origin(3));
        assert_eq!(second.add(first).most_at, Origin(3));
        assert_eq!(second.add(first).first_at, Origin(7));
    }

    #[test]
    fn a_branch_that_does_not_use_a_leaf_is_blamed_for_it() {
        let used = Uses::once(Count::One, Origin(3));
        let unused = Uses::none(Origin(9));
        let joined = used.join(unused);
        assert_eq!(joined.least, Count::Zero);
        assert_eq!(joined.most, Count::One);
        let leaf = Tree::Leaf(joined);
        assert_eq!(
            misfit(&leaf, Limit::One, true).map(|found| found.at),
            Some(Origin(9))
        );
        // On a path that never returns the unused value is excused.
        assert!(misfit(&leaf, Limit::One, false).is_none());
        assert!(misfit(&leaf, Limit::Many, true).is_none());
    }

    #[test]
    fn a_whole_use_of_a_record_uses_each_field_at_its_own_class() {
        let shape = vec![
            (0, Class::One, Name(0)),
            (1, Class::Zero, Name(0)),
            (2, Class::Many, Name(0)),
        ];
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
        assert_eq!(
            misfit(&tree, Limit::One, true).map(|found| found.at),
            Some(Origin(4))
        );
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
