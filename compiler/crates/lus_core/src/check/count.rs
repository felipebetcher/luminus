//! Counts and the tree of uses of one variable (`lang.md` 1.1).
//!
//! Nothing here holds a term or a context. It is the arithmetic of `lang.md`
//! 1.1 — the two tables and what a binder takes — the table of what a value
//! held at a class holds its fields at (`lang.md` 2.4), and the shape that
//! carries a count for a variable and for each field of it that a path
//! reached.
//!
//! A position is written as a class (`lang.md` 1.1): `ghost` is erased and counts
//! nothing, `linear` runs, `tracked` is tracked, and `free` is a position whose value
//! is copied, so that a use in it counts `*`, many. A use in a position that runs
//! or is tracked counts 1.
//!
//! A [`Tree`] keeps totals, not increments: [`Tree::rest`] is the count of
//! every field of the node that no path reached, and a field that a path did
//! reach has a subtree whose counts already hold everything the nodes above it
//! carry. So a use of `v` as a whole, which is one use of every field of `v`
//! (`lang.md` 2.10), is added to the node and to every subtree under it, and
//! reading a leaf is reading one count.
//!
//! Every use also carries where it stands, so that a usage error can point at
//! the second use or at the branch that does not use the value (`lang.md`
//! 1.1).

use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{Class, Origin};

// ---- counts ------------------------------------------------------------------

/// How many times something is used at runtime (`lang.md` 1.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Count {
    /// Never.
    #[default]
    Zero,
    /// Exactly once.
    One,
    /// More than once, or a number the checker cannot pin down.
    Many,
    /// Never, on a path that control never gets past. Such a path does not
    /// have to consume what it leaves unused (`lang.md` 2.6), so this is the
    /// identity of the join, of the sum and of the greater, and it fits every
    /// limit.
    Excused,
}

impl Count {
    /// One use standing in a position of that class.
    pub fn of(scale: Class) -> Count {
        Count::One.times(scale)
    }

    /// The `x` table of `lang.md` 1.1: this count inside a position of that
    /// class. A position that is tracked counts as one that runs does. An
    /// excused count stays excused, since the path it stands on still never
    /// returns, whatever position it stands in.
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the two values.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::marks::Count::times` checks this again: a count of uses
    /// inside a position of a class (`lang.md` 1.1).
    pub fn times(self, class: Class) -> Count {
        match (self, class) {
            (Count::Excused, _) => Count::Excused,
            (Count::Zero, _) | (_, Class::Zero) => Count::Zero,
            (Count::One, Class::One | Class::Tracked) => Count::One,
            _ => Count::Many,
        }
    }

    /// Two branches of a `match`, leaf by leaf: the same count stays, two that
    /// differ give `Many` (`lang.md` 1.1 and 2.6).
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the two counts.
    pub fn join(self, other: Count) -> Count {
        match (self, other) {
            (Count::Excused, any) | (any, Count::Excused) => any,
            _ if self == other => self,
            _ => Count::Many,
        }
    }

    /// The greater of two counts: the one further from `Zero`.
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the two counts.
    pub fn greater(self, other: Count) -> Count {
        match (self, other) {
            (Count::Excused, any) | (any, Count::Excused) => any,
            _ if self >= other => self,
            _ => other,
        }
    }

    /// Whether a variable of that limit takes this count: `ghost` needs `Zero`,
    /// `linear` and `tracked` need `One`, at most one takes `Zero` or `One`, and
    /// `free` takes any (`lang.md` 1.1).
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the limit.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::marks::Count::fits` checks this again: whether a binder of
    /// a limit takes a count (`lang.md` 1.1).
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::report_leaves`.
    pub fn fits(self, limit: Limit) -> bool {
        if self == Count::Excused {
            return true;
        }
        match limit {
            Limit::Zero => self == Count::Zero,
            Limit::One => self == Count::One,
            Limit::AtMostOne => matches!(self, Count::Zero | Count::One),
            Limit::Many => true,
        }
    }

    /// True when nothing was used: never, or never on a path that never
    /// returns.
    pub fn is_none(self) -> bool {
        matches!(self, Count::Zero | Count::Excused)
    }

    /// The words an error writes for a count.
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the count.
    pub fn text(self) -> &'static str {
        match self {
            Count::Zero => "0 times",
            Count::One => "once",
            Count::Many => "more than once",
            Count::Excused => "0 times, on a path that never returns",
        }
    }
}

/// The `+` table of `lang.md` 1.1: two counts that stand side by side, which
/// is what two uses in one run of the program are.
impl std::ops::Add for Count {
    type Output = Count;

    /// Two counts of one run, side by side.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::marks::Count::plus` checks this again: the sum of two
    /// uses one after the other (`lang.md` 1.1).
    fn add(self, other: Count) -> Count {
        match (self, other) {
            (Count::Excused, any) | (any, Count::Excused) => any,
            (Count::Zero, any) | (any, Count::Zero) => any,
            _ => Count::Many,
        }
    }
}

/// The `x` table of `lang.md` 1.1 on two positions: the position of what
/// stands at `right` inside `left`. Nothing is counted inside an erased
/// position, a position that runs once leaves the other as it is, and a
/// tracked position inside a tracked one is tracked. Any other pair is
/// counted `*`, whether or not it is in the program: a count of `*` fits
/// only what is held at `free`.
///
/// # Cost
///
/// Constant: one `match` on the two classes.
///
/// # Mirrors
///
/// `lus_kernel::marks::times` checks this again: the position of what stands at
/// one class inside a position of another (`lang.md` 1.1).
///
/// # Called by
///
/// `crate::check::usage::inside`, `crate::check::usage::Walk::length_field_counts_items`,
/// `crate::check::usage::Walk::field_position`.
pub fn class_times(left: Class, right: Class) -> Class {
    match (left, right) {
        (Class::Zero, _) | (_, Class::Zero) => Class::Zero,
        (Class::One, other) | (other, Class::One) => other,
        (Class::Tracked, Class::Tracked) => Class::Tracked,
        _ => Class::Many,
    }
}

/// The table of `lang.md` 2.4: the class a field of class `field` is held at
/// in a value held at `holder`. A value in the program holds each field at
/// the field's own class, a value held `tracked` holds nothing in the
/// program, so a `free` field of it is only mentioned and a `linear` field is held
/// `tracked` in its turn, and every field of an erased value is erased.
/// Building a value follows the same table, every cell of it: a field of
/// class `linear` in a value held at `free` is held at `linear`, as the kernel holds it.
///
/// # Cost
///
/// Constant: one `match` on the two classes.
///
/// # Mirrors
///
/// `lus_kernel::class::held` checks this again: the class a field is held at
/// inside a value of a given class (`lang.md` 2.4).
///
/// # Called by
///
/// `crate::check::usage::Walk::held`, `crate::check::usage::Walk::app`,
/// `crate::check::usage::Walk::binding`,
/// `crate::check::usage::Walk::branch`, [`crate::check::typing::held_at`].
pub fn held_in(holder: Class, field: Class) -> Class {
    match (holder, field) {
        (Class::Zero, _) | (_, Class::Zero) => Class::Zero,
        (Class::One | Class::Many, field) => field,
        (Class::Tracked, Class::Many) => Class::Zero,
        (Class::Tracked, Class::One | Class::Tracked) => Class::Tracked,
    }
}

/// How many uses a variable takes: the class it is held at, or at most one,
/// which is what the `Mask` of the first thread takes (`lang.md` 4.2).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Limit {
    /// Never used at runtime: class `ghost`.
    Zero,
    /// Used exactly once: class `linear`, and class `tracked`.
    One,
    /// Used once or never.
    AtMostOne,
    /// Used any number of times: class `free`.
    Many,
}

impl From<Class> for Limit {
    /// The limit of a binder held at `class`.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::marks::Limit::of` checks this again: the limit of a
    /// binder of a class (`lang.md` 1.1).
    fn from(class: Class) -> Limit {
        match class {
            Class::Zero => Limit::Zero,
            Class::One | Class::Tracked => Limit::One,
            Class::Many => Limit::Many,
        }
    }
}

// ---- one leaf ----------------------------------------------------------------

/// What put a count past what its binder takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Made {
    /// Uses side by side on one path: the place is a use.
    Use,
    /// Branches that disagree: the place is the branch that does not use the
    /// value, which says nothing about how often it is read. On the path of
    /// that branch the value is not used at all.
    Join,
}

/// Where the error about a count stands, and what else it points at.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Blame {
    /// Where the error stands: the second use, or the branch that does not use
    /// the value.
    pub at: Origin,
    /// Which of the two put the count past the binder.
    pub made: Made,
    /// The other places the message names, each with what it is.
    pub related: Vec<(Origin, &'static str)>,
}

/// The uses of one node of a tree: how many, and where they stand.
///
/// # Invariants
///
/// `blame` is `Some` only when `count` is `Many`. A `Uses` is never edited in
/// place: each operation gives a new one, and clones the blame it keeps.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Uses {
    /// How many times.
    pub count: Count,
    /// Where the first use stands, when there is one.
    pub first: Option<Origin>,
    /// Where an error about this count stands, when the count went past `One`.
    pub blame: Option<Blame>,
}

impl Uses {
    /// No use at all.
    pub fn none() -> Uses {
        Uses::default()
    }

    /// One use at `at`, counted at `count`. `notes` are the places the error
    /// names when this one use is already too many.
    ///
    /// # Cost
    ///
    /// Constant, except that it copies `notes` when the count is `Many`: linear
    /// in the number of notes, which a caller gives as a few fixed entries.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::add_use`,
    /// `crate::check::usage::Walk::close_refined`,
    /// `crate::check::usage::Walk::count_captures`.
    pub fn once(count: Count, at: Origin, notes: &[(Origin, &'static str)]) -> Uses {
        Uses {
            count,
            first: (count != Count::Zero).then_some(at),
            blame: (count == Count::Many).then(|| Blame {
                at,
                made: Made::Use,
                related: notes.to_vec(),
            }),
        }
    }

    /// Two counts side by side. The error of a count that goes past `One`
    /// stands at the use with the later [`Origin`] and names the earlier one as
    /// the first use (`lang.md` 1.1).
    ///
    /// The two are told apart by their origins and not by the order they were
    /// counted in: origins are made in elaboration order, which is source order
    /// inside one body, while the walk counts the body of a `Let` before its
    /// value.
    ///
    /// # Cost
    ///
    /// Constant in the counts. It clones one side whole when the other is
    /// excused; otherwise it builds the list of related places of the error,
    /// which holds what each side's blame already pointed at, with the
    /// duplicates dropped by a scan, so it is quadratic in the number of
    /// related places. Those are the notes of a few fixed uses, so the list
    /// stays short, and nothing in it grows with the size of the program.
    ///
    /// # Called by
    ///
    /// [`Tree::combine`] through [`combine_uses`], for [`How::Add`].
    pub fn add(&self, other: &Uses) -> Uses {
        if let Some(kept) = self.beside_excused(other) {
            return kept;
        }
        let count = self.count + other.count;
        let first = earlier(self.first, other.first);
        let twice = twice_on_one_path(self, other).or_else(|| twice_on_one_path(other, self));
        let blame = if count != Count::Many {
            None
        } else if twice.is_some() {
            twice
        } else {
            let (late, early) = if self.stands() >= other.stands() {
                (self, other)
            } else {
                (other, self)
            };
            // The place is the one the late side already stood at, so what
            // made that place stands too: a count that two branches disagree
            // on does not become a use by standing beside one. Once the early
            // side used the value on the path of that branch too, the count
            // there is no longer zero, and the place says so.
            let made = match late.blame.as_ref().map(|blame| blame.made) {
                Some(Made::Join) if !early.count.is_none() => Made::Use,
                Some(made) => made,
                None => Made::Use,
            };
            late.stands().map(|at| Blame {
                at,
                made,
                related: related_of(late, early, at),
            })
        };
        Uses {
            count,
            first,
            blame,
        }
    }

    /// The other side, as it is, when one of two counts is excused: an
    /// excused count is the identity of every way two counts are put together,
    /// and it carries no place of its own.
    fn beside_excused(&self, other: &Uses) -> Option<Uses> {
        if self.count == Count::Excused {
            Some(other.clone())
        } else if other.count == Count::Excused {
            Some(self.clone())
        } else {
            None
        }
    }

    /// The count an error about these uses shows: the count on the path where
    /// the error stands. Two paths that disagree give `Many`, but the error
    /// then stands on the path that does not use the value, and there the
    /// count is `Zero` (`lang.md` 1.2: the error names the path).
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::report_leaves`.
    pub fn shown(&self) -> Count {
        match &self.blame {
            Some(blame) if blame.made == Made::Join => Count::Zero,
            _ => self.count,
        }
    }

    /// Where an error about this count stands, when there is one to stand at.
    fn stands(&self) -> Option<Origin> {
        self.blame.as_ref().map(|blame| blame.at).or(self.first)
    }

    /// Two branches of a `match`, each with where its body stands. The error of
    /// a disagreement stands where the value is not used, and names a place
    /// where it is, so the diagnostic can name the path.
    ///
    /// # Cost
    ///
    /// Constant in the counts; it clones the blame of one side, or builds a
    /// blame with at most one related place.
    ///
    /// # Called by
    ///
    /// [`Tree::combine`] through [`combine_uses`], for [`How::Join`].
    pub fn join(&self, other: &Uses, left: Origin, right: Origin) -> Uses {
        if let Some(kept) = self.beside_excused(other) {
            return kept;
        }
        let first = earlier(self.first, other.first);
        if self.count == other.count {
            return Uses {
                count: self.count,
                first,
                blame: self.blame.clone().or_else(|| other.blame.clone()),
            };
        }
        let used_here = |uses: &Uses| {
            uses.first
                .map(|at| vec![(at, USED_HERE)])
                .unwrap_or_default()
        };
        let blame = if self.count == Count::Zero {
            Blame {
                at: left,
                made: Made::Join,
                related: used_here(other),
            }
        } else if other.count == Count::Zero {
            Blame {
                at: right,
                made: Made::Join,
                related: used_here(self),
            }
        } else {
            // One against many: the side that uses it too often is at fault,
            // and it already says where.
            let (heavy, fallback) = if self.count == Count::Many {
                (&self.blame, left)
            } else {
                (&other.blame, right)
            };
            heavy.clone().unwrap_or(Blame {
                at: fallback,
                made: Made::Use,
                related: Vec::new(),
            })
        };
        Uses {
            count: Count::Many,
            first,
            blame: Some(blame),
        }
    }

    /// The greater of two counts. The trace of the greater side is the one
    /// kept.
    ///
    /// # Cost
    ///
    /// Constant in the counts; it clones the greater side.
    ///
    /// # Called by
    ///
    /// [`Tree::combine`] through [`combine_uses`], for [`How::Greater`].
    pub fn greater(&self, other: &Uses) -> Uses {
        if let Some(kept) = self.beside_excused(other) {
            return kept;
        }
        if self.count >= other.count {
            self.clone()
        } else {
            other.clone()
        }
    }

    /// This count inside a position of that class. `notes` are the places
    /// the error names when the scaling is what made the count too many.
    ///
    /// # Cost
    ///
    /// Constant in the counts; it clones the blame it keeps, or copies `notes`
    /// into a new one.
    ///
    /// # Called by
    ///
    /// [`Tree::times`].
    pub fn times(&self, class: Class, notes: &[(Origin, &'static str)]) -> Uses {
        let count = self.count.times(class);
        if matches!(count, Count::Zero | Count::Excused) {
            return Uses {
                count,
                first: None,
                blame: None,
            };
        }
        let blame = if count != Count::Many {
            None
        } else if let Some(blame) = &self.blame {
            Some(blame.clone())
        } else {
            self.first.map(|at| Blame {
                at,
                made: Made::Use,
                related: notes.to_vec(),
            })
        };
        Uses {
            count,
            first: self.first,
            blame,
        }
    }
}

/// What a place is to the error that names it.
const USED_HERE: &str = "used here";
const FIRST_USE: &str = "first use";

/// The error of a count that two branches disagree on, one of them not using
/// the value and the other using it once, beside one more use on the same
/// path. The branch that did not use it now uses it once, which is no error;
/// the other uses it twice. So the error stands at the later of the two uses
/// on that path, and names the earlier one, as for any two uses side by side
/// (`lang.md` 1.1).
fn twice_on_one_path(joined: &Uses, single: &Uses) -> Option<Blame> {
    let blame = joined
        .blame
        .as_ref()
        .filter(|blame| blame.made == Made::Join)?;
    if single.count != Count::One || single.blame.is_some() {
        return None;
    }
    let there = single.first?;
    let used = blame
        .related
        .iter()
        .find(|(_, what)| *what == USED_HERE)
        .map(|(at, _)| *at)?;
    let (at, before) = if used >= there {
        (used, there)
    } else {
        (there, used)
    };
    Some(Blame {
        at,
        made: Made::Use,
        related: vec![(before, FIRST_USE)],
    })
}

/// The earlier of two places, which is the first use. Origins are made in
/// elaboration order, and that is source order inside one body.
fn earlier(left: Option<Origin>, right: Option<Origin>) -> Option<Origin> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.min(right)),
        (left, right) => left.or(right),
    }
}

/// What the error of two uses side by side names besides where it stands: the
/// earlier use, and the places each side already pointed at.
fn related_of(late: &Uses, early: &Uses, at: Origin) -> Vec<(Origin, &'static str)> {
    let mut related: Vec<(Origin, &'static str)> = Vec::new();
    let mut name = |origin: Origin, what: &'static str| {
        if origin != at && !related.iter().any(|(had, _)| *had == origin) {
            related.push((origin, what));
        }
    };
    if let Some(earliest) = early.first {
        name(earliest, FIRST_USE);
    }
    for blame in late.blame.iter().chain(early.blame.iter()) {
        for (origin, what) in &blame.related {
            name(*origin, what);
        }
    }
    related
}

// ---- the tree ----------------------------------------------------------------

/// How two trees are put together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How {
    /// One after the other, in one path of the program.
    Add,
    /// Two branches of a `match`, each with where its body stands.
    Join {
        /// Where the branch on the left stands.
        left: Origin,
        /// Where the branch on the right stands.
        right: Origin,
    },
    /// The greater of the two.
    Greater,
}

/// The uses of one variable: a count for every field no path reached, and a
/// tree for each field that a path did reach (`lang.md` 1.1 and 2.10).
///
/// # Invariants
///
/// `fields` is sorted by field number, with no number twice. A subtree holds
/// totals, not increments: its counts already include everything the nodes
/// above it carry, because a field met for the first time starts from a copy of
/// the `rest` of its parent, and a use of a node as a whole is added to every
/// node under it. So the count of a leaf is read at that leaf and never summed
/// up the path.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Tree {
    rest: Uses,
    /// By field number, in order, so that nothing that reaches an error
    /// depends on the order the fields were met in.
    fields: Vec<(u32, Tree)>,
}

impl Tree {
    /// A variable nothing has used yet.
    pub fn new() -> Tree {
        Tree::default()
    }

    /// A variable used only as a whole.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn whole(rest: Uses) -> Tree {
        Tree {
            rest,
            fields: Vec::new(),
        }
    }

    /// The uses of every field of this node that no path reached, which is the
    /// whole node when no path went deeper.
    pub fn rest(&self) -> &Uses {
        &self.rest
    }

    /// The fields a path reached, by number, in order.
    pub fn fields(&self) -> &[(u32, Tree)] {
        &self.fields
    }

    /// The subtree of one field, when a path reached it.
    ///
    /// # Cost
    ///
    /// A scan of the fields of this node: linear in the number of fields a path
    /// has reached here, which is at most the width of the record.
    ///
    /// # Called by
    ///
    /// [`Tree::total_at`], [`Tree::combine`],
    /// `crate::check::usage::Walk::walk_leaves`.
    pub fn field(&self, at: u32) -> Option<&Tree> {
        self.fields
            .iter()
            .find(|(number, _)| *number == at)
            .map(|(_, tree)| tree)
    }

    /// True when nothing has been counted anywhere in the tree.
    pub fn is_empty(&self) -> bool {
        matches!(self.rest.count, Count::Zero | Count::Excused) && self.fields.is_empty()
    }

    /// The uses of a path that control never gets past (`lang.md` 2.6): every
    /// node it left at `Zero` is excused, and every node it did use stands as
    /// it is.
    ///
    /// # Cost
    ///
    /// Walks the whole tree once and rebuilds it: a new vector of fields at
    /// every node, and a clone of the uses of each node that is not at `Zero`.
    /// Linear in the number of nodes. `crate::check::usage::excuse` calls it
    /// once for each variable in scope, for each branch of a `match` that
    /// control never gets past, so such a branch costs the sum of the sizes of
    /// every tree in scope.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::excuse`.
    pub fn excused(&self, rec: u32) -> Result<Tree, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let mut fields = Vec::with_capacity(self.fields.len());
        for (number, tree) in &self.fields {
            fields.push((*number, tree.excused(next)?));
        }
        let rest = match self.rest.count {
            Count::Zero => Uses {
                count: Count::Excused,
                first: None,
                blame: None,
            },
            _ => self.rest.clone(),
        };
        Ok(Tree { rest, fields })
    }

    /// The count of a path, the fields it does not reach standing for the
    /// nearest node above them.
    ///
    /// # Cost
    ///
    /// Linear in the length of the path times the fields scanned at each step.
    /// Allocates nothing.
    pub fn total_at(&self, path: &[u32]) -> Count {
        let mut node = self;
        for step in path {
            match node.field(*step) {
                Some(next) => node = next,
                None => return node.rest.count,
            }
        }
        node.rest.count
    }

    /// Adds uses at the node a path names, bringing the fields on the way into
    /// the tree.
    ///
    /// # Cost
    ///
    /// Goes down the path: at each step it clones the `rest` of the node, scans
    /// the fields for the step, and inserts a new field in order when it is
    /// absent, which shifts the later ones. At the end it adds the uses to the
    /// node the path names and to every node under it with [`Tree::add_here`],
    /// so a use of a variable as a whole, with an empty path, costs the size of
    /// its whole tree. Nesting past [`MAX_DEPTH`] is `TooDeep`.
    ///
    /// # Invariants
    ///
    /// Keeps `fields` sorted. A field it brings in starts from the totals of
    /// its parent.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::add_use`,
    /// `crate::check::usage::Walk::count_captures`.
    pub fn add_at(&mut self, path: &[u32], uses: &Uses, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let Some((step, rest)) = path.split_first() else {
            return self.add_here(uses, next);
        };
        let inherited = self.rest.clone();
        let at = match self.fields.iter().position(|(number, _)| number == step) {
            Some(at) => at,
            None => {
                // The fields stay in order, and a field met for the first time
                // carries what the node above it already holds.
                let at = self
                    .fields
                    .iter()
                    .position(|(number, _)| number > step)
                    .unwrap_or(self.fields.len());
                self.fields.insert(
                    at,
                    (
                        *step,
                        Tree {
                            rest: inherited,
                            fields: Vec::new(),
                        },
                    ),
                );
                at
            }
        };
        match self.fields.get_mut(at) {
            Some((_, tree)) => tree.add_at(rest, uses, next),
            None => Err(CoreError::Malformed),
        }
    }

    /// Adds uses of this node as a whole, which is one use of every field under
    /// it (`lang.md` 2.10).
    fn add_here(&mut self, uses: &Uses, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        self.rest = self.rest.add(uses);
        for (_, tree) in &mut self.fields {
            tree.add_here(uses, next)?;
        }
        Ok(())
    }

    /// The whole tree inside a position of that class.
    ///
    /// # Cost
    ///
    /// Walks the whole tree once and builds a new one, with [`Uses::times`] at
    /// every node. Linear in the number of nodes.
    /// `crate::check::usage::Walk::merge` calls it once for each variable in
    /// scope every time a lambda, a local function or a loop body ends.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::merge`.
    pub fn times(
        &self,
        class: Class,
        notes: &[(Origin, &'static str)],
        rec: u32,
    ) -> Result<Tree, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let mut fields = Vec::with_capacity(self.fields.len());
        for (number, tree) in &self.fields {
            fields.push((*number, tree.times(class, notes, next)?));
        }
        Ok(Tree {
            rest: self.rest.times(class, notes),
            fields,
        })
    }

    /// Two trees put together, field by field. A field only one of them reached
    /// stands against what the other holds for the fields it did not reach.
    ///
    /// # Cost
    ///
    /// Walks both trees together once. At each node it collects the field
    /// numbers of both sides (quadratic in the fields of that node, by a
    /// `contains`), sorts them, and for each number clones the subtree of each
    /// side that has it before it recurses into the clones. A node at depth `d`
    /// is therefore cloned `d` times, so the cost is the size of the trees
    /// times their depth. The trees of one variable are shallow, a record's
    /// fields, so it is near linear in the size. The callers call it once for
    /// each variable in scope: `crate::check::usage::Walk::merge` at the end
    /// of each lambda, local function and loop body,
    /// `crate::check::usage::Walk::branches` once per variable after the join
    /// of a `match`, and `crate::check::usage::fold` once per variable per
    /// branch after the first. A `match` of `b` branches in a scope of `w`
    /// variables so costs `b * w` combines.
    ///
    /// # Invariants
    ///
    /// Never changes either tree. Nesting past [`MAX_DEPTH`] is `TooDeep`.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::merge`,
    /// `crate::check::usage::Walk::branches`, `crate::check::usage::fold`.
    pub fn combine(&self, other: &Tree, how: How, rec: u32) -> Result<Tree, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let mut numbers: Vec<u32> = self.fields.iter().map(|(number, _)| *number).collect();
        for (number, _) in &other.fields {
            if !numbers.contains(number) {
                numbers.push(*number);
            }
        }
        numbers.sort_unstable();
        let mut fields = Vec::with_capacity(numbers.len());
        for number in numbers {
            let left = self.field(number).cloned().unwrap_or_else(|| self.leaf());
            let right = other.field(number).cloned().unwrap_or_else(|| other.leaf());
            fields.push((number, left.combine(&right, how, next)?));
        }
        Ok(Tree {
            rest: combine_uses(&self.rest, &other.rest, how),
            fields,
        })
    }

    /// What this node holds for a field no path reached.
    fn leaf(&self) -> Tree {
        Tree {
            rest: self.rest.clone(),
            fields: Vec::new(),
        }
    }
}

/// One node of two trees put together.
fn combine_uses(left: &Uses, right: &Uses, how: How) -> Uses {
    match how {
        How::Add => left.add(right),
        How::Join {
            left: at_left,
            right: at_right,
        } => left.join(right, at_left, at_right),
        How::Greater => left.greater(right),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The three counts of `lang.md` 1.1, then the count of a path that never
    /// returns (`lang.md` 2.6). Every table below has a row and a column for
    /// each, and its first three rows and columns are those of `lang.md` 1.1.
    const COUNTS: [Count; 4] = [Count::Zero, Count::One, Count::Many, Count::Excused];
    const CLASSES: [Class; 4] = [Class::Zero, Class::One, Class::Many, Class::Tracked];

    /// Reads a table of counts over every pair of counts.
    fn check_table(table: [[Count; 4]; 4], put: fn(Count, Count) -> Count, what: &str) {
        for (row, left) in COUNTS.iter().enumerate() {
            for (column, right) in COUNTS.iter().enumerate() {
                assert_eq!(
                    Some(put(*left, *right)),
                    table.get(row).and_then(|row| row.get(column)).copied(),
                    "{left:?} {what} {right:?}"
                );
            }
        }
    }

    /// The `+` table of `lang.md` 1.1, every pair, and an excused count
    /// that adds nothing to what stands beside it.
    #[test]
    fn counts_add_by_the_table() {
        use Count::{Excused, Many, One, Zero};
        let table = [
            [Zero, One, Many, Zero],
            [One, Many, Many, One],
            [Many, Many, Many, Many],
            [Zero, One, Many, Excused],
        ];
        check_table(table, |left, right| left + right, "+");
    }

    /// The `x` table of `lang.md` 1.1, every pair, and a tracked position,
    /// which counts as one that runs. An excused count stays excused in any
    /// position.
    #[test]
    fn a_count_in_a_position_multiplies_by_the_table() {
        use Count::{Excused, Many, One, Zero};
        let table = [
            [Zero, Zero, Zero, Zero],
            [Zero, One, Many, One],
            [Zero, Many, Many, Many],
            [Excused, Excused, Excused, Excused],
        ];
        for (row, count) in COUNTS.iter().enumerate() {
            for (column, class) in CLASSES.iter().enumerate() {
                assert_eq!(
                    Some(count.times(*class)),
                    table.get(row).and_then(|row| row.get(column)).copied(),
                    "{count:?} x {class:?}"
                );
            }
        }
    }

    /// The same table on two positions, every pair. A tracked position
    /// stays tracked inside one that runs once or is tracked, and is counted
    /// `*` inside one that is.
    #[test]
    fn classes_multiply_by_the_table() {
        let table = [
            [Class::Zero, Class::Zero, Class::Zero, Class::Zero],
            [Class::Zero, Class::One, Class::Many, Class::Tracked],
            [Class::Zero, Class::Many, Class::Many, Class::Many],
            [Class::Zero, Class::Tracked, Class::Many, Class::Tracked],
        ];
        for (row, left) in CLASSES.iter().enumerate() {
            for (column, right) in CLASSES.iter().enumerate() {
                assert_eq!(
                    Some(class_times(*left, *right)),
                    table.get(row).and_then(|row| row.get(column)).copied(),
                    "{left:?} x {right:?}"
                );
            }
        }
    }

    /// The table of `lang.md` 2.4, every pair: the rows are the class the
    /// value is held at, the columns the class of the field.
    #[test]
    fn a_field_is_held_by_the_table() {
        use Class::{Many, One, Tracked, Zero};
        let held = [Many, One, Tracked, Zero];
        let fields = [Many, One, Tracked, Zero];
        let table = [
            [Many, One, Tracked, Zero],
            [Many, One, Tracked, Zero],
            [Zero, Tracked, Tracked, Zero],
            [Zero, Zero, Zero, Zero],
        ];
        for (row, holder) in held.iter().enumerate() {
            for (column, field) in fields.iter().enumerate() {
                assert_eq!(
                    Some(held_in(*holder, *field)),
                    table.get(row).and_then(|row| row.get(column)).copied(),
                    "a field of class {field:?} in a value held {holder:?}"
                );
            }
        }
    }

    /// A use in an erased position counts 0, and one in a position that runs
    /// or is tracked counts 1 (`lang.md` 1.1).
    #[test]
    fn one_use_at_a_scale_is_the_row_of_one() {
        assert_eq!(Count::of(Class::Zero), Count::Zero);
        assert_eq!(Count::of(Class::One), Count::One);
        assert_eq!(Count::of(Class::Many), Count::Many);
        assert_eq!(Count::of(Class::Tracked), Count::One);
    }

    /// What each limit takes, and an excused count that every limit takes.
    /// At most one takes what `ghost` and `linear` take together. A variable held
    /// `tracked` has the limit of one held at `linear`: it reaches exactly 1.
    #[test]
    fn a_variable_takes_the_counts_of_its_limit_and_no_other() {
        let fitting = [
            (Limit::Zero, [true, false, false, true]),
            (Limit::One, [false, true, false, true]),
            (Limit::AtMostOne, [true, true, false, true]),
            (Limit::Many, [true, true, true, true]),
        ];
        for (limit, row) in fitting {
            for (at, count) in COUNTS.iter().enumerate() {
                assert_eq!(
                    Some(count.fits(limit)),
                    row.get(at).copied(),
                    "{count:?} {limit:?}"
                );
            }
        }
    }

    /// A class is the limit of the same name.
    #[test]
    fn the_limit_of_a_class_is_that_class() {
        assert_eq!(Limit::from(Class::Zero), Limit::Zero);
        assert_eq!(Limit::from(Class::One), Limit::One);
        assert_eq!(Limit::from(Class::Many), Limit::Many);
        assert_eq!(Limit::from(Class::Tracked), Limit::One);
    }

    /// The join of `lang.md` 1.1 and 2.6: the same count stays, two that
    /// differ give `Many`, and an excused count is the other one.
    #[test]
    fn branches_that_agree_keep_their_count_and_others_give_many() {
        use Count::{Excused, Many, One, Zero};
        let table = [
            [Zero, Many, Many, Zero],
            [Many, One, Many, One],
            [Many, Many, Many, Many],
            [Zero, One, Many, Excused],
        ];
        check_table(table, Count::join, "join");
    }

    /// The greater of two counts, with an excused count below every other.
    #[test]
    fn the_greater_count_is_the_one_further_from_zero() {
        use Count::{Excused, Many, One, Zero};
        let table = [
            [Zero, One, Many, Zero],
            [One, One, Many, One],
            [Many, Many, Many, Many],
            [Zero, One, Many, Excused],
        ];
        check_table(table, Count::greater, "greater");
    }

    /// An excused count joined, added or compared with a use gives that use,
    /// with its place, and never a place of its own.
    #[test]
    fn an_excused_count_is_never_a_blame() {
        let excused = Uses {
            count: Count::Excused,
            first: None,
            blame: None,
        };
        let once = Uses::once(Count::One, Origin(4), &[]);
        for other in [&once, &Uses::none(), &excused] {
            assert_eq!(&excused.add(other), other);
            assert_eq!(&other.add(&excused), other);
            assert_eq!(&excused.join(other, Origin(1), Origin(2)), other);
            assert_eq!(&other.join(&excused, Origin(1), Origin(2)), other);
            assert_eq!(&excused.greater(other), other);
            assert_eq!(&other.greater(&excused), other);
        }
        assert_eq!(excused.times(Class::Many, &[]), excused);
    }

    /// A path that never returns excuses what it left unused and keeps what
    /// it used, at every node of the tree.
    #[test]
    fn excusing_a_tree_keeps_its_uses_and_excuses_the_rest() {
        let mut tree = Tree::new();
        assert!(tree.add_at(&[1], &use_at(Count::One, 3), 0).is_ok());
        let excused = tree
            .excused(0)
            .expect("a tree that shallow is not too deep");
        assert_eq!(excused.total_at(&[1]), Count::One);
        assert_eq!(excused.total_at(&[0]), Count::Excused);
        assert_eq!(excused.total_at(&[]), Count::Excused);
        assert!(Tree::new().excused(0).is_ok_and(|tree| tree.is_empty()));
        assert_eq!(Tree::new().excused(MAX_DEPTH), Err(CoreError::TooDeep));
        // Joined with a branch that returns, the excused tree gives way where
        // it used nothing and disagrees where it did.
        let mut other = Tree::new();
        assert!(other.add_at(&[0], &use_at(Count::One, 5), 0).is_ok());
        let joined = excused
            .combine(
                &other,
                How::Join {
                    left: Origin(10),
                    right: Origin(20),
                },
                0,
            )
            .expect("a tree that shallow is not too deep");
        assert_eq!(joined.total_at(&[0]), Count::One);
        assert_eq!(joined.total_at(&[1]), Count::Many);
        assert_eq!(joined.total_at(&[2]), Count::Zero);
    }

    // ---- the tree ----------------------------------------------------------

    fn use_at(count: Count, at: u32) -> Uses {
        Uses::once(count, Origin(at), &[])
    }

    /// The walk does not count in source order, so the two uses are told apart
    /// by their origins (`lang.md` 1.1).
    #[test]
    fn two_uses_put_the_error_at_the_later_origin_whichever_was_counted_first() {
        let late = use_at(Count::One, 7);
        let early = use_at(Count::One, 3);
        for (left, right) in [(&late, &early), (&early, &late)] {
            let both = left.add(right);
            assert_eq!(both.count, Count::Many);
            assert_eq!(both.first, Some(Origin(3)));
            assert_eq!(
                both.blame,
                Some(Blame {
                    at: Origin(7),
                    made: Made::Use,
                    related: vec![(Origin(3), "first use")],
                })
            );
        }
    }

    /// A use that is already too many on its own carries a note, and a later
    /// use keeps it.
    #[test]
    fn a_use_that_is_already_too_many_keeps_what_it_names() {
        let heavy = Uses::once(Count::Many, Origin(3), &[(Origin(9), "the note")]);
        let late = use_at(Count::One, 7);
        assert_eq!(
            late.add(&heavy).blame,
            Some(Blame {
                at: Origin(7),
                made: Made::Use,
                related: vec![(Origin(3), "first use"), (Origin(9), "the note")],
            })
        );
        // Regardless of order, the error stands at the later of the two all
        // the same.
        assert_eq!(heavy.add(&late).blame, late.add(&heavy).blame);
    }

    #[test]
    fn a_use_beside_nothing_at_all_stands_where_it_is() {
        let heavy = Uses::once(Count::Many, Origin(3), &[]);
        let none = Uses::none();
        assert_eq!(
            none.add(&heavy).blame,
            Some(Blame {
                at: Origin(3),
                made: Made::Use,
                related: Vec::new(),
            })
        );
        assert_eq!(heavy.add(&none).blame, none.add(&heavy).blame);
    }

    /// A count that two branches disagree on keeps that as what made it, even
    /// once something else stands beside it: the place is still the branch
    /// that does not use the value.
    #[test]
    fn what_made_a_count_too_many_follows_it() {
        let left = use_at(Count::One, 1);
        let right = Uses::none();
        let joined = left.join(&right, Origin(10), Origin(20));
        assert_eq!(
            joined.blame.as_ref().map(|blame| blame.made),
            Some(Made::Join)
        );
        let beside = Uses::none().add(&joined);
        assert_eq!(beside.blame.map(|blame| blame.made), Some(Made::Join));
        let twice = use_at(Count::One, 1).add(&use_at(Count::One, 2));
        assert_eq!(twice.blame.map(|blame| blame.made), Some(Made::Use));
    }

    /// A branch that uses the value once beside one that does not, with one
    /// more use before the `match`: the path of the first branch uses it twice,
    /// so the error stands at the later of those two uses, whichever side of
    /// the sum the `match` is on (`lang.md` 1.1).
    #[test]
    fn a_disagreement_beside_one_more_use_is_two_uses_on_the_path_that_used_it() {
        let joined = use_at(Count::One, 5).join(&Uses::none(), Origin(10), Origin(20));
        let before = use_at(Count::One, 3);
        for both in [joined.add(&before), before.add(&joined)] {
            assert_eq!(both.count, Count::Many);
            assert_eq!(
                both.blame,
                Some(Blame {
                    at: Origin(5),
                    made: Made::Use,
                    related: vec![(Origin(3), "first use")],
                })
            );
        }
        // A use after the branch is the later one.
        let after = use_at(Count::One, 7);
        assert_eq!(
            joined.add(&after).blame,
            Some(Blame {
                at: Origin(7),
                made: Made::Use,
                related: vec![(Origin(5), "first use")],
            })
        );
    }

    /// The count an error shows is the one on the path where it stands: the
    /// branch that does not use the value shows `Zero`, until that path uses
    /// it too.
    #[test]
    fn the_count_shown_is_the_one_where_the_error_stands() {
        let joined = use_at(Count::One, 5).join(&Uses::none(), Origin(10), Origin(20));
        assert_eq!(joined.count, Count::Many);
        assert_eq!(joined.shown(), Count::Zero);
        assert_eq!(Uses::none().add(&joined).shown(), Count::Zero);
        let heavy = use_at(Count::Many, 1);
        let beside = heavy.add(&joined);
        assert_eq!(beside.shown(), Count::Many);
        let twice = use_at(Count::One, 1).add(&use_at(Count::One, 2));
        assert_eq!(twice.shown(), Count::Many);
        let one_and_many = use_at(Count::One, 1).join(&heavy, Origin(10), Origin(20));
        assert_eq!(one_and_many.shown(), Count::Many);
    }

    #[test]
    fn a_use_of_the_whole_is_a_use_of_every_field() {
        let mut tree = Tree::new();
        assert!(tree.add_at(&[], &use_at(Count::One, 1), 0).is_ok());
        assert_eq!(tree.total_at(&[]), Count::One);
        assert_eq!(tree.total_at(&[3]), Count::One);
        assert_eq!(tree.total_at(&[3, 7]), Count::One);
    }

    #[test]
    fn a_use_of_a_path_reaches_that_path_and_no_other() {
        let mut tree = Tree::new();
        assert!(tree.add_at(&[1], &use_at(Count::One, 1), 0).is_ok());
        assert_eq!(tree.total_at(&[1]), Count::One);
        assert_eq!(tree.total_at(&[0]), Count::Zero);
        assert_eq!(tree.total_at(&[]), Count::Zero);
    }

    #[test]
    fn the_whole_and_then_one_field_add_up_on_that_field() {
        let mut tree = Tree::new();
        assert!(tree.add_at(&[], &use_at(Count::One, 1), 0).is_ok());
        assert!(tree.add_at(&[1], &use_at(Count::One, 2), 0).is_ok());
        assert_eq!(tree.total_at(&[1]), Count::Many);
        assert_eq!(tree.total_at(&[0]), Count::One);
        // The error of the field stands at the second use and names the first.
        let blame = tree.field(1).and_then(|tree| tree.rest().blame.clone());
        assert_eq!(
            blame,
            Some(Blame {
                at: Origin(2),
                made: Made::Use,
                related: vec![(Origin(1), "first use")],
            })
        );
    }

    #[test]
    fn a_field_met_after_a_whole_use_keeps_that_use() {
        let mut tree = Tree::new();
        assert!(tree.add_at(&[], &use_at(Count::One, 1), 0).is_ok());
        assert!(tree.add_at(&[2], &use_at(Count::Zero, 2), 0).is_ok());
        assert_eq!(tree.total_at(&[2]), Count::One);
    }

    #[test]
    fn fields_stay_in_order_whatever_order_they_were_met_in() {
        let mut tree = Tree::new();
        for field in [3u32, 0, 2] {
            assert!(tree.add_at(&[field], &use_at(Count::One, 1), 0).is_ok());
        }
        let numbers: Vec<u32> = tree.fields().iter().map(|(number, _)| *number).collect();
        assert_eq!(numbers, vec![0, 2, 3]);
    }

    #[test]
    fn scaling_a_tree_scales_every_node_of_it() {
        let mut tree = Tree::new();
        assert!(tree.add_at(&[0], &use_at(Count::One, 1), 0).is_ok());
        assert!(tree.add_at(&[], &use_at(Count::One, 2), 0).is_ok());
        let erased = tree.times(Class::Zero, &[], 0);
        assert_eq!(erased.map(|tree| tree.total_at(&[0])), Ok(Count::Zero));
        let mut once = Tree::new();
        assert!(once.add_at(&[0], &use_at(Count::One, 1), 0).is_ok());
        let many = once.times(Class::Many, &[(Origin(9), "the note")], 0);
        let many = many.expect("a tree that shallow is not too deep");
        assert_eq!(many.total_at(&[0]), Count::Many);
        assert_eq!(
            many.field(0).and_then(|tree| tree.rest().blame.clone()),
            Some(Blame {
                at: Origin(1),
                made: Made::Use,
                related: vec![(Origin(9), "the note")],
            })
        );
        // A tracked position leaves a use counted once as it is, with no
        // blame of its own.
        let tracked = once.times(Class::Tracked, &[(Origin(9), "the note")], 0);
        let tracked = tracked.expect("a tree that shallow is not too deep");
        assert_eq!(tracked.total_at(&[0]), Count::One);
        assert_eq!(
            tracked.field(0).and_then(|tree| tree.rest().blame.clone()),
            None
        );
    }

    #[test]
    fn two_paths_of_one_run_add_up() {
        let mut left = Tree::new();
        assert!(left.add_at(&[0], &use_at(Count::One, 1), 0).is_ok());
        let mut right = Tree::new();
        assert!(right.add_at(&[0], &use_at(Count::One, 2), 0).is_ok());
        let both = left
            .combine(&right, How::Add, 0)
            .expect("a tree that shallow is not too deep");
        assert_eq!(both.total_at(&[0]), Count::Many);
        assert_eq!(both.total_at(&[1]), Count::Zero);
    }

    #[test]
    fn a_branch_that_uses_the_whole_and_one_that_uses_a_field_disagree_on_the_rest() {
        let mut whole = Tree::new();
        assert!(whole.add_at(&[], &use_at(Count::One, 1), 0).is_ok());
        let mut part = Tree::new();
        assert!(part.add_at(&[0], &use_at(Count::One, 2), 0).is_ok());
        let joined = whole
            .combine(
                &part,
                How::Join {
                    left: Origin(10),
                    right: Origin(20),
                },
                0,
            )
            .expect("a tree that shallow is not too deep");
        // The field both branches use agrees; every other field does not.
        assert_eq!(joined.total_at(&[0]), Count::One);
        assert_eq!(joined.total_at(&[1]), Count::Many);
        assert_eq!(
            joined.rest().blame.clone(),
            Some(Blame {
                at: Origin(20),
                made: Made::Join,
                related: vec![(Origin(1), "used here")],
            })
        );
    }

    #[test]
    fn the_greater_of_two_trees_keeps_the_used_one() {
        let mut used = Tree::new();
        assert!(used.add_at(&[], &use_at(Count::One, 1), 0).is_ok());
        let joined = used
            .combine(&Tree::new(), How::Greater, 0)
            .expect("a tree that shallow is not too deep");
        assert_eq!(joined.total_at(&[]), Count::One);
    }

    #[test]
    fn every_tree_operation_stops_at_the_depth_limit() {
        let tree = Tree::new();
        assert_eq!(
            tree.times(Class::One, &[], MAX_DEPTH),
            Err(CoreError::TooDeep)
        );
        assert_eq!(
            tree.combine(&tree, How::Add, MAX_DEPTH),
            Err(CoreError::TooDeep)
        );
        assert_eq!(
            Tree::new().add_at(&[], &Uses::none(), MAX_DEPTH),
            Err(CoreError::TooDeep)
        );
    }

    #[test]
    fn every_count_has_words() {
        assert_eq!(Count::Zero.text(), "0 times");
        assert_eq!(Count::One.text(), "once");
        assert_eq!(Count::Many.text(), "more than once");
        assert_eq!(
            Count::Excused.text(),
            "0 times, on a path that never returns"
        );
    }
}
