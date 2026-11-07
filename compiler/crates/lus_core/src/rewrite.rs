//! Rules of computation (`lang.md` 1.5): a lemma whose result is
//! `Computes(lhs, rhs)` of the prelude, proved as any lemma is, makes
//! conversion read a value that matches `lhs` as the `rhs` at the values
//! the match binds.
//!
//! `lhs` is a call of a definition with a body whose arguments are
//! patterns: a parameter of the lemma, a constructor or a call of a
//! definition applied to patterns, or a literal number; every parameter of
//! the lemma stands in it. The proof makes each rule a true equation, so
//! conversion stays sound whatever the rules are. What the checker asks of
//! a rule is what keeps conversion a decision: that it ends, by a recursive
//! path order whose precedence is the order of the definitions, and that it
//! is confluent: its pattern overlaps no other rule's, and where an
//! instance of it also computes by the definitions, its parameters split
//! into constructors, the two results convert.

use std::cell::RefCell;

use crate::ids::{GlobalId, IdMap, Ix, TermId};
use crate::library::Known;
use crate::signature::{GlobalKind, Signature};
use crate::store::TermStore;
use crate::term::Term;

/// A rule: the lemma, the head of its left side, how many parameters the
/// lemma has, and its two sides, terms under those parameters.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rule {
    /// The lemma that proves it.
    pub lemma: GlobalId,
    /// The definition its left side calls.
    pub head: GlobalId,
    /// The parameters of the lemma: the variables of the rule.
    pub binders: u32,
    /// The left side, a pattern.
    pub lhs: TermId,
    /// The right side.
    pub rhs: TermId,
}

/// The rule a global states, where its type is a function to `Computes`
/// whose left side is a call of a definition with a body. Only a definition
/// with a body states a rule: an `external` or an `axiom` proves nothing.
///
/// # Cost
///
/// A few reads of the store: the type's telescope and its result.
pub fn rule_of(signature: &Signature, store: &TermStore, id: GlobalId) -> Option<Rule> {
    signature.global(id)?.body()?;
    stated(signature, store, id)
}

/// The rule a definition states by its type, whether or not it has its body
/// yet: what the checker checks before the rule holds.
///
/// # Cost
///
/// As [`rule_of`].
pub fn stated(signature: &Signature, store: &TermStore, id: GlobalId) -> Option<Rule> {
    let computes = signature.builtins().global(Known::PreludeComputes)?;
    let decl = signature.global(id)?;
    if decl.kind != GlobalKind::Def || id == computes {
        return None;
    }
    let (binders, result) = match store.term(decl.ty)? {
        Term::Pi(telescope, result, _) => (store.telescope_len(telescope), result),
        _ => (0, decl.ty),
    };
    let Term::App(callee, args) = store.term(result)? else {
        return None;
    };
    if !matches!(store.term(callee)?, Term::Global(id, _) if id == computes) {
        return None;
    }
    let [_, lhs, rhs] = store.terms(args) else {
        return None;
    };
    let head = head_of(store, *lhs)?;
    Some(Rule {
        lemma: id,
        head,
        binders,
        lhs: *lhs,
        rhs: *rhs,
    })
}

/// The global a term calls, where it is a call of one.
fn head_of(store: &TermStore, term: TermId) -> Option<GlobalId> {
    match store.term(term)? {
        Term::App(callee, _) => match store.term(callee)? {
            Term::Global(id, ..) => Some(id),
            _ => None,
        },
        _ => None,
    }
}

thread_local! {
    /// The rules of the signature last read, by the head of their left side.
    static TABLE: RefCell<Table> = RefCell::new(Table::default());
    /// The rule whose pairs are being checked: it holds there, at the
    /// smaller instances its pairs compute to, and nowhere else.
    static CANDIDATE: RefCell<Option<Rule>> = const { RefCell::new(None) };
}

/// The rules of one signature, read as it grows: the globals below
/// `scanned` were read, and those of `waiting` state a rule and had no body
/// yet when they were.
#[derive(Default)]
struct Table {
    address: usize,
    scanned: u32,
    rules: IdMap<GlobalId, Vec<Rule>>,
    waiting: Vec<GlobalId>,
}

impl Table {
    /// Reads what the signature gained since the last reading: the globals
    /// added, and the bodies of those that waited for one.
    fn update(&mut self, signature: &Signature, store: &TermStore) {
        let address = signature as *const Signature as usize;
        let count = signature.global_count();
        if self.address != address || count < self.scanned {
            *self = Table {
                address,
                ..Table::default()
            };
        }
        for index in self.scanned..count {
            let id = GlobalId::new(index);
            if stated(signature, store, id).is_some() {
                self.waiting.push(id);
            }
        }
        self.scanned = count;
        let rules = &mut self.rules;
        self.waiting
            .retain(|id| match rule_of(signature, store, *id) {
                Some(rule) => {
                    rules.entry(rule.head).or_default().push(rule);
                    false
                }
                None => true,
            });
    }
}

/// Runs `work` with `rule` read as a rule, as the check of its own pairs
/// needs: an instance of its left side split at a constructor computes to
/// smaller instances of it, which the rule reads, and termination makes
/// that an induction.
///
/// # Called by
///
/// `lus_elab::rewrite::check`.
pub fn while_checking<T>(rule: Rule, work: impl FnOnce() -> T) -> T {
    let before = CANDIDATE.with(|slot| slot.borrow_mut().replace(rule));
    let made = work();
    CANDIDATE.with(|slot| *slot.borrow_mut() = before);
    made
}

/// The rules whose left side calls `head`, below `before` where it is given:
/// the rules of the definitions checked before the one that asks.
///
/// # Cost
///
/// One look in a table kept for the signature; a read of each global added
/// since the last call, and of each that stated a rule and waited for its
/// body.
pub fn rules_for(
    signature: &Signature,
    store: &TermStore,
    head: GlobalId,
    before: Option<GlobalId>,
) -> Vec<Rule> {
    TABLE.with(|table| {
        let mut table = table.borrow_mut();
        table.update(signature, store);
        let mut found: Vec<Rule> = table
            .rules
            .get(&head)
            .map(|rules| {
                rules
                    .iter()
                    .filter(|rule| before.is_none_or(|limit| rule.lemma.index() < limit.index()))
                    .copied()
                    .collect()
            })
            .unwrap_or_default();
        if let Some(rule) = CANDIDATE.with(|slot| *slot.borrow())
            && rule.head == head
            && !found.contains(&rule)
        {
            found.push(rule);
        }
        found
    })
}

/// Whether some rule has its left side at `head`: what a caller asks before
/// it tries to match.
///
/// # Cost
///
/// That of [`rules_for`].
pub fn has_rules(signature: &Signature, store: &TermStore, head: GlobalId) -> bool {
    let candidate = CANDIDATE.with(|slot| slot.borrow().is_some_and(|rule| rule.head == head));
    candidate
        || TABLE.with(|table| {
            let mut table = table.borrow_mut();
            table.update(signature, store);
            table.rules.contains_key(&head)
        })
}

/// Why a lemma whose result is `Computes` is no rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    /// Its left side is no call of a definition with patterns for arguments,
    /// or names a parameter in no pattern.
    NoPattern,
    /// Its right side is not below its left side in the order of the rules:
    /// it might not end.
    MayNotEnd,
    /// Its left side overlaps the left side of another rule, at its root or
    /// inside it.
    Overlaps(GlobalId),
}

/// Whether a term of the left side is a pattern over `binders` variables,
/// and which variables it names, set in `seen`.
fn pattern(store: &TermStore, term: TermId, binders: u32, seen: &mut [bool]) -> bool {
    match store.term(term) {
        Some(Term::Var(Ix(ix))) if ix < binders => {
            if let Some(slot) = seen.get_mut((binders - 1 - ix) as usize) {
                *slot = true;
            }
            true
        }
        Some(Term::Nat(_)) | Some(Term::Ctor(_)) => true,
        Some(Term::App(callee, args)) => {
            matches!(
                store.term(callee),
                Some(Term::Ctor(_) | Term::Global(_, ..))
            ) && store
                .terms(args)
                .iter()
                .all(|arg| pattern(store, *arg, binders, seen))
        }
        _ => false,
    }
}

/// The left side is a pattern over every parameter of the lemma.
///
/// # Cost
///
/// One walk of the left side.
pub fn is_pattern(store: &TermStore, rule: &Rule) -> bool {
    let mut seen = vec![false; rule.binders as usize];
    let Some(Term::App(_, args)) = store.term(rule.lhs) else {
        return false;
    };
    store
        .terms(args)
        .iter()
        .all(|arg| pattern(store, *arg, rule.binders, &mut seen))
        && seen.iter().all(|named| *named)
}

/// A first-order term of a rule, as the order reads it.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Shape {
    Var(u32),
    /// A global, by its index, or a constructor or a literal below every
    /// global, as `None`, with its arguments.
    Node(Option<u32>, Vec<Shape>),
}

fn shape(store: &TermStore, term: TermId) -> Option<Shape> {
    Some(match store.term(term)? {
        Term::Var(Ix(ix)) => Shape::Var(ix),
        Term::Nat(_) | Term::Ctor(_) | Term::Integer(..) => Shape::Node(None, Vec::new()),
        Term::Global(id, ..) => Shape::Node(Some(id.index()), Vec::new()),
        Term::App(callee, args) => {
            let head = match store.term(callee)? {
                Term::Global(id, ..) => Some(id.index()),
                Term::Ctor(_) => None,
                _ => return None,
            };
            let args = store
                .terms(args)
                .iter()
                .map(|arg| shape(store, *arg))
                .collect::<Option<Vec<_>>>()?;
            Shape::Node(head, args)
        }
        _ => return None,
    })
}

fn occurs(var: u32, term: &Shape) -> bool {
    match term {
        Shape::Var(other) => *other == var,
        Shape::Node(_, args) => args.iter().any(|arg| occurs(var, arg)),
    }
}

/// `left > right` in the recursive path order with multiset status, whose
/// precedence puts a global defined later above one defined earlier, and
/// constructors and literals below every global.
fn greater(left: &Shape, right: &Shape) -> bool {
    let Shape::Node(head, args) = left else {
        return false;
    };
    if args.iter().any(|arg| arg == right || greater(arg, right)) {
        return true;
    }
    match right {
        Shape::Var(var) => occurs(*var, left),
        Shape::Node(other, theirs) => {
            let above = match (head, other) {
                (Some(one), Some(two)) => one > two,
                (Some(_), None) => true,
                (None, _) => false,
            };
            if above {
                return theirs.iter().all(|arg| greater(left, arg));
            }
            head == other && multiset_greater(args, theirs)
        }
    }
}

/// The multiset extension of the order: what is left of `left` once the
/// common items are taken out is not empty and covers each item left of
/// `right`.
fn multiset_greater(left: &[Shape], right: &[Shape]) -> bool {
    let mut mine: Vec<&Shape> = left.iter().collect();
    let mut theirs: Vec<&Shape> = Vec::new();
    for item in right {
        match mine.iter().position(|other| *other == item) {
            Some(place) => {
                mine.remove(place);
            }
            None => theirs.push(item),
        }
    }
    !mine.is_empty()
        && theirs
            .iter()
            .all(|item| mine.iter().any(|big| greater(big, item)))
}

/// Whether the right side of a rule is below its left side in the order,
/// so that rewriting with the rules and computing ends.
///
/// # Cost
///
/// One walk of each side, and the comparisons of the order, polynomial in
/// their sizes.
pub fn ends(store: &TermStore, rule: &Rule) -> bool {
    match (shape(store, rule.lhs), shape(store, rule.rhs)) {
        (Some(left), Some(right)) => greater(&left, &right),
        _ => false,
    }
}

/// Whether two patterns, their variables apart, match one term.
fn unify(one: &Shape, other: &Shape) -> bool {
    match (one, other) {
        (Shape::Var(_), _) | (_, Shape::Var(_)) => true,
        (Shape::Node(a, xs), Shape::Node(b, ys)) => {
            a == b && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| unify(x, y))
        }
    }
}

/// The calls inside a pattern, below its root.
fn inner_heads(term: &Shape, out: &mut Vec<u32>) {
    if let Shape::Node(_, args) = term {
        for arg in args {
            if let Shape::Node(Some(head), _) = arg {
                out.push(*head);
            }
            inner_heads(arg, out);
        }
    }
}

/// A rule another rule's left side overlaps, at the root or inside: the
/// pairs that a joining of results would have to settle, which the rules
/// leave out.
///
/// # Cost
///
/// One comparison with each rule of the program.
pub fn overlap(signature: &Signature, store: &TermStore, rule: &Rule) -> Option<GlobalId> {
    let mine = shape(store, rule.lhs)?;
    let mut inside = Vec::new();
    inner_heads(&mine, &mut inside);
    for index in 0..signature.global_count() {
        let id = GlobalId::new(index);
        if id == rule.lemma {
            continue;
        }
        let Some(other) = rule_of(signature, store, id) else {
            continue;
        };
        let Some(theirs) = shape(store, other.lhs) else {
            continue;
        };
        let mut their_inside = Vec::new();
        inner_heads(&theirs, &mut their_inside);
        if unify(&mine, &theirs)
            || inside.contains(&(other.head.index()))
            || their_inside.contains(&(rule.head.index()))
        {
            return Some(id);
        }
    }
    None
}

/// What the checker asks of a rule but its pairs with the definitions:
/// that it is a pattern, ends and overlaps no other rule.
///
/// # Cost
///
/// That of [`is_pattern`], [`ends`] and [`overlap`].
///
/// # Called by
///
/// `lus_elab::rewrite::check`.
pub fn refused(signature: &Signature, store: &TermStore, rule: &Rule) -> Option<Refused> {
    if !is_pattern(store, rule) {
        return Some(Refused::NoPattern);
    }
    if !ends(store, rule) {
        return Some(Refused::MayNotEnd);
    }
    overlap(signature, store, rule).map(Refused::Overlaps)
}
