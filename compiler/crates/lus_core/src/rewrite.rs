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

use std::sync::Mutex;

use crate::ids::{CtorId, GlobalId, IdMap, Ix, TermId};
use crate::integer::IntegerType;
use crate::library::Known;
use crate::nat::BigUint;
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

/// A global the lemma of a rule reaches, through its type, its body `body`
/// and the types and bodies of what they name, that a proof of the rule may
/// not rest on: one declared after the lemma, or a definition whose body is
/// not written yet, which could name one (`lang.md` 1.5). A body set once
/// stays, so what the lemma reaches now is all it ever reaches.
///
/// # Cost
///
/// One walk of each distinct term the lemma reaches, and of the parameters
/// and constructors of each type it reaches; a set of what is seen.
///
/// # Mirrors
///
/// `lus_kernel::rewrite::reaches_after` checks the same, from `lang.md` 1.5.
pub fn reached_after(
    signature: &Signature,
    store: &TermStore,
    lemma: GlobalId,
    body: TermId,
) -> Result<Option<GlobalId>, crate::error::CoreError> {
    use crate::ids::IdSet;
    let decl = signature
        .global(lemma)
        .ok_or(crate::error::CoreError::BadId)?;
    let mut todo = vec![decl.ty, body];
    let mut seen: IdSet<TermId> = IdSet::default();
    let mut globals: IdSet<GlobalId> = IdSet::default();
    globals.insert(lemma);
    let mut formers: IdSet<crate::ids::TypeConId> = IdSet::default();
    let mut telescopes = Vec::new();
    while let Some(term) = todo.pop() {
        if !seen.insert(term) {
            continue;
        }
        let node = store.term(term).ok_or(crate::error::CoreError::BadId)?;
        let former = match node {
            Term::Global(id, ..) if globals.insert(id) => {
                let reached = signature.global(id).ok_or(crate::error::CoreError::BadId)?;
                let body = reached.body();
                if id.index() > lemma.index() || (reached.kind == GlobalKind::Def && body.is_none())
                {
                    return Ok(Some(id));
                }
                todo.push(reached.ty);
                todo.extend(body);
                None
            }
            Term::TypeCon(former, ..) => Some(former),
            Term::Ctor(ctor, ..) => signature.ctor(ctor).map(|ctor| ctor.type_con),
            _ => None,
        };
        if let Some(former) = former.filter(|former| formers.insert(*former))
            && let Some(decl) = signature.type_con(former)
        {
            telescopes.extend([decl.own_params, decl.own_indices]);
            for ctor in &decl.ctors {
                if let Some(ctor) = signature.ctor(*ctor) {
                    telescopes.push(ctor.own_fields);
                    todo.extend(store.terms(ctor.own_result_indices));
                }
            }
        }
        for telescope in telescopes.drain(..) {
            for binder in store.telescope(telescope).unwrap_or_default() {
                todo.push(binder.ty);
                todo.extend(binder.default);
            }
        }
        crate::children::each_child(store, signature, node, &mut |child| todo.push(child.term))?;
    }
    Ok(None)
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

/// The rules of a signature by the head of their left side, read off its
/// globals as the checker asks: a cache the signature holds, emptied where a
/// type or a body changes, so it never outlives what it read.
#[derive(Default)]
pub struct Index(Mutex<Table>);

impl Clone for Index {
    fn clone(&self) -> Self {
        Index(Mutex::new(self.table().clone()))
    }
}

/// The globals below `scanned` were read, and those of `waiting` state a
/// rule and had no body yet when they were.
#[derive(Clone, Default)]
struct Table {
    scanned: u32,
    rules: IdMap<GlobalId, Vec<Rule>>,
    waiting: Vec<GlobalId>,
}

impl Index {
    fn table(&self) -> std::sync::MutexGuard<'_, Table> {
        self.0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Empties the cache: the next question reads every global again.
    ///
    /// # Cost
    ///
    /// The drop of the table.
    pub(crate) fn forget(&mut self) {
        *self
            .0
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner) = Table::default();
    }

    /// The rules whose left side calls `head`.
    ///
    /// # Cost
    ///
    /// A read of each global added since the last question, and of each that
    /// stated a rule and waited for its body; then one look in the table.
    pub(crate) fn at(&self, signature: &Signature, store: &TermStore, head: GlobalId) -> Vec<Rule> {
        let mut table = self.table();
        let count = signature.global_count();
        for index in table.scanned..count {
            let id = GlobalId::new(index);
            if stated(signature, store, id).is_some() {
                table.waiting.push(id);
            }
        }
        table.scanned = count;
        let Table { rules, waiting, .. } = &mut *table;
        waiting.retain(|id| match rule_of(signature, store, *id) {
            Some(rule) => {
                rules.entry(rule.head).or_default().push(rule);
                false
            }
            None => true,
        });
        rules.get(&head).cloned().unwrap_or_default()
    }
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
        Some(Term::Nat(_)) | Some(Term::Ctor(_, ..)) => true,
        Some(Term::App(callee, args)) => {
            matches!(
                store.term(callee),
                Some(Term::Ctor(_, ..) | Term::Global(..))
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

/// A first-order term of a rule, as the order and the overlap read it.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Shape {
    Var(u32),
    /// A head with its arguments.
    Node(Head, Vec<Shape>),
}

/// The head of a node of a [`Shape`].
#[derive(Clone, PartialEq, Eq, Debug)]
enum Head {
    /// A global, by its index.
    Global(u32),
    /// A constructor.
    Ctor(CtorId),
    /// A closed `Natural`, which is `.Zero` or `.Successor` of the number
    /// before it to a pattern (`lang.md` 2.11).
    Nat(BigUint),
    /// A machine integer, with its type and its bits.
    Integer(IntegerType, u64),
}

impl Head {
    /// The place of the head in the precedence of the order: a global by its
    /// index, and a constructor or a literal below every global, as `None`.
    fn rank(&self) -> Option<u32> {
        match self {
            Head::Global(index) => Some(*index),
            Head::Ctor(_) | Head::Nat(_) | Head::Integer(..) => None,
        }
    }
}

fn shape(store: &TermStore, term: TermId) -> Option<Shape> {
    Some(match store.term(term)? {
        Term::Var(Ix(ix)) => Shape::Var(ix),
        Term::Nat(id) => Shape::Node(Head::Nat(store.nat(id)?.clone()), Vec::new()),
        Term::Ctor(ctor, ..) => Shape::Node(Head::Ctor(ctor), Vec::new()),
        Term::Integer(ty, bits) => Shape::Node(Head::Integer(ty, bits), Vec::new()),
        Term::Global(id, ..) => Shape::Node(Head::Global(id.index()), Vec::new()),
        Term::App(callee, args) => {
            let head = match store.term(callee)? {
                Term::Global(id, ..) => Head::Global(id.index()),
                Term::Ctor(ctor, ..) => Head::Ctor(ctor),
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
            let above = match (head.rank(), other.rank()) {
                (Some(one), Some(two)) => one > two,
                (Some(_), None) => true,
                (None, _) => false,
            };
            if above {
                return theirs.iter().all(|arg| greater(left, arg));
            }
            head.rank() == other.rank() && multiset_greater(args, theirs)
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

/// Whether two patterns, their variables apart, match one term. Two
/// different constructors match none, and a closed `Natural` matches `.Zero`
/// or `.Successor` of a pattern as the constructors it is written with
/// (`lang.md` 2.11): `naturals` are the constructors `.Zero` and
/// `.Successor` of the prelude, where it has them.
fn unify(one: &Shape, other: &Shape, naturals: Option<(CtorId, CtorId)>) -> bool {
    match (one, other) {
        (Shape::Var(_), _) | (_, Shape::Var(_)) => true,
        (Shape::Node(Head::Nat(number), xs), Shape::Node(Head::Ctor(ctor), ys))
        | (Shape::Node(Head::Ctor(ctor), ys), Shape::Node(Head::Nat(number), xs)) => {
            let Some((zero, successor)) = naturals else {
                return false;
            };
            match (xs.as_slice(), ys.as_slice()) {
                ([], []) => *ctor == zero && *number == BigUint::ZERO,
                ([], [inner]) if *ctor == successor && *number > BigUint::ZERO => {
                    let before = Shape::Node(Head::Nat(number - 1u32), Vec::new());
                    unify(&before, inner, naturals)
                }
                _ => false,
            }
        }
        (Shape::Node(a, xs), Shape::Node(b, ys)) => {
            a == b && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| unify(x, y, naturals))
        }
    }
}

/// The calls inside a pattern, below its root.
fn inner_heads(term: &Shape, out: &mut Vec<u32>) {
    if let Shape::Node(_, args) = term {
        for arg in args {
            if let Shape::Node(Head::Global(head), _) = arg {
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
    let builtins = signature.builtins();
    let naturals = builtins
        .ctor(Known::PreludeNaturalZero)
        .zip(builtins.ctor(Known::PreludeNaturalSuccessor));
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
        if unify(&mine, &theirs, naturals)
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
