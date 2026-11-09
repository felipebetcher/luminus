//! Proof terms from the congruence closure: `transitivity`, `symmetry` and `congruence` of the
//! prelude around the hypotheses and the decided leaves (`lang.md` 3.2).
//!
//! The closure of [`crate::closure`] works over a table of its own. This module
//! is the two ways between that table and the core. [`curry`] puts a value in:
//! it reads the value as it was written, numbers its head, and makes one
//! application node for each argument. [`proof`] reads an explanation back out
//! as a term the checker can type.
//!
//! A value goes in as far as it computes (`lang.md` 3.2: both sides are
//! brought to normal form first). A call of a definition whose unfolding is a
//! constructor or a literal is read as that: `append(cons(x, nil), rest)` is
//! `cons(x, append(nil, rest))`, and the inner call is `rest`. A call whose
//! unfolding is stuck stays the call as written, and each argument is a node
//! like any other. `natural_sum`, `truncated_difference` and `half` (`lang.md` 3.1) are recursive, so
//! over open variables they have no normal form at all, and a side such as
//! `shape(items, truncated_difference(natural(capacity), natural(count)))` read in full would never reach the
//! closure. Congruence then applies to `truncated_difference` as to any other function, and
//! what identifies two leaves is conversion (`lang.md` 3.2, "the closure
//! itself does not compute"), which is the checker's own answer and sees
//! through every definition.
//!
//! A value that computes deeper than the checker goes is an error here and
//! not a value cut short. The caller leaves it out, and when what is left
//! proves nothing it reads the whole run again into a [`Terms::folded`]
//! table, where every call stays as it was written, so that the goal and the
//! hypotheses are always read the same way.
//!
//! Congruence is taken only at the argument positions that nothing depends on
//! (`lang.md` 3.2), so the table of those positions is read once for each head,
//! off the telescope the signature holds. At every other position the
//! application node is made with `congruent: false`, and equal arguments there
//! merge nothing. A call that is no term is no function of its arguments
//! (rule 6 of `lang.md` 1.3), so congruence is taken at none of them.
//!
//! A field of a stuck value is read as the field applied to the value, so two
//! fields of two equal values are equal: `congruence` at `function (x) { x.f }`. It
//! is taken where the type of the field does not depend on the value; a field
//! whose type does is one leaf with its value.
//!
//! Nothing here is trusted. A term it builds has the type of its goal, and the
//! checker reads it like any other term.

use std::cell::OnceCell;
use std::collections::BTreeMap;

use lus_core::check::typing::{Locals, field_type_at, type_of_at};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::eval::{
    Cx, Unfolding, apply_spine, call_is_term, cells_of, eval_at, force_at, force_at_with,
};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote_at};
use lus_core::region::Region;
use lus_core::value::{Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};
use lus_term::children::children;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{
    CtorId, GlobalId, Ix, Lvl, Mark, Name, Origin, TelescopeId, TermId, TypeConId,
};
use lus_term::term::{Binder, Term, Written};

use crate::closure::{Closure, Node, Reason, Shape, Step};
use crate::{app, apply};
use lus_term::library;

// ---- the table between the closure and the core ------------------------------

/// What kind of head an application has, which is what says whether congruence
/// may be taken at its arguments (`lang.md` 3.2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum HeadKind {
    /// A definition, an `external` or an `axiom`.
    Global(GlobalId),
    /// A constructor.
    Ctor(CtorId),
    /// An inductive type former.
    TypeCon(TypeConId),
    /// Anything else: a variable, a field, a `match`, a function. Congruence is
    /// taken at none of its arguments.
    Opaque,
}

/// One head or leaf of the table: the value it stands for and, for each of its
/// argument positions, whether congruence may be taken there.
#[derive(Clone)]
struct Leaf<'r> {
    /// The value, so that the head can be written out again under one more
    /// binder when a family for `congruence` is built. A field has none: the core
    /// has no term for a field with no base.
    value: Option<Value<'r>>,
    /// Position by position, whether nothing depends on that argument.
    congruent: Vec<bool>,
    /// Position by position, whether its binder is a claim the result does
    /// not mention: its argument is any proof, so it is one node.
    claims: Vec<bool>,
    /// What [`dependent_calls`] reads of the head, where the type of one of
    /// its positions names an earlier one.
    dependent: Option<std::rc::Rc<Dependent>>,
    /// The field this head reads of its one argument, by its number and its
    /// name, when the head is a field.
    field: Option<(u32, Name)>,
    /// What kind of head it is, which says where the types of its arguments
    /// are declared.
    kind: HeadKind,
    /// The bucket of the index it is filed under.
    key: HeadKey,
}

/// What a head is filed under in the index of the table: the constant it is,
/// or the variable it reads, or neither. Two heads that are the same value
/// have the same key, so the head a new one is convertible with is most
/// often found in its own bucket.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum HeadKey {
    Global(GlobalId),
    Ctor(CtorId),
    TypeCon(TypeConId),
    Var(Lvl),
    Other,
}

impl HeadKey {
    /// The key of a head of this kind. A global, a constructor and a type
    /// former head are the bare constant, one per id; an opaque head is
    /// filed by the variable it reads, when it reads one.
    fn of<'r>(kind: HeadKind, head: &Value<'r>) -> HeadKey {
        match (kind, head) {
            (HeadKind::Global(id), _) => HeadKey::Global(id),
            (HeadKind::Ctor(id), _) => HeadKey::Ctor(id),
            (HeadKind::TypeCon(id), _) => HeadKey::TypeCon(id),
            (HeadKind::Opaque, Value::Rigid(Head::Var(level), _)) => HeadKey::Var(*level),
            (HeadKind::Opaque, _) => HeadKey::Other,
        }
    }
}

/// What a node of the closure stands for, when it stands for a whole term.
///
/// The term and the type are written the first time a proof reads them: a
/// proof reads few of the nodes a run curries, and typing each one as it
/// went in was a large part of the cost of currying.
#[derive(Clone)]
struct Known<'r> {
    /// The value, as the source wrote it.
    value: Value<'r>,
    /// That value written out in the scope the caller curried in.
    term: OnceCell<TermId>,
    /// Its type, in the same scope. `None` when the type could not be found,
    /// and then no proof is built about this node.
    ty: OnceCell<Option<TermId>>,
}

impl<'r> Known<'r> {
    /// A value whose term and type are not written yet.
    fn of(value: Value<'r>) -> Known<'r> {
        Known {
            value,
            term: OnceCell::new(),
            ty: OnceCell::new(),
        }
    }

    /// A value with the term it was evaluated from.
    fn written(value: Value<'r>, term: TermId) -> Known<'r> {
        Known {
            value,
            term: OnceCell::from(term),
            ty: OnceCell::new(),
        }
    }

    /// The term of the value under the `depth` binders of the table. The
    /// value names its binders by level, so the term is the same whenever
    /// it is written.
    fn term(&self, cx: &mut Cx<'r>, depth: Lvl) -> Result<TermId, CoreError> {
        if let Some(term) = self.term.get() {
            return Ok(*term);
        }
        let term = quote_at(cx, depth, &self.value, QuoteMode::Folded, 0)?;
        Ok(*self.term.get_or_init(|| term))
    }

    /// The type of the term, written under the same binders.
    fn ty(
        &self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        locals: &mut Locals<'r>,
        depth: Lvl,
    ) -> Result<Option<TermId>, CoreError> {
        if let Some(ty) = self.ty.get() {
            return Ok(*ty);
        }
        let term = self.term(cx, depth)?;
        let ty = type_term(cx, levels, locals, depth, term)?;
        Ok(*self.ty.get_or_init(|| ty))
    }
}

/// The table from the nodes of a [`Closure`] to the core values they stand for,
/// and back.
///
/// One table belongs to one scope: every value is curried under the same
/// binders, which is the scope of the hole being decided.
#[derive(Clone, Default)]
pub struct Terms<'r> {
    /// The binders every value of this table stands under.
    depth: Option<Lvl>,
    /// What each node stands for, by node number. A node that stands for part
    /// of a call has nothing here: the core has no partial application
    /// (`lang.md` 2.3), so such a node has no term of its own.
    known: Vec<Option<Known<'r>>>,
    /// Every head and leaf the table has numbered, in the order they were
    /// numbered. A new one takes the number of the one of these it is
    /// convertible with, and a number of its own when it is convertible with
    /// none. At most one is: each was numbered convertible with none before
    /// it.
    leaves: Vec<Leaf<'r>>,
    /// The numbers of the heads with a value, by their key, each list in the
    /// order of the numbers.
    index: BTreeMap<HeadKey, Vec<u32>>,
    /// Whether every value goes in as it was written, with no call read as
    /// what it computes to. One table is read one way throughout, so that two
    /// values of one run are never cut at different places.
    folded: bool,
    /// Whether congruence may be taken at a field of a variable, by the level
    /// of the variable and the numbers of the fields read on the way to it.
    /// The type of a variable is the same throughout the scope of the table,
    /// so the answer is read once.
    free_fields: BTreeMap<(Lvl, Vec<u32>), bool>,
    /// The head of the one node every proof of a claim stands for, once one
    /// was met.
    proof: Option<u32>,
}

impl<'r> Terms<'r> {
    /// An empty table.
    pub fn new() -> Terms<'r> {
        Terms::default()
    }

    /// An empty table that reads every value as it was written: a call stays
    /// the call, whatever it computes to. It is the reading that remains when
    /// computing a value of the run goes deeper than the checker does.
    pub fn folded() -> Terms<'r> {
        Terms {
            folded: true,
            ..Terms::default()
        }
    }

    /// Whether this table reads every value as it was written.
    pub fn is_folded(&self) -> bool {
        self.folded
    }

    /// The binders every value of this table stands under, once something has
    /// been curried into it.
    pub fn depth(&self) -> Option<Lvl> {
        self.depth
    }

    /// The core term a node stands for, in the scope of the table. A node that
    /// stands for a call short of its arguments has none.
    pub fn term(&self, cx: &mut Cx<'r>, node: Node) -> Result<Option<TermId>, CoreError> {
        match (self.at(node), self.depth) {
            (Some(known), Some(depth)) => known.term(cx, depth).map(Some),
            _ => Ok(None),
        }
    }

    /// The value a node stands for, as the source wrote it.
    pub fn value(&self, node: Node) -> Option<&Value<'r>> {
        self.at(node).map(|known| &known.value)
    }

    /// The type of the term a node stands for, in the scope of the table,
    /// typed under `locals`, which hold the binders of the table.
    pub fn ty(
        &self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        locals: &mut Locals<'r>,
        node: Node,
    ) -> Result<Option<TermId>, CoreError> {
        match (self.at(node), self.depth) {
            (Some(known), Some(depth)) => known.ty(cx, levels, locals, depth),
            _ => Ok(None),
        }
    }

    fn at(&self, node: Node) -> Option<&Known<'r>> {
        self.known.get(node.0 as usize)?.as_ref()
    }

    /// Whether congruence may be taken at argument `at` of the head numbered
    /// `leaf` (`lang.md` 3.2). A position the table says nothing about is one
    /// that something may depend on, so the answer is no.
    fn congruent(&self, leaf: u32, at: usize) -> bool {
        match self.leaves.get(leaf as usize) {
            Some(head) => head.congruent.get(at).copied().unwrap_or(false),
            None => false,
        }
    }

    /// Whether argument `at` of the head numbered `leaf` is a proof of a
    /// claim the result does not mention (`lang.md` 3.2).
    fn claim(&self, leaf: u32, at: usize) -> bool {
        self.leaves
            .get(leaf as usize)
            .and_then(|head| head.claims.get(at).copied())
            .unwrap_or(false)
    }

    /// What [`dependent_calls`] reads of the head numbered `leaf`, where it
    /// has a position whose type names an earlier one.
    fn dependent(&self, leaf: u32) -> Option<std::rc::Rc<Dependent>> {
        self.leaves.get(leaf as usize)?.dependent.clone()
    }

    /// Whether some head of the table has such a position.
    fn has_dependent(&self) -> bool {
        self.leaves.iter().any(|leaf| leaf.dependent.is_some())
    }

    /// Whether some argument of the head numbered `leaf` is a claim.
    fn has_claims(&self, leaf: u32) -> bool {
        self.leaves
            .get(leaf as usize)
            .is_some_and(|head| head.claims.contains(&true))
    }

    /// The one node every proof given for a claim stands for: two proofs of
    /// one claim are one value (`lang.md` 1.5), and the head says which
    /// claim.
    fn proof_node(&mut self, closure: &mut Closure) -> Node {
        let leaf = match self.proof {
            Some(leaf) => leaf,
            None => {
                let leaf = u32::try_from(self.leaves.len()).unwrap_or(u32::MAX);
                self.leaves.push(Leaf {
                    value: None,
                    congruent: Vec::new(),
                    claims: Vec::new(),
                    dependent: None,
                    field: None,
                    kind: HeadKind::Opaque,
                    key: HeadKey::Other,
                });
                self.proof = Some(leaf);
                leaf
            }
        };
        closure.node(Shape::Const(leaf))
    }

    /// The value of the head numbered `leaf`.
    fn head_value(&self, leaf: u32) -> Option<&Value<'r>> {
        self.leaves
            .get(leaf as usize)
            .and_then(|head| head.value.as_ref())
    }

    /// The field the head numbered `leaf` reads, when it is a field.
    fn field_of(&self, leaf: u32) -> Option<(u32, Name)> {
        self.leaves.get(leaf as usize).and_then(|head| head.field)
    }

    /// What kind of head the head numbered `leaf` is.
    fn kind_of(&self, leaf: u32) -> HeadKind {
        self.leaves
            .get(leaf as usize)
            .map_or(HeadKind::Opaque, |head| head.kind)
    }

    /// The number of the head that reads one field of its argument. Two
    /// bases that are equal have one type, so the number of the field says
    /// which field it is.
    fn field(&mut self, number: u32, name: Name) -> Result<u32, CoreError> {
        let known = self
            .leaves
            .iter()
            .position(|leaf| leaf.field.is_some_and(|(held, _)| held == number));
        if let Some(at) = known {
            return u32::try_from(at).map_err(|_| CoreError::BadId);
        }
        let at = u32::try_from(self.leaves.len()).map_err(|_| CoreError::BadId)?;
        self.leaves.push(Leaf {
            value: None,
            congruent: vec![true],
            claims: Vec::new(),
            dependent: None,
            field: Some((number, name)),
            kind: HeadKind::Opaque,
            key: HeadKey::Other,
        });
        Ok(at)
    }

    /// The number of a head or a leaf: the number of the one it is convertible
    /// with, or a new one. Conversion is the checker's own answer to whether
    /// two terms are the same (`lang.md` 3.2, "the closure itself does not
    /// compute"), so the table asks it rather than keeping a second reading of
    /// its own. The table of the congruent positions of a new head is read
    /// once, here.
    ///
    /// The heads filed under the key of this one are asked first, as an
    /// index of terms by their head symbol does, and the others after them.
    /// Since at most one head is convertible with it, the order changes
    /// only how many are asked, and a head that is new is asked of all.
    fn number(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        depth: Lvl,
        value: &Value<'r>,
        kind: HeadKind,
    ) -> Result<u32, CoreError> {
        let at = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let key = HeadKey::of(kind, value);
        // A global, a constructor and a type former head is the bare
        // constant, so the head filed under its key is this very value.
        if matches!(
            key,
            HeadKey::Global(_) | HeadKey::Ctor(_) | HeadKey::TypeCon(_)
        ) && let Some(&number) = self.index.get(&key).and_then(|numbers| numbers.first())
        {
            return Ok(number);
        }
        let own = self.index.get(&key).map_or(0, Vec::len);
        for place in 0..own {
            let number = self
                .index
                .get(&key)
                .and_then(|numbers| numbers.get(place).copied());
            if let Some(number) = number
                && self.converts(cx, levels, at, value, number)?
            {
                return Ok(number);
            }
        }
        for number in 0..self.leaves.len() {
            let number = u32::try_from(number).map_err(|_| CoreError::BadId)?;
            let filed_apart = self
                .leaves
                .get(number as usize)
                .is_some_and(|leaf| leaf.key != key);
            if filed_apart && self.converts(cx, levels, at, value, number)? {
                return Ok(number);
            }
        }
        let number = u32::try_from(self.leaves.len()).map_err(|_| CoreError::BadId)?;
        let positions = congruent_positions(cx, kind)?;
        self.leaves.push(Leaf {
            value: Some(*value),
            congruent: positions.congruent,
            claims: positions.carried,
            dependent: positions.dependent,
            field: None,
            kind,
            key,
        });
        self.index.entry(key).or_default().push(number);
        Ok(number)
    }

    /// Whether a value is convertible with the head numbered `number`. A
    /// field has no value, and is convertible with none.
    fn converts(
        &self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        at: ConvAt,
        value: &Value<'r>,
        number: u32,
    ) -> Result<bool, CoreError> {
        let Some(known) = self
            .leaves
            .get(number as usize)
            .and_then(|leaf| leaf.value.as_ref())
        else {
            return Ok(false);
        };
        if let (Some(mine), Some(theirs)) = (Bare::of(cx, value), Bare::of(cx, known))
            && !mine.meets(&theirs)
        {
            return Ok(false);
        }
        Ok(convert(cx, levels, at, value, known, &mut NoSolving)?.is_equal())
    }

    /// Writes down what a node stands for, the first time it is seen.
    fn record(&mut self, node: Node, known: Known<'r>) {
        if node == Node::NONE {
            return;
        }
        let at = node.0 as usize;
        if at >= self.known.len() {
            self.known.resize_with(at.saturating_add(1), || None);
        }
        if let Some(slot) = self.known.get_mut(at)
            && slot.is_none()
        {
            *slot = Some(known);
        }
    }
}

/// What a value is at its head, for a value that conversion compares by its
/// shape and nothing else: nothing unfolds it, applies it to fresh variables
/// or solves it on the way. Two such values of two shapes are never
/// convertible, so the table does not ask.
///
/// A function and a glued call are left out: conversion applies the one and
/// unfolds the other, and either may then meet any shape. So are a defined
/// variable, which it unfolds, an unknown, and a list given for an array,
/// which it reads as the list.
#[derive(PartialEq, Eq)]
enum Bare {
    Var(Lvl),
    Global(GlobalId),
    Decided,
    Form,
    Ctor(CtorId),
    TypeCon(TypeConId),
    Nat,
    Integer,
    Str,
    Tuple,
    TupleTy,
    Array,
    Pi,
    Sort,
}

impl Bare {
    fn of<'r>(cx: &Cx<'r>, value: &Value<'r>) -> Option<Bare> {
        match value {
            Value::Rigid(Head::Var(level), _) if cx.def(*level).is_none() => {
                Some(Bare::Var(*level))
            }
            // A call of a known global, such as an operation on numbers, is
            // computed when it is forced.
            Value::Rigid(Head::Global(id, ..), spine)
                if !matches!(spine.first(), Some(Elim::App(_))) =>
            {
                Some(Bare::Global(*id))
            }
            Value::Rigid(Head::Decided(_), _) => Some(Bare::Decided),
            Value::Rigid(Head::Form(form), _) if !matches!(**form, FormValue::Sized(..)) => {
                Some(Bare::Form)
            }
            Value::Ctor(id, _, ..) => Some(Bare::Ctor(*id)),
            Value::TypeCon(id, _, ..) => Some(Bare::TypeCon(*id)),
            Value::Nat(_) => Some(Bare::Nat),
            Value::Integer(..) => Some(Bare::Integer),
            Value::Str(_) => Some(Bare::Str),
            Value::Tuple(..) => Some(Bare::Tuple),
            Value::TupleTy(..) => Some(Bare::TupleTy),
            Value::Array(_) => Some(Bare::Array),
            Value::Pi(..) => Some(Bare::Pi),
            Value::Sort(..) => Some(Bare::Sort),
            _ => None,
        }
    }

    /// Whether conversion may find two values of these shapes equal. A
    /// number is equal to the constructors it stands for (`lang.md` 2.11).
    fn meets(&self, other: &Bare) -> bool {
        match (self, other) {
            (Bare::Nat, Bare::Ctor(_)) | (Bare::Ctor(_), Bare::Nat) => true,
            _ => self == other,
        }
    }
}

// ---- currying ----------------------------------------------------------------

/// Puts a value into the closure and gives the node it stands for.
///
/// The value is read as it was written, then split into a head and its
/// arguments; the head is a node of its own and each argument adds one
/// application node over the one before it. So `g(a, b)` and `g(a, c)` share
/// the node of `g` applied to `a`.
///
/// It takes the levels and the scope because the type of each term is read
/// here, once, and a proof term needs it later.
pub fn curry<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    closure: &mut Closure,
    terms: &mut Terms<'r>,
    value: &Value<'r>,
    depth: Lvl,
) -> Result<Node, CoreError> {
    match terms.depth {
        Some(already) if already != depth => return Err(CoreError::BadId),
        Some(_) => {}
        None => terms.depth = Some(depth),
    }
    let mut run = Currying {
        cx,
        levels,
        locals,
        depth,
    };
    run.node(closure, terms, value, 0)
}

/// What currying carries: the context to write in, the levels and the scope
/// that typing needs, and the binders every value stands under.
struct Currying<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    locals: &'a mut Locals<'r>,
    depth: Lvl,
}

impl<'r> Currying<'_, 'r> {
    /// One value, and then each of its arguments.
    fn node(
        &mut self,
        closure: &mut Closure,
        terms: &mut Terms<'r>,
        value: &Value<'r>,
        rec: u32,
    ) -> Result<Node, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        // Forcing stops at a glued call: it sees through solved metas and
        // defined variables, and leaves `truncated_difference(a, b)` the call the source wrote.
        // The call is then read as what it computes to, when that is a value.
        let forced = force_at_with(self.cx, *value, rec, Unfolding::No)?;
        // A repeat of a closed count is read as it is written: a long repeat
        // is never its cells (`lang.md` 2.11), and no atom of a goal needs
        // them one by one. `computed` gives such a repeat back as it is.
        let forced = if terms.folded {
            forced
        } else {
            computed(self.cx, forced, rec)?
        };
        // A field of a value is the field applied to the value, so two
        // fields of two equal values are equal (`lang.md` 3.2).
        if let Some((base, number, name)) = self.field(terms, &forced, rec)? {
            let leaf = terms.field(number, name)?;
            let head = closure.node(Shape::Const(leaf));
            let arg = self.node(closure, terms, &base, next)?;
            if head == Node::NONE || arg == Node::NONE {
                return Ok(Node::NONE);
            }
            let node = closure.node(Shape::Apply {
                fun: head,
                arg,
                congruent: true,
            });
            return Ok(self.recorded(terms, node, forced));
        }
        let (head, kind, args) = split(self.cx.region(), &forced);
        let leaf = terms.number(self.cx, self.levels, self.depth, &head, kind)?;
        // A call that is no term gives a new value each time (rule 6 of
        // `lang.md` 1.3): two of them with equal arguments are not one
        // value, so congruence is taken at none of its arguments.
        let term = match kind {
            HeadKind::Global(id) => call_is_term(self.cx, id, &args, rec)?,
            HeadKind::Ctor(_) | HeadKind::TypeCon(_) | HeadKind::Opaque => true,
        };
        let mut node = closure.node(Shape::Const(leaf));
        for (at, argument) in args.iter().enumerate() {
            if node == Node::NONE {
                return Ok(node);
            }
            let arg = match term && terms.claim(leaf, at) {
                true => terms.proof_node(closure),
                false => self.node(closure, terms, argument, next)?,
            };
            node = closure.node(Shape::Apply {
                fun: node,
                arg,
                congruent: term && terms.congruent(leaf, at),
            });
        }
        Ok(self.recorded(terms, node, forced))
    }

    /// Writes down the value a node stands for, the first time the node is
    /// seen. Its term and its type are written when a proof reads them.
    fn recorded(&mut self, terms: &mut Terms<'r>, node: Node, forced: Value<'r>) -> Node {
        if node != Node::NONE && terms.at(node).is_none() {
            terms.record(node, Known::of(forced));
        }
        node
    }

    /// A stuck value that is a field of another, as that other value and the
    /// field, when congruence may be taken there: the type of the field
    /// does not depend on the value it is a field of (`lang.md` 3.2), which
    /// is what `congruence` of the prelude asks of its function.
    ///
    /// It is read by changing the base and comparing: a type that is the
    /// same under a variable nothing else names does not mention the base.
    ///
    /// A field of a call of a definition that does not compute is read the
    /// same way: the base is the call as it is written, glued again to what
    /// it unfolds to, so that the closure reads it as any other call.
    fn field(
        &mut self,
        terms: &mut Terms<'r>,
        forced: &Value<'r>,
        rec: u32,
    ) -> Result<Option<(Value<'r>, u32, Name)>, CoreError> {
        let (number, name, base) = match forced {
            Value::Rigid(head, spine) => {
                let Some((Elim::Proj(number, name), before)) = spine.split_last() else {
                    return Ok(None);
                };
                (
                    number,
                    name,
                    Value::Rigid(*head, Spine::of(self.cx.region(), before)),
                )
            }
            Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => {
                let Some((Elim::Proj(number, name), before)) = spine.split_last() else {
                    return Ok(None);
                };
                let global = lus_core::make::add_global(self.cx, *id, Origin::CHECKER);
                let head = eval_at(self.cx, &Env::empty(), global, rec)?;
                let base = apply_spine(self.cx, head, Spine::of(self.cx.region(), before), rec)?;
                (number, name, base)
            }
            _ => return Ok(None),
        };
        let path = fields_of_a_variable(forced);
        if let Some(path) = &path
            && let Some(&free) = terms.free_fields.get(path)
        {
            return Ok(free.then_some((base, *number, *name)));
        }
        let free = self.free_field(&base, *number, rec)?;
        if let Some(path) = path {
            terms.free_fields.insert(path, free);
        }
        Ok(free.then_some((base, *number, *name)))
    }

    /// Whether the type of a field of a base does not depend on the base.
    fn free_field(&mut self, base: &Value<'r>, number: u32, rec: u32) -> Result<bool, CoreError> {
        let Ok(term) = quote_at(self.cx, self.depth, base, QuoteMode::Folded, rec) else {
            return Ok(false);
        };
        let Ok(base_ty) = type_of_at(self.cx, self.levels, self.locals, term, rec) else {
            return Ok(false);
        };
        let fresh = Value::var(self.depth);
        let (Ok((_, here)), Ok((_, there))) = (
            field_type_at(self.cx, base, &base_ty, number, rec),
            field_type_at(self.cx, &fresh, &base_ty, number, rec),
        ) else {
            return Ok(false);
        };
        let at = ConvAt {
            depth: Lvl(self.depth.0.saturating_add(1)),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        Ok(convert(self.cx, self.levels, at, &here, &there, &mut NoSolving)?.is_equal())
    }
}

/// The type of a term, written out under the `depth` binders of a table.
///
/// A term that has no type of its own leaves the node without one, and a
/// proof about that node is then not built: the search answers "not
/// decided" rather than a term whose type nothing can state. A term the
/// core could not read at all is another matter, and is reported.
fn type_term<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    depth: Lvl,
    term: TermId,
) -> Result<Option<TermId>, CoreError> {
    let ty = match type_of_at(cx, levels, locals, term, 0) {
        Ok(ty) => ty,
        Err(fault @ (CoreError::TooDeep | CoreError::Malformed)) => return Err(fault),
        // A call short of its arguments and a term the scope does not hold
        // have no type; that is an answer, not a fault.
        Err(_) => return Ok(None),
    };
    match quote_at(cx, depth, &ty, QuoteMode::Folded, 0) {
        Ok(term) => Ok(Some(term)),
        Err(fault @ (CoreError::TooDeep | CoreError::Malformed)) => Err(fault),
        Err(_) => Ok(None),
    }
}

/// A value that is fields of a variable, as the level of the variable and the
/// number of each field, the outermost last.
fn fields_of_a_variable<'r>(value: &Value<'r>) -> Option<(Lvl, Vec<u32>)> {
    let Value::Rigid(Head::Var(level), spine) = value else {
        return None;
    };
    let mut numbers = Vec::with_capacity(spine.len());
    for elim in spine.iter() {
        let Elim::Proj(number, _) = elim else {
            return None;
        };
        numbers.push(*number);
    }
    Some((*level, numbers))
}

/// How many unfoldings one value may take on its way to a constructor. A chain
/// of calls that each give the next one is short in any real program.
const MAX_UNFOLDINGS: u32 = 64;

/// How many calls the reading of one value applies before it is given up:
/// a limit of the compiler, as the depth is.
const MAX_CALLS: u64 = 1_000_000;

/// A glued call as what it computes to, one unfolding at a time
/// (`lang.md` 3.2).
///
/// A constructor, a type former, a literal, or a variable with no `match`
/// waiting on it is a value in normal form at its head, and it is what the
/// call is read as. A call that unfolds to another call is read again as that
/// one: `shape(items, spare)` is `append(contents(items), replicate(spare,
/// uninit))`. A `match` waiting on a call is read on with that call: `append(
/// contents(.Nil), spare)` is `spare`, since `contents(.Nil)` is `.Nil`.
/// Anything else is stuck, most often a `match` on an open variable: an open
/// recursive call has no finite normal form, so the last call of a definition
/// met on the way stays as it was written. A local function waiting for its
/// arguments is left as it is.
///
/// A call whose unfolding goes deeper than the checker does is an error and
/// not a value kept as written: the other values of the run may have been cut
/// at another place, and a goal read one way against hypotheses read another
/// way can fail where the folded reading of all of them decides it. The
/// caller leaves the value out, and reads the whole run again folded when
/// what is left proves nothing.
///
/// It is public so that the reading can be tested on its own.
pub fn computed<'r>(cx: &Cx<'r>, value: Value<'r>, rec: u32) -> Result<Value<'r>, CoreError> {
    // A `bitwise` is kept where it stands, as 3.1 keeps it (`lang.md` 3.1):
    // its body counts down a closed width, and each step names both
    // arguments twice, so what it unfolds to is a tree of `power_of_two` of the
    // width nodes.
    if let Value::Unfold(UnfoldHead::Global(id, ..), _, _) = &value
        && cx
            .signature()
            .builtins()
            .global(library::Known::PreludeBitwise)
            == Some(*id)
    {
        return Ok(value);
    }
    if kept_written(cx, &value) || cells_of(cx, &value, rec)?.is_some() {
        return Ok(value);
    }
    // A definition that calls itself twice at each step is not deep and
    // never ends, so the calls of one reading are counted too.
    let allowed = cx.work_left();
    let before = cx.set_work(allowed.min(MAX_CALLS));
    let read = computed_within(cx, value, rec);
    let spent = allowed.min(MAX_CALLS).saturating_sub(cx.work_left());
    cx.set_work(match before {
        u64::MAX => u64::MAX,
        left => left.saturating_sub(spent),
    });
    read
}

/// Whether a glued call is read as it is written and not unfolded: a
/// `to_bytes`, as the checker reads it everywhere (`lang.md` 3.5). A repeat
/// of a closed count, and writes over one, are read as written too, by
/// `cells_of`: unfolding them
/// gives one copy and a shorter repeat, and reading that on would walk every
/// cell (`lang.md` 2.11).
fn kept_written<'r>(cx: &Cx<'r>, value: &Value<'r>) -> bool {
    let to_bytes = cx
        .signature()
        .builtins()
        .global(library::Known::BytesToBytes);
    matches!(value, Value::Unfold(UnfoldHead::Global(id, ..), _, _)
        if to_bytes == Some(*id))
}

/// [`computed`], under the calls it is allowed.
fn computed_within<'r>(cx: &Cx<'r>, value: Value<'r>, rec: u32) -> Result<Value<'r>, CoreError> {
    // The last call of a definition met on the way, which is what stands for
    // the value when the way ends stuck. A global whose body is a local
    // function unfolds to a call of that function first, and such a call is
    // no head the closure can name, so it is passed through and never kept.
    let mut written = value;
    let mut current = value;
    for step in 0..MAX_UNFOLDINGS {
        let work = match &current {
            Value::Unfold(UnfoldHead::Global(..), _, work) => work,
            Value::Unfold(UnfoldHead::Fix(..), spine, work) if !spine.is_empty() => work,
            _ => return Ok(written),
        };
        let at = rec.saturating_add(step);
        let next = work.get(cx, at)?;
        let next = force_at_with(cx, next, at, Unfolding::No)?;
        match &next {
            Value::Ctor(..)
            | Value::TypeCon(..)
            | Value::Nat(_)
            | Value::Integer(..)
            | Value::Str(_) => return Ok(next),
            // A call as the source writes it has one list of arguments and
            // nothing waiting on it. A `match` waiting on a call is read on:
            // it is stuck only where that call is.
            Value::Unfold(UnfoldHead::Global(..), spine, _)
                if matches!(spine.as_slice(), [Elim::App(_)]) =>
            {
                if kept_written(cx, &next) || cells_of(cx, &next, at)?.is_some() {
                    return Ok(next);
                }
                written = next;
            }
            Value::Unfold(..) => {}
            Value::Rigid(Head::Var(_) | Head::Global(..), spine)
                if !spine.iter().any(|elim| matches!(elim, Elim::Match(..))) =>
            {
                return Ok(next);
            }
            _ => return Ok(written),
        }
        current = next;
    }
    Ok(written)
}

/// A value split into its head, what kind of head it is, and its arguments in
/// order.
///
/// A call carries every argument (`lang.md` 2.3), so the trailing calls of a
/// stuck value are one argument list. Anything the head is stuck on before
/// them, such as a field or a `match`, belongs to the head and is part of the
/// leaf.
fn split<'r>(region: &'r Region, forced: &Value<'r>) -> (Value<'r>, HeadKind, Vec<Value<'r>>) {
    match forced {
        // A call of a definition, kept as it was written. Its head alone has
        // no body to unfold, so it stands as a leaf like an `axiom` does, and
        // the whole call is `Global`: congruence may be taken at the positions
        // its telescope leaves free (`lang.md` 3.2).
        Value::Unfold(UnfoldHead::Global(id, levels), spine, _) => match spine.as_slice() {
            [Elim::App(args)] => (
                Value::Rigid(Head::Global(*id, *levels), Spine::new()),
                HeadKind::Global(*id),
                args.to_vec(),
            ),
            // Anything else waiting on the call of a definition, such as a
            // field of its result whose type depends on that result, is one
            // leaf (`lang.md` 3.2).
            _ => (*forced, HeadKind::Opaque, Vec::new()),
        },
        // A decided hole is one leaf with what it is applied to: two of them
        // are the same when their goals are, and the arguments of each are the
        // scope it was decided under, which says nothing (`lang.md` 3.1).
        Value::Rigid(Head::Decided(_), _) => (*forced, HeadKind::Opaque, Vec::new()),
        Value::Rigid(head, spine) => {
            let mut trailing = 0;
            for elim in spine.iter().rev() {
                match elim {
                    Elim::App(_) => trailing += 1,
                    _ => break,
                }
            }
            let cut = spine.len().saturating_sub(trailing);
            let mut args = Vec::new();
            for elim in spine.iter().skip(cut) {
                if let Elim::App(list) = elim {
                    args.extend(list.iter().cloned());
                }
            }
            let before = spine.get(..cut).unwrap_or(&[]).to_vec();
            let kind = match (cut, head) {
                (0, Head::Global(id, ..)) => HeadKind::Global(*id),
                _ => HeadKind::Opaque,
            };
            (Value::Rigid(*head, Spine::of(region, &before)), kind, args)
        }
        Value::Ctor(id, held, levels) => (
            Value::Ctor(*id, region.run(Vec::new()), *levels),
            HeadKind::Ctor(*id),
            held.to_vec(),
        ),
        Value::TypeCon(id, held, levels) => (
            Value::TypeCon(*id, region.run(Vec::new()), *levels),
            HeadKind::TypeCon(*id),
            held.to_vec(),
        ),
        // A function, a tuple, a number, an unsolved unknown: nothing to take
        // apart, so the whole value is one leaf.
        other => (*other, HeadKind::Opaque, Vec::new()),
    }
}

// ---- which positions congruence may be taken at ------------------------------

/// The argument positions of a head that nothing depends on but claims
/// (`lang.md` 3.2): no later binder's type that is no claim, and not the
/// result type, mentions that argument; and the positions whose binder is a
/// claim the result does not mention, whose argument is any proof. `congruence`
/// of the prelude proves a step at a position of the first kind alone, and
/// over the tuple of the changed arguments and the proofs where the head
/// has claims. Read once, where the head enters the table: the types of
/// the binders are evaluated only where one of them names an earlier
/// binder, since a claim is carried only along such a position.
///
/// # Cost
///
/// A walk of each binder type for each earlier binder, and of the result
/// for each binder; where one type names an earlier binder, one evaluation
/// of each binder type and one [`lus_core::class::is_claim`].
fn congruent_positions<'r>(cx: &Cx<'r>, kind: HeadKind) -> Result<Positions, CoreError> {
    let Some(declared) = declared(cx, kind)? else {
        return Ok(Positions::default());
    };
    let count = declared.types.len();
    let mut deps: Vec<Vec<usize>> = Vec::with_capacity(count);
    for (later, ty) in declared.types.iter().enumerate() {
        let mut named = Vec::new();
        for at in 0..later {
            if mentions(cx, *ty, index_of(later, at), 0)? {
                named.push(at);
            }
        }
        deps.push(named);
    }
    // The result of a constructor is its type applied to every parameter, so
    // a parameter is a position the result depends on.
    let mut named = vec![false; count];
    for (at, flag) in named.iter_mut().enumerate() {
        *flag = at < declared.params;
        for part in &declared.result {
            if !*flag && mentions(cx, *part, index_of(count, at), 0)? {
                *flag = true;
            }
        }
    }
    // Only a binder whose type names an earlier one can be carried, so only
    // such a binder is asked whether it is a claim.
    let asked: Vec<bool> = deps
        .iter()
        .zip(&named)
        .map(|(before, named)| !before.is_empty() && !*named)
        .collect();
    let claims = match asked.contains(&true) {
        true => claim_binders(cx, &declared.types, &asked)?,
        false => vec![false; count],
    };
    // A claim is carried only where it depends on a position that is
    // congruent once it is carried; fewer carried claims make fewer such
    // positions, so this is read again until it settles.
    let mut carried = claims.clone();
    let flags = loop {
        let flags = congruent_flags(&deps, &named, &carried);
        let next: Vec<bool> = (0..count)
            .map(|at| {
                carried.get(at).copied().unwrap_or(false)
                    && deps
                        .get(at)
                        .is_some_and(|before| before.iter().any(|j| flags.get(*j) == Some(&true)))
            })
            .collect();
        if next == carried {
            break flags;
        }
        carried = next;
    };
    let dependent = deps
        .iter()
        .enumerate()
        .any(|(later, before)| !before.is_empty() && !claims.get(later).copied().unwrap_or(false));
    let dependent = dependent.then(|| {
        std::rc::Rc::new(Dependent {
            types: declared.types,
            claims,
            named,
            deps,
        })
    });
    Ok(Positions {
        congruent: flags,
        carried,
        dependent,
    })
}

/// What [`congruent_positions`] reads of a head.
#[derive(Default)]
struct Positions {
    /// Position by position, whether congruence is taken there.
    congruent: Vec<bool>,
    /// Position by position, whether its argument is a proof carried along.
    carried: Vec<bool>,
    /// What [`dependent_calls`] reads, where the type of a position that is
    /// no claim names an earlier position.
    dependent: Option<std::rc::Rc<Dependent>>,
}

/// Position by position: whether no later binder's type, but that of a
/// claim carried along, and no part of the result names that binder.
fn congruent_flags(deps: &[Vec<usize>], named: &[bool], carried: &[bool]) -> Vec<bool> {
    let count = deps.len();
    (0..count)
        .map(|at| {
            !carried.get(at).copied().unwrap_or(false)
                && !named.get(at).copied().unwrap_or(false)
                && !deps
                    .iter()
                    .enumerate()
                    .skip(at.saturating_add(1))
                    .any(|(later, before)| {
                        !carried.get(later).copied().unwrap_or(false) && before.contains(&at)
                    })
        })
        .collect()
}

/// What a head declares of its arguments: the type of each position, under
/// the positions before it, what its result mentions of them, and how many
/// leading positions are parameters its result is applied to.
struct Declared {
    types: Vec<TermId>,
    result: Vec<TermId>,
    params: usize,
}

/// The positions a head declares, or `None` for a head that declares none.
fn declared<'r>(cx: &Cx<'r>, kind: HeadKind) -> Result<Option<Declared>, CoreError> {
    match kind {
        HeadKind::Global(id) => {
            let ty = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
            // A type that is not written as a function type takes no argument,
            // and one that only becomes one by unfolding is left alone: fewer
            // congruences is a hole not closed, never a wrong proof.
            let Some(Term::Pi(telescope, result, _)) = cx.store().term(ty) else {
                return Ok(None);
            };
            let binders = cx.store().telescope(telescope).ok_or(CoreError::BadId)?;
            let types: Vec<TermId> = binders.iter().map(|binder| binder.ty).collect();
            Ok(Some(Declared {
                types,
                result: vec![result],
                params: 0,
            }))
        }
        HeadKind::TypeCon(id) => {
            let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
            let (params, indices) = (decl.own_params, decl.own_indices);
            let mut types = telescope_types(cx, params)?;
            types.extend(telescope_types(cx, indices)?);
            // The result of a type former is `Type`, which mentions nothing.
            Ok(Some(Declared {
                types,
                result: Vec::new(),
                params: 0,
            }))
        }
        HeadKind::Ctor(id) => {
            let decl = *cx.signature().ctor(id).ok_or(CoreError::BadId)?;
            let owner = cx
                .signature()
                .type_con(decl.type_con)
                .ok_or(CoreError::BadId)?;
            let mut types = telescope_types(cx, owner.own_params)?;
            let params = types.len();
            types.extend(telescope_types(cx, decl.own_fields)?);
            let result = cx.store().terms(decl.own_result_indices).to_vec();
            Ok(Some(Declared {
                types,
                result,
                params,
            }))
        }
        HeadKind::Opaque => Ok(None),
    }
}

/// The types of the binders of a telescope, each under the binders before it.
fn telescope_types<'r>(cx: &Cx<'r>, telescope: TelescopeId) -> Result<Vec<TermId>, CoreError> {
    let binders = cx.store().telescope(telescope).ok_or(CoreError::BadId)?;
    Ok(binders.iter().map(|binder| binder.ty).collect())
}

/// Binder by binder, whether its type is a claim, read under the binders
/// before it, for the binders `asked` names; any other is no claim. A type
/// that cannot be read is no claim, and neither is any binder after it:
/// fewer claims carried is a hole not closed, never a wrong proof.
fn claim_binders<'r>(
    cx: &Cx<'r>,
    types: &[TermId],
    asked: &[bool],
) -> Result<Vec<bool>, CoreError> {
    let mut opened: Vec<Value<'r>> = Vec::with_capacity(types.len());
    let mut claims = vec![false; types.len()];
    for (at, ty) in types.iter().enumerate() {
        let env = Env::empty().extend(
            cx.region(),
            (0..at).map(|level| Value::var(Lvl(u32::try_from(level).unwrap_or(u32::MAX)))),
        );
        let Ok(value) = eval_at(cx, &env, *ty, 0) else {
            break;
        };
        let claim = match asked.get(at).copied().unwrap_or(false) {
            true => {
                let locals = lus_core::class::Locals::Types(&opened);
                let Ok(claim) = lus_core::class::is_claim(cx, locals, &value) else {
                    break;
                };
                claim
            }
            false => false,
        };
        if let Some(slot) = claims.get_mut(at) {
            *slot = claim;
        }
        opened.push(value);
    }
    Ok(claims)
}

/// The de Bruijn index of binder `at` seen from under `under` binders.
fn index_of(under: usize, at: usize) -> u32 {
    let distance = under.saturating_sub(at).saturating_sub(1);
    u32::try_from(distance).unwrap_or(u32::MAX)
}

/// Whether a term mentions the variable at a de Bruijn index. A binder the term
/// carries moves the index along with it. The array type and the two list
/// values of `lang.md` 2.10 and 2.11 bind nothing, so the result
/// `Pointer(Array(T, count))` of `at_offset` mentions `T` and `count` and not
/// `from`, where congruence is then taken (`lang.md` 3.2). The goal of a
/// decided hole is closed (`lang.md` 3.1), so it mentions nothing of the
/// scope it stands in. A default is not read: conversion does not read it.
fn mentions<'r>(cx: &Cx<'r>, term: TermId, ix: u32, rec: u32) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    if let Term::Var(found) = node {
        return Ok(found.0 == ix);
    }
    for child in children(cx.store(), cx.signature(), node)? {
        if !child.default && mentions(cx, child.term, ix.saturating_add(child.binders), next)? {
            return Ok(true);
        }
    }
    Ok(false)
}

// ---- the reasons the caller gave ---------------------------------------------

/// The proof term behind each reason the caller gave the closure.
///
/// `hypotheses[i]` is the term of `Reason::Hypothesis(i)`: an `Equal` hypothesis
/// in scope, whose type is `Equal(T, a, b)` with `a` and `b` in the order the
/// caller wrote them in its `merge`. `arithmetic[i]` is the same for
/// `Reason::Arithmetic(i)`, a decided term of `Equal(Natural, a, b)`
/// (`lang.md` 3.1).
#[derive(Clone, Default, Debug)]
pub struct Reasons {
    /// The `Equal` hypothesis behind each `Reason::Hypothesis`.
    pub hypotheses: Vec<TermId>,
    /// The decided term behind each `Reason::Arithmetic`.
    pub arithmetic: Vec<TermId>,
}

impl Reasons {
    /// No reason yet.
    pub fn new() -> Reasons {
        Reasons::default()
    }

    /// The term behind one reason, or `None` when the caller gave none.
    pub fn term(&self, why: Reason) -> Option<TermId> {
        match why {
            Reason::Hypothesis(at) => self.hypotheses.get(at as usize).copied(),
            Reason::Arithmetic(at) => self.arithmetic.get(at as usize).copied(),
        }
    }
}

// ---- the proof term ----------------------------------------------------------

/// The term that proves two nodes equal, or `None` when the closure does not
/// say they are, or when the term cannot be written.
///
/// The explanation is read left to right into a union-find of its own that
/// carries a proof for each pair read, as [`Closure::explain`] says. A step of
/// a hypothesis contributes the hypothesis itself, turned round with `symmetry` when
/// it is walked the other way; a congruence step contributes a chain of `congruence`,
/// one argument at a time, left to right, as `lang.md` 3.4 writes it; and the
/// pairs are joined with `transitivity`.
#[allow(clippy::too_many_arguments)]
pub fn proof<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    closure: &mut Closure,
    terms: &Terms<'r>,
    reasons: &Reasons,
    from: Node,
    to: Node,
    depth: Lvl,
) -> Result<Option<TermId>, CoreError> {
    if terms.depth() != Some(depth) {
        return Ok(None);
    }
    let Some(steps) = closure.explain(from, to) else {
        return Ok(None);
    };
    let builtins = *cx.signature().builtins();
    let (Some(sym), Some(trans), Some(cong)) = (
        builtins.global(library::Known::PreludeSymmetry),
        builtins.global(library::Known::PreludeTransitivity),
        builtins.global(library::Known::PreludeCongruence),
    ) else {
        // Without the lemmas of the prelude there is nothing to build the term
        // out of, so the hole stays open.
        return Ok(None);
    };
    let refl = refl_of(cx, builtins.type_con(library::Known::PreludeEqual));
    let mut run = Proofs {
        cx,
        levels,
        locals,
        terms,
        depth,
        sym,
        trans,
        cong,
        refl,
    };
    let mut read = Read::new(closure.count());
    for step in steps {
        match step {
            Step::Because {
                from: left,
                to: right,
                why,
                flipped,
            } => {
                let Some(term) = reasons.term(why) else {
                    return Ok(None);
                };
                // The term proves the merge as the caller wrote it, so a step
                // that walks it the other way is not forward.
                read.join(left, right, Some(term), !flipped);
            }
            Step::Congruence {
                from: left,
                to: right,
            } => {
                let term = congruence(&mut run, closure, &read, left, right)?;
                read.join(left, right, term, true);
            }
        }
    }
    read.between(&mut run, from, to)
}

/// What building a term carries: the context to write in, the table, the scope,
/// and the lemmas of the prelude it uses.
struct Proofs<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    locals: &'a mut Locals<'r>,
    terms: &'a Terms<'r>,
    depth: Lvl,
    sym: GlobalId,
    trans: GlobalId,
    cong: GlobalId,
    /// The constructor of `Equal` and how many arguments it takes, when the
    /// checker knows `Equal`.
    refl: Option<(CtorId, u32)>,
}

impl<'r> Proofs<'_, 'r> {
    /// Adds a node the checker made.
    fn add(&mut self, term: Term) -> TermId {
        self.cx.store_mut().add(term, Origin::CHECKER)
    }

    /// `symmetry(T, a, b, equal)`: the equality the other way round.
    fn sym(&mut self, ty: TermId, a: TermId, b: TermId, eq: TermId) -> TermId {
        {
            let made = lus_core::make::global(self.cx, self.sym);
            app(self.cx, made, &[ty, a, b, eq])
        }
    }

    /// `transitivity(T, a, b, c, ab, bc)`: two equalities joined at `b`.
    fn trans(
        &mut self,
        ty: TermId,
        ends: (TermId, TermId, TermId),
        ab: TermId,
        bc: TermId,
    ) -> TermId {
        let (a, b, c) = ends;
        {
            let made = lus_core::make::global(self.cx, self.trans);
            app(self.cx, made, &[ty, a, b, c, ab, bc])
        }
    }

    /// `congruence(A, B, f, a, b, equal)`: the same function on both sides.
    fn cong(
        &mut self,
        types: (TermId, TermId),
        family: TermId,
        sides: (TermId, TermId),
        eq: TermId,
    ) -> TermId {
        let (from_ty, to_ty) = types;
        let (a, b) = sides;
        let cong = lus_core::make::global(self.cx, self.cong);
        app(self.cx, cong, &[from_ty, to_ty, family, a, b, eq])
    }

    /// `refl` at a term, which proves it equal to itself.
    fn refl(&mut self, ty: TermId, term: TermId) -> Option<TermId> {
        Some(refl_at(self.cx, self.refl?, ty, term))
    }

    /// The term of a node, in the scope of the table.
    fn term(&mut self, node: Node) -> Result<Option<TermId>, CoreError> {
        self.terms.term(self.cx, node)
    }

    /// The type of the term of a node.
    fn ty(&mut self, node: Node) -> Result<Option<TermId>, CoreError> {
        self.terms.ty(self.cx, self.levels, self.locals, node)
    }
}

/// The constructor of `Equal` and how many arguments it takes, when the checker
/// knows `Equal` and that constructor has no field.
pub(crate) fn refl_of<'r>(cx: &Cx<'r>, eq: Option<TypeConId>) -> Option<(CtorId, u32)> {
    let decl = cx.signature().type_con(eq?)?;
    let params = cx.store().telescope_len(decl.own_params);
    let ctor = *decl.ctors.first()?;
    let fields = cx
        .store()
        .telescope_len(cx.signature().ctor(ctor)?.own_fields);
    if fields != 0 || params == 0 {
        return None;
    }
    Some((ctor, params))
}

/// `refl` at a term, which proves it equal to itself, from what
/// [`refl_of`] found. `Equal(T, left, right)` keeps the type and the left side
/// as parameters, and `refl` has no field: every argument but the first is
/// that side.
pub(crate) fn refl_at<'r>(
    cx: &mut Cx<'r>,
    (ctor, arity): (CtorId, u32),
    ty: TermId,
    term: TermId,
) -> TermId {
    let mut args = vec![ty];
    for _ in 1..arity {
        args.push(term);
    }
    {
        let made = lus_core::make::ctor(cx, ctor);
        app(cx, made, &args)
    }
}

// ---- the union-find that carries a proof -------------------------------------

/// One edge of the reader's forest: the node above, the term that proves the
/// two equal, and which way round that term reads.
#[derive(Clone, Copy)]
struct Edge {
    to: u32,
    /// `None` when the pair is known equal but has no term: a call short of its
    /// arguments is not a core term, so nothing states its equality.
    proof: Option<TermId>,
    /// True when the term proves the node below equal to the one above.
    forward: bool,
}

/// One step of a walk between two nodes of the reader's forest.
#[derive(Clone, Copy)]
struct Walked {
    /// Where the step starts.
    from: u32,
    /// Where it ends.
    to: u32,
    /// The term that proves the two equal, when there is one.
    proof: Option<TermId>,
    /// True when that term reads from `from` to `to`.
    forward: bool,
}

/// The pairs an explanation has been read into so far, each with its proof.
///
/// It is the forest of [`Closure`] again, on the reader's side: one edge per
/// pair read, re-rooted so that a new edge hangs off the node it names, and a
/// walk to the nearest node above both when a proof is asked for.
struct Read {
    up: Vec<Option<Edge>>,
}

impl Read {
    fn new(count: u32) -> Read {
        Read {
            up: vec![None; count as usize],
        }
    }

    /// The top of the tree a node stands in.
    fn root(&self, node: u32) -> u32 {
        let mut at = node;
        // A walk up a tree is never longer than the number of nodes.
        for _ in 0..=self.up.len() {
            match self.up.get(at as usize) {
                Some(Some(edge)) => at = edge.to,
                _ => return at,
            }
        }
        at
    }

    /// Turns the edges above a node round, so that it becomes the top of its
    /// tree. An equality reads both ways, so only the direction changes.
    fn reroot(&mut self, node: Node) {
        let mut at = node.0;
        let mut carry: Option<Edge> = None;
        for _ in 0..=self.up.len() {
            let above = match self.up.get_mut(at as usize) {
                Some(slot) => {
                    let above = slot.take();
                    *slot = carry;
                    above
                }
                None => return,
            };
            match above {
                None => return,
                Some(edge) => {
                    carry = Some(Edge {
                        to: at,
                        proof: edge.proof,
                        forward: !edge.forward,
                    });
                    at = edge.to;
                }
            }
        }
    }

    /// Writes down that two nodes are equal, with the term that says so.
    fn join(&mut self, a: Node, b: Node, proof: Option<TermId>, forward: bool) {
        if a == b || self.up.get(a.0 as usize).is_none() || self.up.get(b.0 as usize).is_none() {
            return;
        }
        if self.root(a.0) == self.root(b.0) {
            return;
        }
        self.reroot(a);
        if let Some(slot) = self.up.get_mut(a.0 as usize) {
            *slot = Some(Edge {
                to: b.0,
                proof,
                forward,
            });
        }
    }

    /// The edges from a node up to one that stands above it.
    fn up_to(&self, node: u32, top: u32) -> Vec<(u32, Edge)> {
        let mut walk = Vec::new();
        let mut at = node;
        for _ in 0..=self.up.len() {
            if at == top {
                break;
            }
            match self.up.get(at as usize) {
                Some(Some(edge)) => {
                    walk.push((at, *edge));
                    at = edge.to;
                }
                _ => break,
            }
        }
        walk
    }

    /// The nearest node that stands above both, or `None` when they are in two
    /// trees.
    fn above(&self, left: u32, right: u32) -> Option<u32> {
        let mut seen = vec![left];
        let mut at = left;
        for _ in 0..=self.up.len() {
            match self.up.get(at as usize) {
                Some(Some(edge)) => {
                    at = edge.to;
                    seen.push(at);
                }
                _ => break,
            }
        }
        let mut at = right;
        for _ in 0..=self.up.len() {
            if seen.contains(&at) {
                return Some(at);
            }
            match self.up.get(at as usize) {
                Some(Some(edge)) => at = edge.to,
                _ => break,
            }
        }
        None
    }

    /// The steps from one node to another, each as the way it is walked.
    fn path(&self, left: u32, right: u32) -> Option<Vec<Walked>> {
        let top = self.above(left, right)?;
        let mut path: Vec<Walked> = self
            .up_to(left, top)
            .into_iter()
            .map(|(at, edge)| Walked {
                from: at,
                to: edge.to,
                proof: edge.proof,
                forward: edge.forward,
            })
            .collect();
        let mut back = self.up_to(right, top);
        while let Some((at, edge)) = back.pop() {
            path.push(Walked {
                from: edge.to,
                to: at,
                proof: edge.proof,
                forward: !edge.forward,
            });
        }
        Some(path)
    }

    /// The term that proves two nodes equal, out of the pairs read so far.
    fn between<'r>(
        &self,
        run: &mut Proofs<'_, 'r>,
        from: Node,
        to: Node,
    ) -> Result<Option<TermId>, CoreError> {
        let (Some(start), Some(ty)) = (run.term(from)?, run.ty(from)?) else {
            return Ok(None);
        };
        if from == to {
            return Ok(run.refl(ty, start));
        }
        let Some(path) = self.path(from.0, to.0) else {
            return Ok(None);
        };
        let mut held: Option<(TermId, TermId)> = None;
        for step in path {
            let (Some(left), Some(right), Some(term)) = (
                run.term(Node(step.from))?,
                run.term(Node(step.to))?,
                step.proof,
            ) else {
                return Ok(None);
            };
            let Some(step_ty) = run.ty(Node(step.from))? else {
                return Ok(None);
            };
            // A term read the other way round is turned with `symmetry`.
            let term = if step.forward {
                term
            } else {
                run.sym(step_ty, right, left, term)
            };
            held = Some(match held {
                None => (term, right),
                Some((so_far, middle)) => {
                    (run.trans(ty, (start, middle, right), so_far, term), right)
                }
            });
        }
        Ok(held.map(|(term, _)| term))
    }
}

// ---- congruence --------------------------------------------------------------

/// The head of a curried application and its arguments, each with whether
/// congruence may be taken there.
fn uncurry(closure: &Closure, node: Node) -> Option<(Node, Vec<(Node, bool)>)> {
    let mut args = Vec::new();
    let mut at = node;
    for _ in 0..=closure.count() {
        match closure.shape(at)? {
            Shape::Const(_) => {
                args.reverse();
                return Some((at, args));
            }
            Shape::Apply {
                fun,
                arg,
                congruent,
            } => {
                args.push((arg, congruent));
                at = fun;
            }
        }
    }
    None
}

/// The term of one congruence step: the same head on both sides, with the
/// arguments replaced one at a time, left to right (`lang.md` 3.4).
///
/// When the two calls do not have the same function, the function is the first
/// position: `congruence` is taken at `function (h) { h(a); }` over the equality
/// between the two (`lang.md` 3.2, "equal functions applied to equal
/// arguments").
///
/// It gives `None` when the step is between two calls short of their arguments,
/// which is what the steps under a call of several arguments are: there is no
/// core term for such a call (`lang.md` 2.3), so the whole call is proved at
/// once, from its parts, when its own step comes.
fn congruence<'r>(
    run: &mut Proofs<'_, 'r>,
    closure: &Closure,
    read: &Read,
    from: Node,
    to: Node,
) -> Result<Option<TermId>, CoreError> {
    let (Some((head, left)), Some((other_head, right))) =
        (uncurry(closure, from), uncurry(closure, to))
    else {
        return Ok(None);
    };
    if left.len() != right.len() {
        return Ok(None);
    }
    // The same field of two equal values: `congruence` at `function (x) { x.f }`.
    if let Some(Shape::Const(leaf)) = closure.shape(head)
        && let Some((number, name)) = run.terms.field_of(leaf)
    {
        let ([(base, _)], [(other, _)]) = (left.as_slice(), right.as_slice()) else {
            return Ok(None);
        };
        if head != other_head {
            return Ok(None);
        }
        let (Some(a), Some(b), Some(base_ty), Some(ty)) = (
            run.term(*base)?,
            run.term(*other)?,
            run.ty(*base)?,
            run.ty(from)?,
        ) else {
            return Ok(None);
        };
        let Some(made) = read.between(run, *base, *other)? else {
            return Ok(None);
        };
        let bound = run.add(Term::Var(Ix(0)));
        let body = run.add(Term::Proj(bound, number, name));
        let family = wrap(run, body, base_ty)?;
        return Ok(Some(run.cong((base_ty, ty), family, (a, b), made)));
    }
    // A head with claims takes every changed argument at once, with the
    // proofs carried along (`lang.md` 3.2).
    if let Some(Shape::Const(leaf)) = closure.shape(other_head)
        && run.terms.has_claims(leaf)
    {
        if head != other_head {
            return Ok(None);
        }
        return carried(run, read, (from, to), (&left, &right), leaf);
    }
    let (Some(start), Some(end), Some(ty)) = (run.term(from)?, run.term(to)?, run.ty(from)?) else {
        return Ok(None);
    };
    // Every step but the first stands on the other side's function, so that is
    // the one every family and every term in between is written with.
    let Some(other_shape) = head_value(run, closure, other_head) else {
        return Ok(None);
    };
    let (Some(arguments), Some(replaced)) =
        (written_of(run, from, &left), written_of(run, to, &right))
    else {
        return Ok(None);
    };

    // One step for the function when the two calls do not have the same one,
    // then one for each position where their arguments differ. A position they
    // share needs no step, and a position something depends on is one they
    // share (`lang.md` 3.2).
    let mut jobs: Vec<Where> = Vec::new();
    if head != other_head {
        jobs.push(Where::Function);
    }
    for (at, (side, congruent)) in left.iter().enumerate() {
        let Some(&(other, _)) = right.get(at) else {
            return Ok(None);
        };
        if *side == other {
            continue;
        }
        if !congruent {
            return Ok(None);
        }
        jobs.push(Where::Argument(at));
    }

    let mut held: Option<TermId> = None;
    let mut so_far = start;
    for step in 0..jobs.len() {
        let Some(&job) = jobs.get(step) else {
            return Ok(None);
        };
        let last = step.saturating_add(1) == jobs.len();
        let (from_node, to_node) = match job {
            Where::Function => (head, other_head),
            Where::Argument(at) => {
                let (Some(&(side, _)), Some(&(other, _))) = (left.get(at), right.get(at)) else {
                    return Ok(None);
                };
                (side, other)
            }
        };
        let ends = match job {
            Where::Function => (run.term(from_node)?, run.term(to_node)?),
            // The argument as each call writes it, which is the one the
            // family binds there.
            Where::Argument(at) => {
                let (Some(mine), Some(theirs)) = (arguments.get(at), replaced.get(at)) else {
                    return Ok(None);
                };
                let mine = quote_at(run.cx, run.depth, mine, QuoteMode::Folded, 0)?;
                let theirs = quote_at(run.cx, run.depth, theirs, QuoteMode::Folded, 0)?;
                (Some(mine), Some(theirs))
            }
        };
        let ((Some(a), Some(b)), Some(node_ty)) = (ends, run.ty(from_node)?) else {
            return Ok(None);
        };
        let Some(made) = read.between(run, from_node, to_node)? else {
            return Ok(None);
        };
        let sides = (arguments.as_slice(), replaced.as_slice());
        // `congruence` is taken at the type the head declares for the position, at
        // the arguments before it (`lang.md` 3.2): the family binds what the
        // head takes there.
        let (step_ty, made) = match job {
            Where::Function => (node_ty, made),
            Where::Argument(at) => {
                let kind = match closure.shape(other_head) {
                    Some(Shape::Const(leaf)) => run.terms.kind_of(leaf),
                    _ => HeadKind::Opaque,
                };
                let Some(declared) = argument_type(run, kind, replaced.as_slice(), at)? else {
                    return Ok(None);
                };
                match at_declared(run, (a, b), (node_ty, declared), made)? {
                    Some(found) => found,
                    None => return Ok(None),
                }
            }
        };
        let family = match job {
            Where::Function => head_family(run, sides, step_ty)?,
            Where::Argument(at) => argument_family(run, &other_shape, sides, at, step_ty)?,
        };
        let next = if last {
            end
        } else {
            let taken = match job {
                Where::Function => 0,
                Where::Argument(at) => at.saturating_add(1),
            };
            mixed(run, &other_shape, sides, taken)?
        };
        let made = run.cong((step_ty, ty), family, (a, b), made);
        held = Some(match held {
            None => made,
            Some(before) => run.trans(ty, (start, so_far, next), before, made),
        });
        so_far = next;
    }
    Ok(held)
}

/// The congruence of two calls of one head with claims: `congruence` of the head
/// over the tuple of the arguments that differ and of the proofs, between
/// the tuples of the two calls, along the tuple of their equalities. The
/// equality of the two tuples computes field by field (`lang.md` 1.5): a
/// proof's is `Unit`, since its type is a claim, and an argument that
/// differs is congruent, so its type mentions no other that differs. What
/// the two calls share stands in the function as it is.
fn carried<'r>(
    run: &mut Proofs<'_, 'r>,
    read: &Read,
    (from, to): (Node, Node),
    (left, right): (Arguments<'_>, Arguments<'_>),
    leaf: u32,
) -> Result<Option<TermId>, CoreError> {
    let kind = run.terms.kind_of(leaf);
    let Some(call) = Call::of(run, (from, to))? else {
        return Ok(None);
    };
    if left.len() != call.mine.len() || right.len() != call.mine.len() {
        return Ok(None);
    }
    let env = *run.locals.env();
    let mut replaced = Vec::with_capacity(call.theirs.len());
    for term in &call.theirs {
        replaced.push(eval_at(run.cx, &env, *term, 0)?);
    }
    let mut parts = Vec::with_capacity(left.len());
    for (at, (&(one, congruent), &(other, _))) in left.iter().zip(right).enumerate() {
        if run.terms.claim(leaf, at) {
            parts.push(Part::Proof);
            continue;
        }
        if one == other {
            parts.push(Part::Shared);
            continue;
        }
        if !congruent {
            return Ok(None);
        }
        // The arguments as the two calls write them (`written_of`).
        let (Some(&a), Some(&b), Some(node_ty), Some(made)) = (
            call.mine.get(at),
            call.theirs.get(at),
            run.ty(one)?,
            read.between(run, one, other)?,
        ) else {
            return Ok(None);
        };
        let Some(declared) = argument_type(run, kind, &replaced, at)? else {
            return Ok(None);
        };
        let Some((_, made)) = at_declared(run, (a, b), (node_ty, declared), made)? else {
            return Ok(None);
        };
        parts.push(Part::Equal(made));
    }
    cong_of_parts(run, kind, &call, &parts)
}

/// Two calls of one head, as the table writes them: the head, the arguments
/// of each, and the type of the first.
struct Call {
    fun: TermId,
    mine: Vec<TermId>,
    theirs: Vec<TermId>,
    ty: TermId,
}

impl Call {
    /// The calls the two nodes stand for, where both are written as calls
    /// of one head with as many arguments.
    fn of<'r>(run: &mut Proofs<'_, 'r>, ends: (Node, Node)) -> Result<Option<Call>, CoreError> {
        Call::read((run.cx, run.levels, run.locals), run.terms, ends)
    }

    /// The same, read off the table.
    fn read<'r>(
        (cx, levels, locals): (&mut Cx<'r>, &mut LevelGraph, &mut Locals<'r>),
        terms: &Terms<'r>,
        (from, to): (Node, Node),
    ) -> Result<Option<Call>, CoreError> {
        let (Some(start), Some(end), Some(ty)) = (
            terms.term(cx, from)?,
            terms.term(cx, to)?,
            terms.ty(cx, levels, locals, from)?,
        ) else {
            return Ok(None);
        };
        let run = cx;
        let (Some(Term::App(fun, mine)), Some(Term::App(other_fun, theirs))) =
            (run.store().term(start), run.store().term(end))
        else {
            return Ok(None);
        };
        if !one_head(run.store().term(fun), run.store().term(other_fun)) {
            return Ok(None);
        }
        let mine = run.store().terms(mine).to_vec();
        let theirs = run.store().terms(theirs).to_vec();
        if mine.len() != theirs.len() {
            return Ok(None);
        }
        Ok(Some(Call {
            fun,
            mine,
            theirs,
            ty,
        }))
    }
}

/// Whether two calls are written with one head. Every mention of a global,
/// a constructor or a type former writes an instance of its own, and two
/// mentions of one constant are one head at any instances, as the table
/// files them and as conversion compares them, which gathers the equalities
/// of their levels (`lang.md` 1.4). The proof is written with the first
/// head, and the check of the proof makes its instance one with the
/// second's. Any other head is compared as written.
fn one_head(one: Option<Term>, other: Option<Term>) -> bool {
    match (one, other) {
        (Some(Term::Global(one, _)), Some(Term::Global(other, _))) => one == other,
        (Some(Term::Ctor(one, _)), Some(Term::Ctor(other, _))) => one == other,
        (Some(Term::TypeCon(one, _)), Some(Term::TypeCon(other, _))) => one == other,
        (one, other) => one == other,
    }
}

/// Merges two calls of one head that are equal once each argument whose
/// type names an earlier argument that differs is cast along the equation
/// of those (`lang.md` 3.2): every other argument that differs is equal by
/// the closure, and such an argument, cast to its type at the arguments of
/// the other call, is a value the closure holds and makes equal to the
/// other's. A proof of a claim is carried. Each merge is a hypothesis of
/// the table, whose proof is `congruence` of the head over the tuple of the
/// arguments that differ (`cong_of_parts`). It is read again until it
/// merges nothing more. Whether it merged anything is the answer.
///
/// # Cost
///
/// Each round reads every node, and for each pair of full calls of one
/// head with a dependent position, the type of each argument at both calls
/// and a conversion of the cast against the heads of the table: quadratic in
/// the calls of a head, for as many rounds as merges.
#[allow(clippy::too_many_arguments)]
pub fn dependent_calls<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    closure: &mut Closure,
    terms: &Terms<'r>,
    reasons: &mut Reasons,
    depth: Lvl,
) -> Result<bool, CoreError> {
    if terms.depth() != Some(depth) {
        return Ok(false);
    }
    if !terms.has_dependent() {
        return Ok(false);
    }
    // Read once, where an argument first needs a cast.
    let mut casts: Option<Vec<(Node, [Value<'r>; 3])>> = None;
    let mut any = false;
    loop {
        let mut calls: BTreeMap<u32, Vec<FullCall>> = BTreeMap::new();
        for number in 0..closure.count() {
            let node = Node(number);
            let Some((head, args)) = uncurry(closure, node) else {
                continue;
            };
            let Some(Shape::Const(leaf)) = closure.shape(head) else {
                continue;
            };
            if terms
                .dependent(leaf)
                .is_some_and(|read| read.types.len() == args.len())
            {
                calls.entry(leaf).or_default().push((node, args));
            }
        }
        calls.retain(|_, list| list.len() > 1);
        if calls.is_empty() {
            return Ok(any);
        }
        let mut merged = false;
        for (leaf, list) in &calls {
            let Some(head) = terms.dependent(*leaf) else {
                continue;
            };
            let head = head.as_ref();
            for (one, mine) in list {
                for (other, theirs) in list {
                    if one == other || closure.same(*one, *other) {
                        continue;
                    }
                    let parts = (&mut *cx, &mut *levels, &mut *locals, &mut *closure);
                    let ends = ((*one, mine.as_slice()), (*other, theirs.as_slice()));
                    let held = (terms, &*reasons, &mut casts);
                    let found = equal_along(parts, held, (*leaf, head), ends, depth)?;
                    let Some(proof) = found else {
                        continue;
                    };
                    let reason = u32::try_from(reasons.hypotheses.len()).unwrap_or(u32::MAX);
                    reasons.hypotheses.push(proof);
                    closure.merge(*one, *other, Reason::Hypothesis(reason));
                    merged = true;
                }
            }
        }
        if !merged {
            return Ok(any);
        }
        any = true;
    }
}

/// A call with all its arguments: its node, and each argument's node with
/// whether congruence is taken there.
type FullCall = (Node, Vec<(Node, bool)>);

/// The casts the table holds that do not compute, each node with the type it
/// casts from, the type it casts to and the value it casts, as its term
/// computes to them.
fn casts_of<'r>(
    cx: &mut Cx<'r>,
    closure: &Closure,
    terms: &Terms<'r>,
) -> Result<Vec<(Node, [Value<'r>; 3])>, CoreError> {
    let Some(depth) = terms.depth() else {
        return Ok(Vec::new());
    };
    let env = Env::empty().extend(
        cx.region(),
        (0..depth.0).map(|level| Value::var(Lvl(level))),
    );
    let mut found = Vec::new();
    for number in 0..closure.count() {
        let node = Node(number);
        let Ok(Some(term)) = terms.term(cx, node) else {
            continue;
        };
        let value = eval_at(cx, &env, term, 0)?;
        if let Value::Rigid(Head::Cast(cast), spine) = force_at(cx, value, 0)?
            && spine.is_empty()
        {
            found.push((node, [cast.from, cast.to, cast.value]));
        }
    }
    Ok(found)
}

/// What [`dependent_calls`] reads of a head with a position the type of a
/// later one, which is no claim, names.
struct Dependent {
    /// The type of each position, under the positions before it.
    types: Vec<TermId>,
    /// Position by position, whether its binder is a claim the result does
    /// not name.
    claims: Vec<bool>,
    /// Position by position, whether the result names it, or it is a
    /// parameter the result is applied to.
    named: Vec<bool>,
    /// Position by position, the earlier positions its type names.
    deps: Vec<Vec<usize>>,
}

/// The proof that two calls of one head are equal along the casts of
/// [`dependent_calls`], or `None` where they are not found so.
#[allow(clippy::type_complexity)]
fn equal_along<'r>(
    (cx, levels, locals, closure): (&mut Cx<'r>, &mut LevelGraph, &mut Locals<'r>, &mut Closure),
    (terms, reasons, casts): (
        &Terms<'r>,
        &Reasons,
        &mut Option<Vec<(Node, [Value<'r>; 3])>>,
    ),
    (leaf, head): (u32, &Dependent),
    ((one, mine), (other, theirs)): ((Node, Arguments<'_>), (Node, Arguments<'_>)),
    depth: Lvl,
) -> Result<Option<TermId>, CoreError> {
    let count = head.types.len();
    if mine.len() != count || theirs.len() != count {
        return Ok(None);
    }
    // Read off the nodes first: some argument that is no claim, not equal by
    // the closure, has a type that names an argument the two calls differ
    // at; any other is equal by the closure. Anything else is either no
    // merge of this kind, or one plain congruence makes.
    let differs = |at: usize| mine.get(at).map(|arg| arg.0) != theirs.get(at).map(|arg| arg.0);
    let mut cast_needed = false;
    for at in 0..count {
        if head.claims.get(at).copied().unwrap_or(false) || !differs(at) {
            continue;
        }
        let (Some(&(a, _)), Some(&(b, _))) = (mine.get(at), theirs.get(at)) else {
            return Ok(None);
        };
        if closure.same(a, b) {
            continue;
        }
        let depends = head
            .deps
            .get(at)
            .is_some_and(|before| before.iter().any(|j| differs(*j)));
        if !depends {
            return Ok(None);
        }
        cast_needed = true;
    }
    if !cast_needed {
        return Ok(None);
    }
    let Some(call) = Call::read((cx, levels, locals), terms, (one, other))? else {
        return Ok(None);
    };
    if call.mine.len() != count || mine.len() != count || theirs.len() != count {
        return Ok(None);
    }
    let env = *locals.env();
    let mut left = Vec::with_capacity(count);
    let mut right = Vec::with_capacity(count);
    for (mine, theirs) in call.mine.iter().zip(&call.theirs) {
        left.push(eval_at(cx, &env, *mine, 0)?);
        right.push(eval_at(cx, &env, *theirs, 0)?);
    }
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    // What each position gives, with the nodes its proof is read between.
    let mut taken = vec![false; count];
    let mut plan: Vec<Option<(Node, Node, bool)>> = Vec::with_capacity(count);
    for (place, ty) in head.types.iter().enumerate() {
        let mut names_taken = false;
        for before in 0..place {
            if taken.get(before).copied().unwrap_or(false)
                && mentions(cx, *ty, index_of(place, before), 0)?
            {
                names_taken = true;
                break;
            }
        }
        if head.claims.get(place).copied().unwrap_or(false) {
            taken[place] = true;
            plan.push(None);
            continue;
        }
        let (Some(&(a, _)), Some(&(b, _))) = (mine.get(place), theirs.get(place)) else {
            return Ok(None);
        };
        if a == b && !names_taken {
            plan.push(Some((a, b, false)));
            continue;
        }
        if head.named.get(place).copied().unwrap_or(true) {
            return Ok(None);
        }
        let opened = |values: &[Value<'r>]| {
            Env::empty().extend(cx.region(), values[..place].iter().copied())
        };
        let (here, there) = (opened(&left), opened(&right));
        let mine_ty = eval_at(cx, &here, *ty, 0)?;
        let their_ty = eval_at(cx, &there, *ty, 0)?;
        let same_type = !names_taken
            || convert(cx, levels, at, &mine_ty, &their_ty, &mut NoSolving)?.is_equal();
        let from = if same_type {
            a
        } else {
            // The argument of one call cast to its type at the other's: a
            // cast the scope holds, by the equation of the earlier
            // arguments; its proof is never read (`lang.md` 1.5).
            let Some(&value) = left.get(place) else {
                return Ok(None);
            };
            if casts.is_none() {
                *casts = Some(casts_of(cx, closure, terms)?);
            }
            let mut held = None;
            for (node, [from, to, cast]) in casts.iter().flatten() {
                if convert(cx, levels, at, from, &mine_ty, &mut NoSolving)?.is_equal()
                    && convert(cx, levels, at, to, &their_ty, &mut NoSolving)?.is_equal()
                    && convert(cx, levels, at, cast, &value, &mut NoSolving)?.is_equal()
                {
                    held = Some(*node);
                    break;
                }
            }
            let Some(held) = held else {
                return Ok(None);
            };
            held
        };
        if !closure.same(from, b) {
            return Ok(None);
        }
        taken[place] = true;
        plan.push(Some((from, b, true)));
    }
    if !taken.iter().any(|taken| *taken) {
        return Ok(None);
    }
    // The proofs of the positions taken, each read off the closure.
    let mut proved: Vec<Option<TermId>> = Vec::with_capacity(count);
    for step in &plan {
        match step {
            Some((from, to, true)) => {
                let made = proof(
                    cx, levels, locals, closure, terms, reasons, *from, *to, depth,
                )?;
                let Some(made) = made else {
                    return Ok(None);
                };
                proved.push(Some(made));
            }
            _ => proved.push(None),
        }
    }
    let builtins = *cx.signature().builtins();
    let (Some(sym), Some(trans), Some(cong)) = (
        builtins.global(library::Known::PreludeSymmetry),
        builtins.global(library::Known::PreludeTransitivity),
        builtins.global(library::Known::PreludeCongruence),
    ) else {
        return Ok(None);
    };
    let refl = refl_of(cx, builtins.type_con(library::Known::PreludeEqual));
    let mut run = Proofs {
        cx,
        levels,
        locals,
        terms,
        depth,
        sym,
        trans,
        cong,
        refl,
    };
    let kind = run.terms.kind_of(leaf);
    let mut parts = Vec::with_capacity(count);
    for (place, (step, made)) in plan.iter().zip(&proved).enumerate() {
        let part = match (step, made) {
            (None, _) => Part::Proof,
            (Some((_, _, false)), _) => Part::Shared,
            (Some((from, _, true)), Some(made)) => {
                // An argument whose type is the same at both calls is
                // compared at the type the head declares there.
                if *from != mine.get(place).map_or(Node::NONE, |arg| arg.0) {
                    Part::Equal(*made)
                } else {
                    // The arguments as the two calls write them
                    // (`written_of`): the position is the same node at
                    // both ends of the plan.
                    let (Some(&a), Some(&b), Some(node_ty)) =
                        (call.mine.get(place), call.theirs.get(place), run.ty(*from)?)
                    else {
                        return Ok(None);
                    };
                    let Some(declared) = argument_type(&mut run, kind, &right, place)? else {
                        return Ok(None);
                    };
                    match at_declared(&mut run, (a, b), (node_ty, declared), *made)? {
                        Some((_, made)) => Part::Equal(made),
                        None => return Ok(None),
                    }
                }
            }
            (Some(_), None) => return Ok(None),
        };
        parts.push(part);
    }
    cong_of_parts(&mut run, kind, &call, &parts)
}

/// What a position of two calls gives the `congruence` of their head over the
/// tuple of the positions taken.
#[derive(Clone, Copy)]
enum Part {
    /// The two calls share the argument: it stands in the function.
    Shared,
    /// A proof of a claim: taken, and its equality is `Unit`.
    Proof,
    /// Taken, with the proof of the field of the equality of the two tuples
    /// at it.
    Equal(TermId),
}

/// `congruence` of the head of two calls over the tuple of the positions `parts`
/// takes, between the tuples of the two calls, along the tuple of the
/// proofs of `parts`, typed as the equality of the two tuples computes
/// (`lang.md` 1.5). A position that is shared has a type that names no
/// position taken.
fn cong_of_parts<'r>(
    run: &mut Proofs<'_, 'r>,
    kind: HeadKind,
    call: &Call,
    parts: &[Part],
) -> Result<Option<TermId>, CoreError> {
    let Some(binders) = head_binders(run.cx, kind)? else {
        return Ok(None);
    };
    let count = binders.len();
    if call.mine.len() != count || parts.len() != count {
        return Ok(None);
    }
    let taken: Vec<bool> = parts
        .iter()
        .map(|part| !matches!(part, Part::Shared))
        .collect();
    let depth = run.depth;
    let env = *run.locals.env();
    let mut values = Vec::with_capacity(count);
    for term in &call.mine {
        values.push(eval_at(run.cx, &env, *term, 0)?);
    }
    // The tuple type of what is taken, each type at what is shared.
    let mut fields = Vec::new();
    let mut before: Vec<Value<'r>> = Vec::with_capacity(count);
    for (at, binder) in binders.iter().enumerate() {
        let place = Lvl(depth
            .0
            .saturating_add(u32::try_from(fields.len()).unwrap_or(u32::MAX)));
        if taken.get(at).copied().unwrap_or(false) {
            let opened = Env::empty().extend(run.cx.region(), before.iter().copied());
            let ty = eval_at(run.cx, &opened, binder.ty, 0)?;
            let ty = quote_at(run.cx, place, &ty, QuoteMode::Folded, 0)?;
            fields.push(Binder::new(binder.name, ty, Written::None, false));
            before.push(Value::var(place));
        } else {
            let Some(value) = values.get(at) else {
                return Ok(None);
            };
            before.push(*value);
        }
    }
    let telescope = run.cx.store_mut().add_telescope(&fields);
    let tuple_ty = run.add(Term::TupleTy(telescope, None));
    let pick = |terms: &[TermId]| -> Vec<TermId> {
        terms
            .iter()
            .zip(&taken)
            .filter(|(_, taken)| **taken)
            .map(|(term, _)| *term)
            .collect()
    };
    let (one, other) = (pick(&call.mine), pick(&call.theirs));
    let one = tuple_of(run, tuple_ty, &one);
    let other = tuple_of(run, tuple_ty, &other);
    // `function (t: tuple) { head(.., t.i, ..) }`.
    let whole = run.add(Term::Var(Ix(0)));
    let mut args = Vec::with_capacity(count);
    let mut field = 0u32;
    for (at, term) in call.mine.iter().enumerate() {
        if taken.get(at).copied().unwrap_or(false) {
            let name = binders.get(at).map_or(Name(0), |binder| binder.name);
            args.push(run.add(Term::Proj(whole, field, name)));
            field = field.saturating_add(1);
        } else {
            args.push(lus_core::weaken::weaken(run.cx, *term, depth, 1)?);
        }
    }
    let body = app(
        run.cx,
        run.cx.store().term(call.fun).ok_or(CoreError::BadId)?,
        &args,
    );
    let parameter =
        run.cx
            .store_mut()
            .add_telescope(&[Binder::new(Name(0), tuple_ty, Written::None, false)]);
    let family = run.add(Term::Lam(parameter, body));
    // The equalities, typed as the equality of the two tuples computes.
    let Some(unit) = run
        .cx
        .signature()
        .builtins()
        .ctor(library::Known::PreludeUnitUnit)
    else {
        return Ok(None);
    };
    let sides = [tuple_ty, one, other].map(|term| eval_at(run.cx, &env, term, 0));
    let [tuple_value, one_value, other_value] = sides;
    let (tuple_value, one_value, other_value) = (tuple_value?, one_value?, other_value?);
    let row = run.cx.with_scope_types(None, depth, |cx| {
        lus_core::equality::unfold_eq(
            cx,
            depth,
            (&tuple_value, &one_value, &other_value),
            [Name(0); 4],
            0,
        )
    })?;
    let Some(row) = row else {
        return Ok(None);
    };
    let row = quote_at(run.cx, depth, &row, QuoteMode::Folded, 0)?;
    let mut proofs = Vec::new();
    for part in parts {
        match part {
            Part::Shared => {}
            Part::Proof => proofs.push({
                let made = lus_core::make::ctor(run.cx, unit);
                run.add(made)
            }),
            Part::Equal(made) => proofs.push(*made),
        }
    }
    let proofs = tuple_of(run, row, &proofs);
    Ok(Some(run.cong(
        (tuple_ty, call.ty),
        family,
        (one, other),
        proofs,
    )))
}

/// The arguments of a call, each node with whether congruence is taken
/// there.
type Arguments<'a> = &'a [(Node, bool)];

/// A tuple of a type.
fn tuple_of(run: &mut Proofs<'_, '_>, ty: TermId, fields: &[TermId]) -> TermId {
    let fields = run.cx.store_mut().add_terms(fields);
    run.add(Term::Tuple(ty, fields))
}

/// The binders a head takes, in order: the parameters of a global's type,
/// the parameters and the indices of a former, the parameters of a
/// constructor's type and its fields. `None` for a head that declares none.
fn head_binders<'r>(cx: &Cx<'r>, kind: HeadKind) -> Result<Option<Vec<Binder>>, CoreError> {
    let telescope = |id| {
        cx.store()
            .telescope(id)
            .map(<[Binder]>::to_vec)
            .ok_or(CoreError::BadId)
    };
    Ok(match kind {
        HeadKind::Global(id) => {
            let ty = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
            match cx.store().term(ty) {
                Some(Term::Pi(binders, _, _)) => Some(telescope(binders)?),
                _ => None,
            }
        }
        HeadKind::TypeCon(id) => {
            let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
            let mut binders = telescope(decl.own_params)?;
            binders.extend(telescope(decl.own_indices)?);
            Some(binders)
        }
        HeadKind::Ctor(id) => {
            let decl = *cx.signature().ctor(id).ok_or(CoreError::BadId)?;
            let owner = cx
                .signature()
                .type_con(decl.type_con)
                .ok_or(CoreError::BadId)?;
            let mut binders = telescope(owner.own_params)?;
            binders.extend(telescope(decl.own_fields)?);
            Some(binders)
        }
        HeadKind::Opaque => None,
    })
}

/// Which position of a call one step of congruence stands at.
#[derive(Clone, Copy)]
enum Where {
    /// The function itself: `f(a)` and `g(a)` with `f = g` (`lang.md` 3.2,
    /// "equal functions applied to equal arguments").
    Function,
    /// One argument, by its place in the call.
    Argument(usize),
}

/// The type the head of a call declares for argument `at`, with the
/// arguments before it in place, in the scope of the table. `None` for a head
/// that declares no positions.
fn argument_type<'r>(
    run: &mut Proofs<'_, 'r>,
    kind: HeadKind,
    args: &[Value<'r>],
    at: usize,
) -> Result<Option<TermId>, CoreError> {
    let Some(declared) = declared(run.cx, kind)? else {
        return Ok(None);
    };
    let Some(&ty) = declared.types.get(at) else {
        return Ok(None);
    };
    // The type of a position stands under the positions before it.
    let mut env = Env::empty();
    for value in args.iter().take(at) {
        env = env.push(run.cx.region(), *value);
    }
    let value = eval_at(run.cx, &env, ty, 0)?;
    Ok(Some(quote_at(
        run.cx,
        run.depth,
        &value,
        QuoteMode::Folded,
        0,
    )?))
}

/// The type `congruence` is taken at for one argument, with the proof between the
/// two arguments at that type. The chain proves an equation at the type of
/// the terms it joins, and `congruence` asks it at the type the position declares
/// (`lang.md` 3.2, "the chain proves the goal at the type the goal is stated
/// at").
///
/// An argument a call takes converts to the type of its position, with one
/// exception: a list of cells given for an erased `Array(T, n)` (`lang.md`
/// 2.10). Its own type is `List(Content(T))`, which is no spelling of the
/// array, so `congruence` is taken at the array and the chain between the two lists
/// is brought there by `equal_contents_give_equal_arrays` of the prelude. Each list owes its length
/// there, and both stood at that position in a call the checker took.
/// `a` and `b` are the arguments as those calls write them, each list with
/// the proof of its length or of a length that converts (`written_of`):
/// the lemma takes them as values of the array, and a bare list is none. At
/// every other position the argument's own type is the declared one by
/// conversion, and it is kept as the term reads it, with one exception the
/// other way: an erased array given for a list of cells stands there as that
/// list (`lang.md` 2.10), and where the chain proves its equation at the
/// list, `congruence` is taken at the list. `None` where the position declares an
/// array and the argument is neither an array nor a list: no proof rather
/// than one the core refuses.
///
/// # Cost
///
/// One evaluation and one forcing of the declared type and of the argument's
/// type. Where an array stands for a list, one [`type_of_at`] of the chain
/// and one conversion of the type it is an equation at.
///
/// # Called by
///
/// `congruence`.
fn at_declared<'r>(
    run: &mut Proofs<'_, 'r>,
    (a, b): (TermId, TermId),
    (node_ty, declared): (TermId, TermId),
    made: TermId,
) -> Result<Option<(TermId, TermId)>, CoreError> {
    let env = Env::empty().extend(
        run.cx.region(),
        (0..run.depth.0).map(|level| Value::var(Lvl(level))),
    );
    let want = eval_at(run.cx, &env, declared, 0)?;
    let Value::Array(array) = force_at(run.cx, want, 0)? else {
        let have = eval_at(run.cx, &env, node_ty, 0)?;
        if matches!(force_at(run.cx, have, 0)?, Value::Array(_)) && proves_at(run, made, &want)? {
            return Ok(Some((declared, made)));
        }
        return Ok(Some((node_ty, made)));
    };
    let have = eval_at(run.cx, &env, node_ty, 0)?;
    let builtins = *run.cx.signature().builtins();
    match force_at(run.cx, have, 0)? {
        Value::Array(_) => Ok(Some((node_ty, made))),
        Value::TypeCon(id, _, ..) if Some(id) == builtins.type_con(library::Known::PreludeList) => {
            let Some(array_eq) =
                builtins.global(library::Known::PreludeEqualContentsGiveEqualArrays)
            else {
                return Ok(None);
            };
            let elem = quote_at(run.cx, run.depth, &array.0, QuoteMode::Folded, 0)?;
            let count = quote_at(run.cx, run.depth, &array.1, QuoteMode::Folded, 0)?;
            let head = lus_core::make::global(run.cx, array_eq);
            let cast = app(run.cx, head, &[elem, count, a, b, made]);
            Ok(Some((declared, cast)))
        }
        _ => Ok(None),
    }
}

/// Whether the proof `made` is an equation at the type `ty`: its type is
/// `Equal(X, a, b)` with `X` convertible with `ty`.
///
/// # Cost
///
/// One [`type_of_at`] of the proof, one forcing, and one conversion.
///
/// # Called by
///
/// `at_declared`.
fn proves_at<'r>(
    run: &mut Proofs<'_, 'r>,
    made: TermId,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    let Some(eq) = run
        .cx
        .signature()
        .builtins()
        .type_con(library::Known::PreludeEqual)
    else {
        return Ok(false);
    };
    let found = type_of_at(run.cx, run.levels, run.locals, made, 0)?;
    let Value::TypeCon(id, args, ..) = force_at(run.cx, found, 0)? else {
        return Ok(false);
    };
    let Some(first) = args.first().filter(|_| id == eq) else {
        return Ok(false);
    };
    let at = ConvAt {
        depth: run.depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    Ok(convert(run.cx, run.levels, at, first, ty, &mut NoSolving)?.is_equal())
}

/// The value the head of a curried call stands for.
fn head_value<'r>(run: &Proofs<'_, 'r>, closure: &Closure, head: Node) -> Option<Value<'r>> {
    let Shape::Const(number) = closure.shape(head)? else {
        return None;
    };
    run.terms.head_value(number).cloned()
}

/// The arguments of the call `node` stands for, as that call writes them.
///
/// The closure reads a list given for an erased array, `Sized(list,
/// proof)`, as the list alone, so the node of that argument stands for a
/// list, which is no value of the array (`lang.md` 2.10). The call keeps
/// the proof, and a term the proof writes at that position takes the
/// argument from there. The values of the argument nodes stand in where the
/// call does not split into as many arguments.
fn written_of<'r>(
    run: &Proofs<'_, 'r>,
    node: Node,
    args: &[(Node, bool)],
) -> Option<Vec<Value<'r>>> {
    if let Some(value) = run.terms.value(node) {
        let (_, _, written) = split(run.cx.region(), value);
        if written.len() == args.len() {
            return Some(written);
        }
    }
    values_of(run, args)
}

/// The values a list of argument nodes stands for, or nothing when one of them
/// has none.
fn values_of<'r>(run: &Proofs<'_, 'r>, args: &[(Node, bool)]) -> Option<Vec<Value<'r>>> {
    args.iter()
        .map(|(node, _)| run.terms.value(*node).cloned())
        .collect()
}

/// The call with the first `swapped` arguments taken from the other side, in
/// the scope of the table.
fn mixed<'r>(
    run: &mut Proofs<'_, 'r>,
    head: &Value<'r>,
    sides: (&[Value<'r>], &[Value<'r>]),
    swapped: usize,
) -> Result<TermId, CoreError> {
    let depth = run.depth;
    let head = quote_at(run.cx, depth, head, QuoteMode::Folded, 0)?;
    let args = arguments(run, sides, depth, |_| None, swapped)?;
    Ok(apply(run.cx, head, &args))
}

/// The family `congruence` is taken at for one argument position: the arguments
/// before it already replaced, the ones after it not yet, and the position
/// itself the binder (`lang.md` 3.4).
///
/// The body stands under one binder more than the call does, so every argument
/// is written out again at that depth.
fn argument_family<'r>(
    run: &mut Proofs<'_, 'r>,
    head: &Value<'r>,
    sides: (&[Value<'r>], &[Value<'r>]),
    at: usize,
    binder_ty: TermId,
) -> Result<TermId, CoreError> {
    let under = Lvl(run.depth.0.saturating_add(1));
    let head_term = quote_at(run.cx, under, head, QuoteMode::Folded, 0)?;
    let bound = run.add(Term::Var(Ix(0)));
    let args = arguments(
        run,
        sides,
        under,
        |step| if step == at { Some(bound) } else { None },
        at,
    )?;
    let body = apply(run.cx, head_term, &args);
    wrap(run, body, binder_ty)
}

/// The family `congruence` is taken at for the function itself: the binder is what
/// is called, and every argument stands as this side wrote it.
fn head_family<'r>(
    run: &mut Proofs<'_, 'r>,
    sides: (&[Value<'r>], &[Value<'r>]),
    binder_ty: TermId,
) -> Result<TermId, CoreError> {
    let under = Lvl(run.depth.0.saturating_add(1));
    let bound = run.add(Term::Var(Ix(0)));
    let args = arguments(run, sides, under, |_| None, 0)?;
    let body = apply(run.cx, bound, &args);
    wrap(run, body, binder_ty)
}

/// A family as the function of one binder that `congruence` takes.
fn wrap<'r>(
    run: &mut Proofs<'_, 'r>,
    body: TermId,
    binder_ty: TermId,
) -> Result<TermId, CoreError> {
    let (mark, name, implicit) = family_binder(run);
    let telescope = run.cx.store_mut().add_telescope(&[Binder::new(
        name,
        binder_ty,
        Written::from_mark(mark),
        implicit,
    )]);
    Ok(run.add(Term::Lam(telescope, body)))
}

/// The arguments of a call written out at a depth: the first `swapped` taken
/// from the other side, the rest from this one, and whatever `given` names
/// instead.
fn arguments<'r>(
    run: &mut Proofs<'_, 'r>,
    sides: (&[Value<'r>], &[Value<'r>]),
    depth: Lvl,
    given: impl Fn(usize) -> Option<TermId>,
    swapped: usize,
) -> Result<Vec<TermId>, CoreError> {
    let (arguments, replaced) = sides;
    let mut out = Vec::with_capacity(arguments.len());
    for (step, value) in arguments.iter().enumerate() {
        if let Some(term) = given(step) {
            out.push(term);
            continue;
        }
        let value = if step < swapped {
            replaced.get(step).unwrap_or(value)
        } else {
            value
        };
        out.push(quote_at(run.cx, depth, value, QuoteMode::Folded, 0)?);
    }
    Ok(out)
}

/// The mark, the name and the implicitness of the binder of the family that
/// `congruence` takes, read off `congruence` itself, so that the family it is given is the
/// function type it declares.
fn family_binder<'r>(run: &Proofs<'_, 'r>) -> (Mark, Name, bool) {
    let fallback = (Mark::Many, Name(0), false);
    let Some(decl) = run.cx.signature().global(run.cong) else {
        return fallback;
    };
    let Some(Term::Pi(telescope, _, _)) = run.cx.store().term(decl.ty) else {
        return fallback;
    };
    let Some(binders) = run.cx.store().telescope(telescope) else {
        return fallback;
    };
    // `congruence(A, B, f, a, b, equal)` of the prelude: the family is the third
    // parameter, and it is a function of one argument.
    let Some(shape) = binders.get(2) else {
        return fallback;
    };
    let Some(Term::Pi(inner, _, _)) = run.cx.store().term(shape.ty) else {
        return fallback;
    };
    match run
        .cx
        .store()
        .telescope(inner)
        .and_then(|list| list.first())
    {
        Some(binder) => (binder.mark_shim(), binder.name, binder.implicit),
        None => fallback,
    }
}

// ---- evaluation --------------------------------------------------------------

/// Reads the closure modulo evaluation, for the atoms of a goal of 3.1
/// (`lang.md` 3.1, "Hypotheses").
///
/// A call whose arguments the closure proves equal to values written with a
/// constructor is that call on those values, by congruence. When the call on
/// them computes to a closed value, the two are merged, with `refl` of the
/// call as the reason: the call is its value by computation. So
/// `length(p.items)` with `p.items` equal to `[1, 2, 3, 4]` is merged with
/// `4`. An argument is replaced only where congruence is taken, and each
/// call of the table is computed again only when more of its arguments are
/// replaced, so the reading ends. What a merge gives a class is read again:
/// `length(tail(items))` is `3` once `tail(items)` is `[2, 3, 4]`.
///
/// A call that 3.1 reads by a literal, `natural_product`, `natural_total_quotient` and `natural_total_remainder` and those of
/// `Integer`, whose arguments the closure proves equal to literals is that call
/// on them too, by congruence, where it computes to no closed value:
/// `natural_product(natural(i), natural(dim))` with `natural(dim)` equal to `128` is
/// `natural_product(natural(i), 128)`, which 3.1 reads as a term.
///
/// It gives back each call whose value went deeper than the checker goes:
/// that call is not merged. And it gives back each call on literals of the
/// paragraph above, which is in the class of the call it stands for.
pub fn evaluate<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    closure: &mut Closure,
    terms: &mut Terms<'r>,
    reasons: &mut Reasons,
    depth: Lvl,
) -> Result<(Vec<Value<'r>>, Vec<Node>), CoreError> {
    let mut deep = Vec::new();
    let mut by_literal = Vec::new();
    if terms.depth() != Some(depth) {
        return Ok((deep, by_literal));
    }
    let eq = cx
        .signature()
        .builtins()
        .type_con(library::Known::PreludeEqual);
    let Some(refl) = refl_of(cx, eq) else {
        return Ok((deep, by_literal));
    };
    let interpreted = read_by_a_literal(cx);
    // Only the calls the table holds now are computed. A node this reading
    // makes is a call on values, or a closed value, and has no argument to
    // replace.
    let made = closure.count();
    let mut tried = vec![0usize; made as usize];
    let mut run = Currying {
        cx,
        levels,
        locals,
        depth,
    };
    loop {
        let written = written_members(closure, terms);
        let closed = closed_members(run.cx, closure, terms)?;
        let mut merged = false;
        for at in 0..made {
            let node = Node(at);
            let Some(value) = terms.value(node) else {
                continue;
            };
            if is_written(value) {
                continue;
            }
            let Some(class) = closure.class(node) else {
                continue;
            };
            if closed.contains_key(&class) {
                continue;
            }
            let Some((head, args)) = uncurry(closure, node) else {
                continue;
            };
            let mut replaced = 0usize;
            let (mut literal, mut open) = (false, false);
            let mut with = Vec::with_capacity(args.len());
            for (arg, congruent) in args {
                let class = closure.class(arg);
                let member = class.and_then(|class| written.get(&class).copied());
                let own = terms.value(arg).is_some_and(is_written);
                let closed_class = class.is_some_and(|class| closed.contains_key(&class));
                match member {
                    Some(member) if congruent && !own && member != arg => {
                        with.push((member, congruent));
                        replaced = replaced.saturating_add(1);
                        literal |= closed_class;
                    }
                    _ => with.push((arg, congruent)),
                }
                open |= !closed_class;
            }
            // A call 3.1 reads by a literal, on a literal and on an argument
            // that is none, is a term as it stands: it is not computed.
            let by_a_literal =
                literal && open && is_read_by_a_literal(terms, closure, head, &interpreted);
            let Some(slot) = tried.get_mut(at as usize) else {
                continue;
            };
            if replaced <= *slot {
                continue;
            }
            *slot = replaced;
            let Some(term) = call_term(run.cx, closure, terms, head, &with)? else {
                continue;
            };
            let call = eval_at(run.cx, &fresh_env(run.cx.region(), depth), term, 0)?;
            let result = match by_a_literal {
                true => Ok(None),
                false => closed_value(run.cx, &call),
            };
            let result = match result {
                Ok(Some(result)) => Some(result),
                Ok(None) if by_a_literal => None,
                Ok(None) => continue,
                Err(CoreError::TooDeep) => {
                    deep.push(call);
                    continue;
                }
                Err(error) => return Err(error),
            };
            // The call on the values, with each argument at the place and
            // with the flag it has in the call it stands for, so that the
            // closure merges the two by congruence.
            let mut built = head;
            for (arg, congruent) in &with {
                built = closure.node(Shape::Apply {
                    fun: built,
                    arg: *arg,
                    congruent: *congruent,
                });
            }
            if built == Node::NONE {
                continue;
            }
            if terms.at(built).is_none() {
                terms.record(built, Known::written(call, term));
            }
            let Some(result) = result else {
                // The call on the literals is in the class of the call by
                // congruence, and is read as a term where it is named.
                by_literal.push(built);
                continue;
            };
            let (Some(term), Some(ty)) = (
                terms.term(run.cx, built)?,
                terms.ty(run.cx, run.levels, run.locals, built)?,
            ) else {
                continue;
            };
            let target = match run.node(closure, terms, &result, 0) {
                Ok(target) => target,
                Err(CoreError::TooDeep) => continue,
                Err(error) => return Err(error),
            };
            if target == Node::NONE || closure.same(built, target) {
                continue;
            }
            // `refl` of the call proves it equal to what it computes to.
            let same = refl_at(run.cx, refl, ty, term);
            let reason = u32::try_from(reasons.hypotheses.len()).unwrap_or(u32::MAX);
            reasons.hypotheses.push(same);
            closure.merge(built, target, Reason::Hypothesis(reason));
            merged = true;
        }
        if !merged {
            return Ok((deep, by_literal));
        }
    }
}

/// The arguments of a call of a function 3.1 reads by a literal, when a
/// value is one: an atom of this form is a term once the closure proves an
/// argument a literal.
pub fn read_by_a_literal_on<'r>(cx: &Cx<'r>, value: &Value<'r>) -> Option<Vec<Value<'r>>> {
    let (Value::Rigid(Head::Global(id, ..), spine)
    | Value::Unfold(UnfoldHead::Global(id, ..), spine, _)) = value
    else {
        return None;
    };
    if !read_by_a_literal(cx).contains(id) {
        return None;
    }
    let mut args = Vec::new();
    for elim in spine.iter() {
        let Elim::App(given) = elim else {
            return None;
        };
        args.extend(given.iter().cloned());
    }
    Some(args)
}

/// The functions 3.1 reads by a literal (`lang.md` 3.1, "Terms"): a call of
/// one of them on a literal is a term of the problem, where a call on two
/// unknowns is an atom.
fn read_by_a_literal<'r>(cx: &Cx<'r>) -> Vec<GlobalId> {
    let builtins = cx.signature().builtins();
    [
        library::Known::PreludeNaturalProduct,
        library::Known::PreludeNaturalTotalQuotient,
        library::Known::PreludeNaturalTotalRemainder,
        library::Known::PreludeIntegerProduct,
        library::Known::PreludeIntegerTotalQuotient,
        library::Known::PreludeIntegerTotalRemainder,
        library::Known::PreludeFlooredQuotient,
        library::Known::PreludeModulo,
    ]
    .into_iter()
    .filter_map(|known| builtins.global(known))
    .collect()
}

/// Whether the head of a call of the table is one of `interpreted`.
fn is_read_by_a_literal<'r>(
    terms: &Terms<'r>,
    closure: &Closure,
    head: Node,
    interpreted: &[GlobalId],
) -> bool {
    let Some(Shape::Const(leaf)) = closure.shape(head) else {
        return false;
    };
    match terms.head_value(leaf) {
        Some(
            Value::Rigid(Head::Global(id, ..), spine)
            | Value::Unfold(UnfoldHead::Global(id, ..), spine, _),
        ) if spine.is_empty() => interpreted.contains(id),
        _ => false,
    }
}

/// For each class of the closure, the first node of it that is a closed
/// value: written with a constructor or a literal, and naming no local.
/// These are what [`evaluate`] reads an atom as.
pub fn closed_members<'r>(
    cx: &mut Cx<'r>,
    closure: &mut Closure,
    terms: &Terms<'r>,
) -> Result<BTreeMap<Node, Node>, CoreError> {
    let mut found = BTreeMap::new();
    for at in 0..closure.count() {
        let node = Node(at);
        let Some(value) = terms.value(node) else {
            continue;
        };
        if !is_written(value) {
            continue;
        }
        let Some(class) = closure.class(node) else {
            continue;
        };
        if found.contains_key(&class) {
            continue;
        }
        match quote_at(cx, Lvl(0), value, QuoteMode::Folded, 0) {
            Ok(_) => {
                found.insert(class, node);
            }
            Err(CoreError::BadId) => {}
            Err(error) => return Err(error),
        }
    }
    Ok(found)
}

/// For each class of the closure, the first node of it written with a
/// constructor or a literal, closed or not: `[x, 2]` is one, and the length
/// of it is closed.
fn written_members<'r>(closure: &mut Closure, terms: &Terms<'r>) -> BTreeMap<Node, Node> {
    let mut found = BTreeMap::new();
    for at in 0..closure.count() {
        let node = Node(at);
        if !terms.value(node).is_some_and(is_written) {
            continue;
        }
        if let Some(class) = closure.class(node) {
            found.entry(class).or_insert(node);
        }
    }
    found
}

/// Whether a value is written with a constructor or a literal at its head.
fn is_written<'r>(value: &Value<'r>) -> bool {
    matches!(
        value,
        Value::Ctor(..) | Value::Tuple(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_)
    )
}

/// The term of a call of the table on other arguments, in the scope of the
/// table: the head applied to them, or the field of the one argument.
fn call_term<'r>(
    cx: &mut Cx<'r>,
    closure: &Closure,
    terms: &Terms<'r>,
    head: Node,
    args: &[(Node, bool)],
) -> Result<Option<TermId>, CoreError> {
    let Some(depth) = terms.depth() else {
        return Ok(None);
    };
    let Some(Shape::Const(leaf)) = closure.shape(head) else {
        return Ok(None);
    };
    let mut given = Vec::with_capacity(args.len());
    for (arg, _) in args {
        let Some(term) = terms.term(cx, *arg)? else {
            return Ok(None);
        };
        given.push(term);
    }
    if let Some((number, name)) = terms.field_of(leaf) {
        let [base] = given.as_slice() else {
            return Ok(None);
        };
        let term = cx
            .store_mut()
            .add(Term::Proj(*base, number, name), Origin::CHECKER);
        return Ok(Some(term));
    }
    let Some(value) = terms.head_value(leaf) else {
        return Ok(None);
    };
    let value = *value;
    let head = quote_at(cx, depth, &value, QuoteMode::Folded, 0)?;
    Ok(Some(apply(cx, head, &given)))
}

/// What a value computes to, when that is a closed value: its full normal
/// form names no local and is written with a constructor or a literal. The
/// calls it may take are counted, as [`computed`] counts them.
fn closed_value<'r>(cx: &mut Cx<'r>, value: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
    // A repeat of a closed count is read as it is written, and a long one
    // is never its cells (`lang.md` 2.11): it is closed where its copy is.
    let glued = force_at_with(cx, *value, 0, Unfolding::No)?;
    if let Some((elem, _, item)) = lus_core::eval::repeat_of(cx, &glued, 0)? {
        let names =
            |of: &Value<'r>, cx: &mut Cx<'r>| quote_at(cx, Lvl(0), of, QuoteMode::Folded, 0);
        return Ok(match (names(&elem, cx), names(&item, cx)) {
            (Ok(_), Ok(_)) => Some(glued),
            (Err(CoreError::BadId), _) | (_, Err(CoreError::BadId)) => None,
            (Err(error), _) | (_, Err(error)) => return Err(error),
        });
    }
    let allowed = cx.work_left();
    let before = cx.set_work(allowed.min(MAX_CALLS));
    let normal = quote_at(cx, Lvl(0), value, QuoteMode::Unfolded, 0);
    let spent = allowed.min(MAX_CALLS).saturating_sub(cx.work_left());
    cx.set_work(match before {
        u64::MAX => u64::MAX,
        left => left.saturating_sub(spent),
    });
    let normal = match normal {
        Ok(normal) => normal,
        Err(CoreError::BadId) => return Ok(None),
        Err(error) => return Err(error),
    };
    let result = eval_at(cx, &Env::empty(), normal, 0)?;
    let result = force_at_with(cx, result, 0, Unfolding::No)?;
    Ok(is_written(&result).then_some(result))
}

/// An environment of one variable for each of `depth` binders.
fn fresh_env<'r>(region: &'r Region, depth: Lvl) -> Env<'r> {
    Env::empty().extend(region, (0..depth.0).map(|at| Value::var(Lvl(at))))
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::testing::Builder;

    /// `match s { .Box(x) { body } }` on `Box = type { Box(x: Type) }`,
    /// with one hypothesis of type `hypothesis` after the field, and the
    /// scrutinee at index 5 so that it mentions none of the indices asked.
    fn boxed(b: &mut Builder, hypothesis: TermId, body: TermId) -> TermId {
        let boxed = b.declare_type("Box", &[], &[]);
        let sort = b.sort();
        let x = b.binder(Mark::Many, "x", sort);
        let ctor = b.declare_ctor(boxed, "Box", &[x], &[]);
        let scrutinee = b.var(5);
        let motive = b.sort();
        let taken = b.match_on(scrutinee, boxed, motive, &[(ctor, body)]);
        let h = b.erased("h", hypothesis);
        b.with_hypotheses(taken, 0, &[h])
    }

    /// Whether the term mentions the variable at `ix`.
    fn asks(b: &mut Builder, term: TermId, ix: u32) -> bool {
        let region = Region::new();
        let cx = b.take_cx(&region);
        mentions(&cx, term, ix, 0) == Ok(true)
    }

    #[test]
    fn the_type_of_a_hypothesis_stands_under_the_fields() {
        // Under [x], index 1 is index 0 outside.
        let mut b = Builder::new();
        let hypothesis = b.var(1);
        let body = b.var(0);
        let term = boxed(&mut b, hypothesis, body);
        assert!(asks(&mut b, term, 0));
    }

    #[test]
    fn the_body_of_a_branch_stands_under_its_hypotheses() {
        // Under [x, h], index 3 is index 1 outside, and not index 0.
        for (ix, expected) in [(1, true), (0, false)] {
            let mut b = Builder::new();
            let hypothesis = b.var(0);
            let body = b.var(3);
            let term = boxed(&mut b, hypothesis, body);
            assert_eq!(asks(&mut b, term, ix), expected, "index {ix}");
        }
    }
}
