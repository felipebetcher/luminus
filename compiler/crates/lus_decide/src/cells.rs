//! The steps of the contents (`lang.md` 3.1, "Contents"): a rewriting layer
//! between decided arithmetic and decided equality.
//!
//! The content of an array is a list of cells, and what a read needs is the
//! cell at an index. [`normalize`] brings every `cell_at` and every `length`
//! of a content term to a constructor where it can, one step at a time. Each
//! step is a lemma of the prelude, and each condition a step needs is asked of
//! 3.1 under the hypotheses in scope and answered with a decided term. So what
//! comes out is a chain of lemma applications that the core checks like any
//! other term, and nothing here is trusted.
//!
//! When 3.1 decides neither `Eq(i, j)` nor its negation at a read over a
//! write, [`reach`] checks the goal twice, once under each, and it holds when
//! both sides give the constructor it needs. More than [`MAX_SPLITS`] such
//! splits is a limit of the compiler, not of the language.
//!
//! [`full`] is what a read asks: the 3.2 closure of `cell_at(content, i)`,
//! after the steps, holds a term `.Init(v)`, and `v` is what is read.
//!
//! The functions, the constructors and the lemmas of the prelude are known by
//! the ids of [`CellNames`], which the caller hands in.

use lus_core::arith::translate::{Translated, translate};
use lus_core::check::typing::{Locals, type_of_at};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, Unfolding, eval_at, force_at, force_at_with};
use lus_core::ids::{CtorId, GlobalId, Ix, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote_at};
use lus_core::signature::{Builtins, Signature};
use lus_core::store::Evidence;
use lus_core::term::{Binder, DecidedData, PiClass, Term, Written};
use lus_core::value::{Elim, Head, UnfoldHead, Value};

use crate::closure::{Closure, Node, Reason};
use crate::omega::{Decision, decide};
use crate::proof::{Reasons, Terms, computed, curry, proof};

/// The most splits on an undecided equality one question may take
/// (`lang.md` 3.1). Past it the answer is [`Reach::Limit`].
pub const MAX_SPLITS: u32 = 8;

/// How deep a step may ask for another normalization: a condition on a
/// `length` normalizes that `length` first, and its own steps may ask again.
const MAX_NESTING: u32 = 8;

/// How deep one term is walked. A content is a short chain of writes in any
/// real program; a longer one is left as it is, which loses a step and never
/// makes one up.
const MAX_WALK: u32 = 200;

// ---- the names -----------------------------------------------------------------

/// The lemmas of the prelude that the steps are (`lang.md` 3.1).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Lemma {
    /// `cell_at(update(c, i, v), i)` is `v` when `i` is in range.
    CellAtUpdateSame,
    /// `cell_at(update(c, i, v), j)` is `cell_at(c, j)` when `i` is not `j`.
    CellAtUpdateOther,
    /// A read on the left of an `append`.
    CellAtAppendLeft,
    /// A read on the right of an `append`.
    CellAtAppendRight,
    /// A read in range of a `replicate`.
    CellAtReplicate,
    /// A read of a full array.
    CellAtCells,
    /// A read of the left piece of a split.
    CellAtTake,
    /// A read of the right piece of a split.
    CellAtDrop,
    /// A write keeps the length.
    LengthUpdate,
    /// The length of an `append` is the sum.
    LengthAppend,
    /// The length of a `take` that fits.
    LengthTake,
    /// The length of a `drop`, truncated.
    LengthDrop,
    /// `cells` keeps the length.
    LengthCells,
    /// The length of a `replicate` is its count.
    LengthReplicate,
    /// `set_nth` keeps the length.
    LengthSetNth,
    /// A write in the full part of an array is a `set_nth` of its items.
    SetNthAppend,
}

impl Lemma {
    /// Every lemma, in the order [`CellNames::lemmas`] holds them.
    pub const ALL: [Lemma; 16] = [
        Lemma::CellAtUpdateSame,
        Lemma::CellAtUpdateOther,
        Lemma::CellAtAppendLeft,
        Lemma::CellAtAppendRight,
        Lemma::CellAtReplicate,
        Lemma::CellAtCells,
        Lemma::CellAtTake,
        Lemma::CellAtDrop,
        Lemma::LengthUpdate,
        Lemma::LengthAppend,
        Lemma::LengthTake,
        Lemma::LengthDrop,
        Lemma::LengthCells,
        Lemma::LengthReplicate,
        Lemma::LengthSetNth,
        Lemma::SetNthAppend,
    ];

    /// The name the prelude gives the lemma.
    pub fn name(self) -> &'static str {
        match self {
            Lemma::CellAtUpdateSame => "cell_at_update_same",
            Lemma::CellAtUpdateOther => "cell_at_update_other",
            Lemma::CellAtAppendLeft => "cell_at_append_left",
            Lemma::CellAtAppendRight => "cell_at_append_right",
            Lemma::CellAtReplicate => "cell_at_replicate",
            Lemma::CellAtCells => "cell_at_cells",
            Lemma::CellAtTake => "cell_at_take",
            Lemma::CellAtDrop => "cell_at_drop",
            Lemma::LengthUpdate => "length_update",
            Lemma::LengthAppend => "length_append",
            Lemma::LengthTake => "length_take",
            Lemma::LengthDrop => "length_drop",
            Lemma::LengthCells => "length_cells",
            Lemma::LengthReplicate => "length_replicate",
            Lemma::LengthSetNth => "length_set_nth",
            Lemma::SetNthAppend => "set_nth_append",
        }
    }
}

/// The ids of what the steps read and write: the functions of the prelude
/// over lists and cells, the constructors of `Cell` and `List`, and the
/// lemmas.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CellNames {
    /// `cell_at`.
    pub cell_at: GlobalId,
    /// `update`.
    pub update: GlobalId,
    /// `append`.
    pub append: GlobalId,
    /// `replicate`.
    pub replicate: GlobalId,
    /// `cells`.
    pub cells: GlobalId,
    /// `take`.
    pub take: GlobalId,
    /// `drop`.
    pub drop: GlobalId,
    /// `length`.
    pub length: GlobalId,
    /// `set_nth`.
    pub set_nth: GlobalId,
    /// `Cell`.
    pub cell: TypeConId,
    /// `Cell.Uninit`.
    pub uninit: CtorId,
    /// `Cell.Init`.
    pub init: CtorId,
    /// `List`.
    pub list: TypeConId,
    /// `List.Nil`.
    pub nil: CtorId,
    /// `List.Cons`.
    pub cons: CtorId,
    /// The lemmas, in the order of [`Lemma::ALL`].
    pub lemmas: [GlobalId; 16],
}

impl CellNames {
    /// The id of a lemma.
    pub fn lemma(&self, lemma: Lemma) -> GlobalId {
        // `Lemma` has sixteen variants numbered from zero, one for each slot.
        self.lemmas[lemma as usize]
    }

    /// Reads the ids from a signature: `Cell` and `cells` by their fields of
    /// `Builtins`, and the rest by the names the prelude gives them, which
    /// `text` reads. A name defined twice is taken where it is first defined,
    /// which is the prelude, since it is elaborated first. `None` when one
    /// of them is missing.
    pub fn from_signature(
        signature: &Signature,
        text: &dyn Fn(Name) -> String,
    ) -> Option<CellNames> {
        let builtins = signature.builtins();
        let cell = builtins.cell?;
        let cells = builtins.cells?;
        let wanted = [
            "cell_at",
            "update",
            "append",
            "replicate",
            "take",
            "drop",
            "length",
            "set_nth",
        ];
        let mut found: Vec<Option<GlobalId>> = vec![None; wanted.len()];
        let mut lemmas: Vec<Option<GlobalId>> = vec![None; Lemma::ALL.len()];
        for number in 0..signature.global_count() {
            let id = GlobalId::new(number);
            let Some(decl) = signature.global(id) else {
                continue;
            };
            let name = text(decl.name);
            if let Some(at) = wanted.iter().position(|w| *w == name)
                && let Some(slot) = found.get_mut(at)
                && slot.is_none()
            {
                *slot = Some(id);
            }
            if let Some(at) = Lemma::ALL.iter().position(|l| l.name() == name)
                && let Some(slot) = lemmas.get_mut(at)
                && slot.is_none()
            {
                *slot = Some(id);
            }
        }
        let ctor_named = |type_con: TypeConId, name: &str| -> Option<CtorId> {
            let decl = signature.type_con(type_con)?;
            decl.ctors.iter().copied().find(|&ctor| {
                signature
                    .ctor(ctor)
                    .is_some_and(|decl| text(decl.name) == name)
            })
        };
        let list = (0..signature.type_con_count())
            .map(TypeConId::new)
            .find(|&id| {
                signature
                    .type_con(id)
                    .is_some_and(|decl| text(decl.name) == "List")
            })?;
        let lemma_ids: Vec<GlobalId> = lemmas.into_iter().collect::<Option<Vec<GlobalId>>>()?;
        let lemma_ids: [GlobalId; 16] = lemma_ids.try_into().ok()?;
        let get = |at: usize| found.get(at).copied().flatten();
        Some(CellNames {
            cell_at: get(0)?,
            update: get(1)?,
            append: get(2)?,
            replicate: get(3)?,
            cells,
            take: get(4)?,
            drop: get(5)?,
            length: get(6)?,
            set_nth: get(7)?,
            cell,
            uninit: ctor_named(cell, "Uninit")?,
            init: ctor_named(cell, "Init")?,
            list,
            nil: ctor_named(list, "Nil")?,
            cons: ctor_named(list, "Cons")?,
            lemmas: lemma_ids,
        })
    }
}

// ---- the scope -----------------------------------------------------------------

/// What every question of one content is asked under: the names, the binders
/// in scope and the hypotheses (`lang.md` 3.1).
pub struct Scope<'a> {
    /// The ids of the prelude.
    pub names: &'a CellNames,
    /// The levels of the run, which conversion and typing record into.
    pub levels: &'a mut LevelGraph,
    /// The binders the content stands under. A decided term is closed over
    /// all of them, and a split pushes its hypothesis here.
    pub locals: &'a mut Locals,
    /// Each hypothesis as the value of its proof and its type.
    hypotheses: Vec<(Value, Value)>,
}

impl<'a> Scope<'a> {
    /// A scope over `locals`, with the hypotheses given as a proof term of
    /// that scope and its type.
    pub fn new(
        cx: &Cx,
        names: &'a CellNames,
        levels: &'a mut LevelGraph,
        locals: &'a mut Locals,
        hypotheses: &[(TermId, Value)],
    ) -> Result<Scope<'a>, CoreError> {
        let mut read = Vec::with_capacity(hypotheses.len());
        for (term, ty) in hypotheses {
            read.push((eval_at(cx, locals.env(), *term, 0)?, ty.clone()));
        }
        Ok(Scope {
            names,
            levels,
            locals,
            hypotheses: read,
        })
    }

    /// How many binders are in scope.
    pub fn depth(&self) -> Lvl {
        self.locals.depth()
    }
}

// ---- the steps -----------------------------------------------------------------

/// What justifies one step.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rule {
    /// A lemma of the prelude.
    Lemma(Lemma),
    /// An `Eq` hypothesis in scope, by its number, which gives the content a
    /// constructor at its head (`lang.md` 3.2).
    Hypothesis(u32),
    /// Computation: the term computes to a constructor, and `Refl` proves it.
    Computation,
}

/// A condition a step needed, decided by 3.1.
#[derive(Clone, Debug)]
pub struct Side {
    /// What was decided: `Lt`, `Le`, `Eq(Nat, ..)` or `Not(Eq(Nat, ..))`.
    pub goal: Value,
    /// The decided term, in the scope of the step.
    pub proof: TermId,
}

/// One step: a subterm rewritten by a rule.
#[derive(Clone, Debug)]
pub struct Step {
    /// What justifies it.
    pub rule: Rule,
    /// The conditions it needed, decided.
    pub sides: Vec<Side>,
    /// Where the subterm stands: the argument positions from the root of the
    /// term, every argument of a call counted.
    pub path: Vec<u32>,
    /// The subterm before.
    pub redex: Value,
    /// The subterm after.
    pub contractum: Value,
    /// The type of both.
    pub ty: Value,
    /// A term of `Eq(ty, redex, contractum)`: the lemma applied to its
    /// arguments and its decided conditions.
    pub proof: TermId,
}

/// A term brought as far as the steps take it.
#[derive(Clone, Debug)]
pub struct Normal {
    /// The term as it was given.
    pub from: Value,
    /// The term after the steps.
    pub term: Value,
    /// The steps, in the order they were taken.
    pub steps: Vec<Step>,
    /// The first read over a write whose two indices 3.1 decided neither equal
    /// nor apart: the index written and the index read.
    pub undecided: Option<(Value, Value)>,
}

/// What [`normalize`] gathers on its way.
#[derive(Default)]
struct Gathered {
    steps: Vec<Step>,
    undecided: Option<(Value, Value)>,
}

/// Where a subterm stands, which says which steps may fire at its head.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// Anywhere else.
    Free,
    /// The list a `cell_at` or a `length` reads. A write there is read over
    /// by the step of the reader and is not turned into a `set_nth`, and a
    /// hypothesis may give it a constructor.
    Read,
}

/// Brings every `cell_at` and every `length` under `term` to a constructor
/// where the steps of `lang.md` 3.1 can, asking 3.1 for each condition.
pub fn normalize(cx: &mut Cx, scope: &mut Scope<'_>, term: &Value) -> Result<Normal, CoreError> {
    normalize_at(cx, scope, term, 0)
}

fn normalize_at(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    term: &Value,
    nesting: u32,
) -> Result<Normal, CoreError> {
    let mut gathered = Gathered::default();
    let mut path = Vec::new();
    let mut run = Run {
        cx,
        scope,
        gathered: &mut gathered,
        nesting,
    };
    let normal = run.walk(term, &mut path, Place::Free, 0)?;
    Ok(Normal {
        from: term.clone(),
        term: normal,
        steps: gathered.steps,
        undecided: gathered.undecided,
    })
}

/// The head of a call or of a constructor.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Callee {
    Global(GlobalId),
    Ctor(CtorId),
}

impl Callee {
    fn term(self) -> Term {
        match self {
            Callee::Global(id) => Term::Global(id),
            Callee::Ctor(id) => Term::Ctor(id),
        }
    }
}

/// A value split into its head and its arguments, when it is a call of a
/// global with one list of arguments or a constructor.
fn parts(cx: &Cx, value: &Value, rec: u32) -> Result<Option<(Callee, Vec<Value>)>, CoreError> {
    let forced = force_at_with(cx, value.clone(), rec, Unfolding::No)?;
    Ok(match &forced {
        Value::Rigid(Head::Global(id), spine) | Value::Unfold(UnfoldHead::Global(id), spine, _) => {
            match spine.as_slice() {
                [Elim::App(args)] => Some((Callee::Global(*id), args.to_vec())),
                _ => None,
            }
        }
        Value::Ctor(id, args) => Some((Callee::Ctor(*id), args.to_vec())),
        _ => None,
    })
}

/// The call of a global with these arguments, or `None`.
fn call_of(cx: &Cx, value: &Value, id: GlobalId) -> Result<Option<Vec<Value>>, CoreError> {
    Ok(match parts(cx, value, 0)? {
        Some((Callee::Global(found), args)) if found == id => Some(args),
        _ => None,
    })
}

/// The walk over one term, with what it gathers.
struct Run<'r, 's> {
    cx: &'r mut Cx,
    scope: &'r mut Scope<'s>,
    gathered: &'r mut Gathered,
    nesting: u32,
}

impl Run<'_, '_> {
    /// The positions a head's arguments are walked at. Nothing depends on any
    /// of them, so `cong` rewrites there (`lang.md` 3.2); the type argument
    /// of each function is left alone.
    ///
    /// A list inside a list that is read is read too: a write under a
    /// reader is read over, whatever stands between them.
    fn positions(&self, head: Callee, place: Place) -> Vec<(usize, Place)> {
        let n = self.scope.names;
        let builtins = *self.cx.signature().builtins();
        match head {
            Callee::Global(id) if id == n.cell_at => vec![(1, Place::Read), (2, Place::Free)],
            Callee::Global(id) if id == n.length => vec![(1, Place::Read)],
            Callee::Global(id) if id == n.update => {
                vec![(1, place), (2, Place::Free), (3, Place::Free)]
            }
            Callee::Global(id) if id == n.set_nth => {
                vec![(1, Place::Free), (2, Place::Free), (3, Place::Free)]
            }
            Callee::Global(id) if id == n.append => vec![(1, place), (2, place)],
            Callee::Global(id) if id == n.take || id == n.drop => {
                vec![(1, Place::Free), (2, place)]
            }
            Callee::Global(id) if id == n.replicate => vec![(1, Place::Free), (2, Place::Free)],
            Callee::Global(id) if id == n.cells => vec![(1, Place::Free)],
            Callee::Global(id) if Some(id) == builtins.add || Some(id) == builtins.sub => {
                vec![(0, Place::Free), (1, Place::Free)]
            }
            Callee::Ctor(id) if id == n.init => vec![(1, Place::Free)],
            Callee::Ctor(id) if id == n.cons => vec![(1, Place::Free), (2, Place::Free)],
            Callee::Ctor(id) if Some(id) == builtins.succ => vec![(0, Place::Free)],
            _ => Vec::new(),
        }
    }

    /// True when a list has a head the steps read: a function of the prelude
    /// over lists or a constructor of `List`.
    fn known_list(&self, value: &Value) -> Result<bool, CoreError> {
        let n = self.scope.names;
        Ok(match parts(self.cx, value, 0)? {
            Some((Callee::Global(id), _)) => [
                n.update,
                n.append,
                n.replicate,
                n.cells,
                n.take,
                n.drop,
                n.set_nth,
            ]
            .contains(&id),
            Some((Callee::Ctor(id), _)) => id == n.nil || id == n.cons,
            None => false,
        })
    }

    /// One term: its arguments first, then the step at its head, then the
    /// result again.
    fn walk(
        &mut self,
        value: &Value,
        path: &mut Vec<u32>,
        place: Place,
        rec: u32,
    ) -> Result<Value, CoreError> {
        if rec >= MAX_WALK {
            return Ok(value.clone());
        }
        let next = rec.saturating_add(1);
        if place == Place::Read
            && !self.known_list(value)?
            && let Some(rewritten) = self.by_hypothesis(value, path)?
        {
            return self.walk(&rewritten, path, place, next);
        }
        let Some((head, mut args)) = parts(self.cx, value, rec)? else {
            return Ok(value.clone());
        };
        let positions = self.positions(head, place);
        if positions.is_empty() {
            return Ok(value.clone());
        }
        let mut changed = false;
        for (at, inner) in positions {
            let Some(arg) = args.get(at).cloned() else {
                continue;
            };
            let before = self.gathered.steps.len();
            path.push(u32::try_from(at).unwrap_or(u32::MAX));
            let walked = self.walk(&arg, path, inner, next);
            path.pop();
            let walked = walked?;
            if self.gathered.steps.len() != before
                && let Some(slot) = args.get_mut(at)
            {
                *slot = walked;
                changed = true;
            }
        }
        let current = if changed {
            self.value(head.term(), &args)?
        } else {
            value.clone()
        };
        match self.step(&current, head, &args, path, place)? {
            Some(contractum) => self.walk(&contractum, path, place, next),
            None => Ok(current),
        }
    }

    /// The step at the head of a term whose arguments are walked, which
    /// records itself and gives the contractum, or `None`.
    fn step(
        &mut self,
        current: &Value,
        head: Callee,
        args: &[Value],
        path: &[u32],
        place: Place,
    ) -> Result<Option<Value>, CoreError> {
        let n = *self.scope.names;
        match head {
            Callee::Global(id) if id == n.cell_at => {
                let [t, content, index] = args else {
                    return Ok(None);
                };
                if let Some(found) = self.read_step(current, t, content, index, path)? {
                    return Ok(Some(found));
                }
                let ty = self.cell_ty(t)?;
                self.computation(current, path, ty)
            }
            Callee::Global(id) if id == n.length => {
                let [_, list] = args else {
                    return Ok(None);
                };
                if let Some(found) = self.length_step(current, list, path)? {
                    return Ok(Some(found));
                }
                let nat = self.nat_ty()?;
                self.computation(current, path, nat)
            }
            Callee::Global(id) if id == n.update && place == Place::Free => {
                self.set_nth_step(current, args, path)
            }
            _ => Ok(None),
        }
    }

    /// `cell_at(content, j)` by the head of `content`.
    fn read_step(
        &mut self,
        current: &Value,
        t: &Value,
        content: &Value,
        index: &Value,
        path: &[u32],
    ) -> Result<Option<Value>, CoreError> {
        let n = *self.scope.names;
        let cell_ty = self.cell_ty(t)?;
        let Some((Callee::Global(id), inner)) = parts(self.cx, content, 0)? else {
            return Ok(None);
        };
        if id == n.update {
            let [_, c, k, w] = inner.as_slice() else {
                return Ok(None);
            };
            let apart = self.not_equal(k, index)?;
            if let Some(proof) = self.decide(&apart)? {
                let sides = vec![Side { goal: apart, proof }];
                let instance =
                    self.lemma(Lemma::CellAtUpdateOther, &[t, c, k, index, w], &[proof])?;
                return self.record(
                    Rule::Lemma(Lemma::CellAtUpdateOther),
                    sides,
                    path,
                    current,
                    cell_ty,
                    instance,
                );
            }
            let equal = self.equal(index, k)?;
            let Some(same_proof) = self.decide(&equal)? else {
                if self.gathered.undecided.is_none() {
                    self.gathered.undecided = Some((k.clone(), index.clone()));
                }
                return Ok(None);
            };
            let length = self.length_of(c, t)?;
            let in_range = self.lt(k, &length)?;
            let Some(range_proof) = self.decide(&in_range)? else {
                return Ok(None);
            };
            let at_k = self.lemma(Lemma::CellAtUpdateSame, &[t, c, k, w], &[range_proof])?;
            let mut sides = vec![Side {
                goal: in_range,
                proof: range_proof,
            }];
            let instance = if self.convertible(index, k)? {
                at_k
            } else {
                // `cell_at(upd, j)` is `cell_at(upd, k)` by `cong` over the
                // decided `Eq(j, k)`, and that is `w` by the lemma at `k`.
                sides.push(Side {
                    goal: equal,
                    proof: same_proof,
                });
                let nat = self.nat_ty()?;
                let moved = self.value(
                    Term::Global(n.cell_at),
                    &[t.clone(), content.clone(), k.clone()],
                )?;
                let family = self.family(current, &[2], &nat)?;
                let lifted = self.cong((&nat, &cell_ty), family, (index, k), same_proof)?;
                self.trans(&cell_ty, (current, &moved, w), lifted, at_k)?
            };
            return self.record(
                Rule::Lemma(Lemma::CellAtUpdateSame),
                sides,
                path,
                current,
                cell_ty,
                instance,
            );
        }
        if id == n.append {
            let [_, l, r] = inner.as_slice() else {
                return Ok(None);
            };
            let length = self.length_of(l, t)?;
            let left = self.lt(index, &length)?;
            if let Some(proof) = self.decide(&left)? {
                let instance = self.lemma(Lemma::CellAtAppendLeft, &[t, l, r, index], &[proof])?;
                let sides = vec![Side { goal: left, proof }];
                return self.record(
                    Rule::Lemma(Lemma::CellAtAppendLeft),
                    sides,
                    path,
                    current,
                    cell_ty,
                    instance,
                );
            }
            let right = self.le(&length, index)?;
            if let Some(proof) = self.decide(&right)? {
                let instance = self.lemma(Lemma::CellAtAppendRight, &[t, l, r, index], &[proof])?;
                let sides = vec![Side { goal: right, proof }];
                return self.record(
                    Rule::Lemma(Lemma::CellAtAppendRight),
                    sides,
                    path,
                    current,
                    cell_ty,
                    instance,
                );
            }
            return Ok(None);
        }
        if id == n.replicate {
            let [_, count, item] = inner.as_slice() else {
                return Ok(None);
            };
            let in_range = self.lt(index, count)?;
            let Some(proof) = self.decide(&in_range)? else {
                return Ok(None);
            };
            let instance =
                self.lemma(Lemma::CellAtReplicate, &[t, count, item, index], &[proof])?;
            let sides = vec![Side {
                goal: in_range,
                proof,
            }];
            return self.record(
                Rule::Lemma(Lemma::CellAtReplicate),
                sides,
                path,
                current,
                cell_ty,
                instance,
            );
        }
        if id == n.cells {
            let [_, items] = inner.as_slice() else {
                return Ok(None);
            };
            let length = self.value(Term::Global(n.length), &[t.clone(), items.clone()])?;
            let in_bounds = self.lt(index, &length)?;
            let Some(proof) = self.decide(&in_bounds)? else {
                return Ok(None);
            };
            let instance = self.lemma(Lemma::CellAtCells, &[t, items, index], &[proof])?;
            let sides = vec![Side {
                goal: in_bounds,
                proof,
            }];
            return self.record(
                Rule::Lemma(Lemma::CellAtCells),
                sides,
                path,
                current,
                cell_ty,
                instance,
            );
        }
        if id == n.take {
            let [_, count, c] = inner.as_slice() else {
                return Ok(None);
            };
            let in_range = self.lt(index, count)?;
            let Some(proof) = self.decide(&in_range)? else {
                return Ok(None);
            };
            let instance = self.lemma(Lemma::CellAtTake, &[t, c, count, index], &[proof])?;
            let sides = vec![Side {
                goal: in_range,
                proof,
            }];
            return self.record(
                Rule::Lemma(Lemma::CellAtTake),
                sides,
                path,
                current,
                cell_ty,
                instance,
            );
        }
        if id == n.drop {
            let [_, count, c] = inner.as_slice() else {
                return Ok(None);
            };
            let instance = self.lemma(Lemma::CellAtDrop, &[t, c, count, index], &[])?;
            return self.record(
                Rule::Lemma(Lemma::CellAtDrop),
                Vec::new(),
                path,
                current,
                cell_ty,
                instance,
            );
        }
        Ok(None)
    }

    /// `length(list)` by the head of `list`.
    fn length_step(
        &mut self,
        current: &Value,
        list: &Value,
        path: &[u32],
    ) -> Result<Option<Value>, CoreError> {
        let n = *self.scope.names;
        let nat = self.nat_ty()?;
        let Some((Callee::Global(id), inner)) = parts(self.cx, list, 0)? else {
            return Ok(None);
        };
        let (lemma, args, sides): (Lemma, Vec<Value>, Vec<Side>) = if id == n.update {
            let [t, c, i, v] = inner.as_slice() else {
                return Ok(None);
            };
            (
                Lemma::LengthUpdate,
                vec![t.clone(), c.clone(), i.clone(), v.clone()],
                Vec::new(),
            )
        } else if id == n.append {
            let [t, l, r] = inner.as_slice() else {
                return Ok(None);
            };
            (
                Lemma::LengthAppend,
                vec![t.clone(), l.clone(), r.clone()],
                Vec::new(),
            )
        } else if id == n.replicate {
            let [t, count, item] = inner.as_slice() else {
                return Ok(None);
            };
            (
                Lemma::LengthReplicate,
                vec![t.clone(), count.clone(), item.clone()],
                Vec::new(),
            )
        } else if id == n.cells {
            let [t, items] = inner.as_slice() else {
                return Ok(None);
            };
            (
                Lemma::LengthCells,
                vec![t.clone(), items.clone()],
                Vec::new(),
            )
        } else if id == n.take {
            let [t, count, items] = inner.as_slice() else {
                return Ok(None);
            };
            let length = self.value(Term::Global(n.length), &[t.clone(), items.clone()])?;
            let fits = self.le(count, &length)?;
            let Some(proof) = self.decide(&fits)? else {
                return Ok(None);
            };
            let fits_value = self.eval(proof)?;
            let sides = vec![Side { goal: fits, proof }];
            (
                Lemma::LengthTake,
                vec![t.clone(), items.clone(), count.clone(), fits_value],
                sides,
            )
        } else if id == n.drop {
            let [t, count, items] = inner.as_slice() else {
                return Ok(None);
            };
            (
                Lemma::LengthDrop,
                vec![t.clone(), items.clone(), count.clone()],
                Vec::new(),
            )
        } else if id == n.set_nth {
            let [t, items, i, v] = inner.as_slice() else {
                return Ok(None);
            };
            (
                Lemma::LengthSetNth,
                vec![t.clone(), items.clone(), i.clone(), v.clone()],
                Vec::new(),
            )
        } else {
            return Ok(None);
        };
        let refs: Vec<&Value> = args.iter().collect();
        let instance = self.lemma(lemma, &refs, &[])?;
        self.record(Rule::Lemma(lemma), sides, path, current, nat, instance)
    }

    /// `update(append(cells(items), spare), i, .Init(v))` is
    /// `append(cells(set_nth(items, i, v)), spare)` when `i` is below the
    /// length of `items`: the content of a `Vec` after a store.
    fn set_nth_step(
        &mut self,
        current: &Value,
        args: &[Value],
        path: &[u32],
    ) -> Result<Option<Value>, CoreError> {
        let n = *self.scope.names;
        let [t, c, i, written] = args else {
            return Ok(None);
        };
        let Some(inner) = call_of(self.cx, c, n.append)? else {
            return Ok(None);
        };
        let [_, full, spare] = inner.as_slice() else {
            return Ok(None);
        };
        let Some(cells_args) = call_of(self.cx, full, n.cells)? else {
            return Ok(None);
        };
        let [_, items] = cells_args.as_slice() else {
            return Ok(None);
        };
        let v = match parts(self.cx, written, 0)? {
            Some((Callee::Ctor(id), fields)) if id == n.init => match fields.as_slice() {
                [_, v] => v.clone(),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let length = self.value(Term::Global(n.length), &[t.clone(), items.clone()])?;
        let in_range = self.lt(i, &length)?;
        let Some(proof) = self.decide(&in_range)? else {
            return Ok(None);
        };
        let instance = self.lemma(Lemma::SetNthAppend, &[t, items, spare, i, &v], &[proof])?;
        let cell_ty = self.cell_ty(t)?;
        let ty = self.list_ty(&cell_ty)?;
        let sides = vec![Side {
            goal: in_range,
            proof,
        }];
        self.record(
            Rule::Lemma(Lemma::SetNthAppend),
            sides,
            path,
            current,
            ty,
            instance,
        )
    }

    /// A call that computes to a constructor, read as that constructor.
    fn computation(
        &mut self,
        current: &Value,
        path: &[u32],
        ty: Value,
    ) -> Result<Option<Value>, CoreError> {
        let read = computed(self.cx, current.clone(), 0)?;
        if !matches!(read, Value::Ctor(..) | Value::Nat(_)) {
            return Ok(None);
        }
        let Some(proof) = self.refl(&ty, &read)? else {
            return Ok(None);
        };
        self.gathered.steps.push(Step {
            rule: Rule::Computation,
            sides: Vec::new(),
            path: path.to_vec(),
            redex: current.clone(),
            contractum: read.clone(),
            ty,
            proof,
        });
        Ok(Some(read))
    }

    /// A list with no constructor at its head, rewritten by an `Eq`
    /// hypothesis in scope whose other side has one (`lang.md` 3.2).
    fn by_hypothesis(&mut self, value: &Value, path: &[u32]) -> Result<Option<Value>, CoreError> {
        let hypotheses = self.scope.hypotheses.clone();
        for (at, (proof, ty)) in hypotheses.iter().enumerate() {
            let Some((a_ty, left, right)) = self.sides_of_eq(ty)? else {
                continue;
            };
            let number = u32::try_from(at).unwrap_or(u32::MAX);
            let proof = self.quote(proof)?;
            if self.convertible(value, &left)? && self.known_list(&right)? {
                self.push_step(Rule::Hypothesis(number), path, value, &right, a_ty, proof);
                return Ok(Some(right));
            }
            if self.convertible(value, &right)? && self.known_list(&left)? {
                let Some(sym) = self.cx.signature().builtins().sym else {
                    continue;
                };
                let ty = self.quote(&a_ty)?;
                let (one, two) = (self.quote(&left)?, self.quote(&right)?);
                let turned = self.app(Term::Global(sym), &[ty, one, two, proof]);
                self.push_step(Rule::Hypothesis(number), path, value, &left, a_ty, turned);
                return Ok(Some(left));
            }
        }
        Ok(None)
    }

    fn push_step(
        &mut self,
        rule: Rule,
        path: &[u32],
        redex: &Value,
        contractum: &Value,
        ty: Value,
        proof: TermId,
    ) {
        self.gathered.steps.push(Step {
            rule,
            sides: Vec::new(),
            path: path.to_vec(),
            redex: redex.clone(),
            contractum: contractum.clone(),
            ty,
            proof,
        });
    }

    /// Records a step whose contractum is the right side of the type of its
    /// proof, and gives that contractum.
    fn record(
        &mut self,
        rule: Rule,
        sides: Vec<Side>,
        path: &[u32],
        current: &Value,
        ty: Value,
        proof: TermId,
    ) -> Result<Option<Value>, CoreError> {
        let proved = type_of_at(self.cx, self.scope.levels, self.scope.locals, proof, 0)?;
        let Some((_, _, contractum)) = self.sides_of_eq(&proved)? else {
            return Ok(None);
        };
        self.gathered.steps.push(Step {
            rule,
            sides,
            path: path.to_vec(),
            redex: current.clone(),
            contractum: contractum.clone(),
            ty,
            proof,
        });
        Ok(Some(contractum))
    }

    // ---- asking 3.1 --------------------------------------------------------------

    /// A decided term of `goal` in scope, or `None` when 3.1 does not decide
    /// it. The `length` of a content in the goal is normalized first, and the
    /// equation each normalization proves is one more hypothesis, since 3.1
    /// reads `length(cells(items))` and `length(items)` as two atoms.
    fn decide(&mut self, goal: &Value) -> Result<Option<TermId>, CoreError> {
        if self.nesting >= MAX_NESTING {
            return Ok(None);
        }
        let depth = self.scope.depth();
        let mut hypotheses: Vec<(TermId, Value)> = Vec::new();
        for (proof, ty) in self.scope.hypotheses.clone() {
            hypotheses.push((self.quote(&proof)?, ty));
        }
        let mut lengths = Vec::new();
        self.lengths_in(goal, &mut lengths, 0)?;
        for length in lengths {
            let normal =
                normalize_at(self.cx, self.scope, &length, self.nesting.saturating_add(1))?;
            if normal.steps.is_empty() {
                continue;
            }
            let Some(proof) = chain(self.cx, self.scope, &normal.from, &normal.steps)? else {
                continue;
            };
            let nat = self.nat_ty()?;
            let ty = self.equation(&nat, &normal.from, &normal.term)?;
            hypotheses.push((proof, ty));
        }
        let Ok(translated) = translate(self.cx, self.scope.levels, depth, goal, &hypotheses)?
        else {
            return Ok(None);
        };
        let Decision::Proved(certificate) = decide(&translated.problem, &goal_facts(&translated))
        else {
            return Ok(None);
        };
        let terms: Vec<TermId> = hypotheses.iter().map(|(term, _)| *term).collect();
        Ok(Some(decided(
            self.cx,
            self.scope.locals,
            goal,
            &terms,
            Evidence::Arithmetic(certificate),
        )?))
    }

    /// Every call of `length` in a proposition or a number, outermost first.
    fn lengths_in(
        &mut self,
        value: &Value,
        into: &mut Vec<Value>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_WALK {
            return Ok(());
        }
        let next = rec.saturating_add(1);
        let forced = force_at_with(self.cx, value.clone(), rec, Unfolding::No)?;
        let args: Vec<Value> = match &forced {
            Value::Rigid(Head::Global(id), spine)
            | Value::Unfold(UnfoldHead::Global(id), spine, _) => {
                if *id == self.scope.names.length {
                    into.push(forced.clone());
                    return Ok(());
                }
                match spine.as_slice() {
                    [Elim::App(args)] => args.to_vec(),
                    _ => Vec::new(),
                }
            }
            Value::Ctor(_, args) | Value::TypeCon(_, args) => args.to_vec(),
            _ => Vec::new(),
        };
        for arg in args {
            self.lengths_in(&arg, into, next)?;
        }
        Ok(())
    }

    // ---- building values and terms -----------------------------------------------

    fn quote(&mut self, value: &Value) -> Result<TermId, CoreError> {
        quote_at(self.cx, self.scope.depth(), value, QuoteMode::Folded, 0)
    }

    fn eval(&mut self, term: TermId) -> Result<Value, CoreError> {
        eval_at(self.cx, self.scope.locals.env(), term, 0)
    }

    fn app(&mut self, head: Term, args: &[TermId]) -> TermId {
        app(self.cx, head, args)
    }

    /// `head(args)` as a value of the scope.
    fn value(&mut self, head: Term, args: &[Value]) -> Result<Value, CoreError> {
        let mut terms = Vec::with_capacity(args.len());
        for arg in args {
            terms.push(self.quote(arg)?);
        }
        let term = if terms.is_empty() {
            self.cx.store_mut().add(head, Origin::CHECKER)
        } else {
            self.app(head, &terms)
        };
        self.eval(term)
    }

    /// A lemma applied to values and then to decided terms.
    fn lemma(
        &mut self,
        lemma: Lemma,
        args: &[&Value],
        proofs: &[TermId],
    ) -> Result<TermId, CoreError> {
        let mut terms = Vec::with_capacity(args.len() + proofs.len());
        for arg in args {
            terms.push(self.quote(arg)?);
        }
        terms.extend_from_slice(proofs);
        let id = self.scope.names.lemma(lemma);
        Ok(self.app(Term::Global(id), &terms))
    }

    fn builtin<T>(&self, pick: impl Fn(&Builtins) -> Option<T>) -> Result<T, CoreError> {
        pick(self.cx.signature().builtins()).ok_or(CoreError::BadId)
    }

    fn nat_ty(&mut self) -> Result<Value, CoreError> {
        let nat = self.builtin(|b| b.nat)?;
        self.value(Term::TypeCon(nat), &[])
    }

    fn cell_ty(&mut self, t: &Value) -> Result<Value, CoreError> {
        let cell = self.scope.names.cell;
        self.value(Term::TypeCon(cell), std::slice::from_ref(t))
    }

    fn list_ty(&mut self, element: &Value) -> Result<Value, CoreError> {
        let list = self.scope.names.list;
        self.value(Term::TypeCon(list), std::slice::from_ref(element))
    }

    /// `length(cells)` of a content whose element type is `T`.
    fn length_of(&mut self, cells: &Value, t: &Value) -> Result<Value, CoreError> {
        let cell_ty = self.cell_ty(t)?;
        let length = self.scope.names.length;
        self.value(Term::Global(length), &[cell_ty, cells.clone()])
    }

    fn lt(&mut self, a: &Value, b: &Value) -> Result<Value, CoreError> {
        let lt = self.builtin(|b| b.lt)?;
        self.value(Term::Global(lt), &[a.clone(), b.clone()])
    }

    fn le(&mut self, a: &Value, b: &Value) -> Result<Value, CoreError> {
        let le = self.builtin(|b| b.le)?;
        self.value(Term::TypeCon(le), &[a.clone(), b.clone()])
    }

    fn equal(&mut self, a: &Value, b: &Value) -> Result<Value, CoreError> {
        let nat = self.nat_ty()?;
        self.equation(&nat, a, b)
    }

    fn not_equal(&mut self, a: &Value, b: &Value) -> Result<Value, CoreError> {
        let not = self.builtin(|b| b.not)?;
        let equal = self.equal(a, b)?;
        self.value(Term::Global(not), &[equal])
    }

    fn equation(&mut self, ty: &Value, a: &Value, b: &Value) -> Result<Value, CoreError> {
        let eq = self.builtin(|b| b.eq)?;
        self.value(Term::TypeCon(eq), &[ty.clone(), a.clone(), b.clone()])
    }

    fn sides_of_eq(&mut self, ty: &Value) -> Result<Option<(Value, Value, Value)>, CoreError> {
        sides_of_eq(self.cx, ty)
    }

    fn convertible(&mut self, a: &Value, b: &Value) -> Result<bool, CoreError> {
        convertible(self.cx, self.scope, a, b)
    }

    fn refl(&mut self, ty: &Value, value: &Value) -> Result<Option<TermId>, CoreError> {
        refl(self.cx, self.scope, ty, value)
    }

    /// `function (x: A) { term with x at path }`.
    fn family(&mut self, term: &Value, path: &[u32], a: &Value) -> Result<TermId, CoreError> {
        family(self.cx, self.scope, term, path, a)
    }

    fn cong(
        &mut self,
        types: (&Value, &Value),
        family: TermId,
        sides: (&Value, &Value),
        eq: TermId,
    ) -> Result<TermId, CoreError> {
        cong(self.cx, self.scope, types, family, sides, eq)
    }

    fn trans(
        &mut self,
        ty: &Value,
        ends: (&Value, &Value, &Value),
        ab: TermId,
        bc: TermId,
    ) -> Result<TermId, CoreError> {
        trans(self.cx, self.scope, ty, ends, ab, bc)
    }
}

// ---- helpers over the scope ------------------------------------------------------

fn app(cx: &mut Cx, head: Term, args: &[TermId]) -> TermId {
    let head = cx.store_mut().add(head, Origin::CHECKER);
    let range = cx.store_mut().add_terms(args);
    cx.store_mut().add(Term::App(head, range), Origin::CHECKER)
}

fn quote(cx: &mut Cx, scope: &Scope<'_>, value: &Value) -> Result<TermId, CoreError> {
    quote_at(cx, scope.depth(), value, QuoteMode::Folded, 0)
}

/// `(A, a, b)` when the type is `Eq(A, a, b)`.
fn sides_of_eq(cx: &Cx, ty: &Value) -> Result<Option<(Value, Value, Value)>, CoreError> {
    let Some(eq) = cx.signature().builtins().eq else {
        return Ok(None);
    };
    Ok(match force_at(cx, ty.clone(), 0)? {
        Value::TypeCon(id, args) if id == eq => match args.as_ref() {
            [a, left, right] => Some((a.clone(), left.clone(), right.clone())),
            _ => None,
        },
        _ => None,
    })
}

fn convertible(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    a: &Value,
    b: &Value,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth: scope.depth(),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    match convert(cx, scope.levels, at, a, b, &mut NoSolving) {
        Ok(answer) => Ok(answer.is_equal()),
        Err(CoreError::TooDeep) => Err(CoreError::TooDeep),
        Err(_) => Ok(false),
    }
}

/// `Refl` at a value: `Eq(T, left, right)` keeps the type and the left side
/// as parameters, and `Refl` has no field, so every argument but the first
/// is that side.
fn refl(
    cx: &mut Cx,
    scope: &Scope<'_>,
    ty: &Value,
    value: &Value,
) -> Result<Option<TermId>, CoreError> {
    let Some(eq) = cx.signature().builtins().eq else {
        return Ok(None);
    };
    let Some(decl) = cx.signature().type_con(eq) else {
        return Ok(None);
    };
    let Some(&ctor) = decl.ctors.first() else {
        return Ok(None);
    };
    let params = cx.store().telescope_len(decl.params);
    if params == 0 {
        return Ok(None);
    }
    let ty = quote(cx, scope, ty)?;
    let term = quote(cx, scope, value)?;
    let mut args = vec![ty];
    for _ in 1..params {
        args.push(term);
    }
    Ok(Some(app(cx, Term::Ctor(ctor), &args)))
}

/// `function (x: A) { term with x at path }`, where `path` counts every
/// argument of every call on the way, as [`Step::path`] does.
fn family(
    cx: &mut Cx,
    scope: &Scope<'_>,
    term: &Value,
    path: &[u32],
    a: &Value,
) -> Result<TermId, CoreError> {
    let inner = scope.depth().0.checked_add(1).ok_or(CoreError::TooDeep)?;
    let body = with_hole(cx, Lvl(inner), term, path, 0)?;
    let a = quote(cx, scope, a)?;
    let binder = Binder::new(Name(0), a, Written::from_mark(Mark::Many), false);
    let telescope = cx.store_mut().add_telescope(&[binder]);
    Ok(cx
        .store_mut()
        .add(Term::Lam(telescope, body), Origin::CHECKER))
}

/// The term under one more binder, with that binder at `path`.
fn with_hole(
    cx: &mut Cx,
    depth: Lvl,
    term: &Value,
    path: &[u32],
    rec: u32,
) -> Result<TermId, CoreError> {
    let Some((&at, rest)) = path.split_first() else {
        return Ok(cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER));
    };
    if rec >= MAX_WALK {
        return Err(CoreError::TooDeep);
    }
    let (head, args) = parts(cx, term, rec)?.ok_or(CoreError::Malformed)?;
    let mut terms = Vec::with_capacity(args.len());
    for (number, arg) in args.iter().enumerate() {
        if u32::try_from(number).ok() == Some(at) {
            terms.push(with_hole(cx, depth, arg, rest, rec.saturating_add(1))?);
        } else {
            terms.push(quote_at(cx, depth, arg, QuoteMode::Folded, 0)?);
        }
    }
    if usize::try_from(at).map_or(true, |at| at >= args.len()) {
        return Err(CoreError::Malformed);
    }
    Ok(app(cx, head.term(), &terms))
}

/// The term with the subterm at `path` replaced.
fn replace(
    cx: &mut Cx,
    scope: &Scope<'_>,
    term: &Value,
    path: &[u32],
    new: &Value,
    rec: u32,
) -> Result<Value, CoreError> {
    let Some((&at, rest)) = path.split_first() else {
        return Ok(new.clone());
    };
    if rec >= MAX_WALK {
        return Err(CoreError::TooDeep);
    }
    let (head, mut args) = parts(cx, term, rec)?.ok_or(CoreError::Malformed)?;
    let at = usize::try_from(at).map_err(|_| CoreError::Malformed)?;
    let old = args.get(at).cloned().ok_or(CoreError::Malformed)?;
    let replaced = replace(cx, scope, &old, rest, new, rec.saturating_add(1))?;
    if let Some(slot) = args.get_mut(at) {
        *slot = replaced;
    }
    let mut terms = Vec::with_capacity(args.len());
    for arg in &args {
        terms.push(quote(cx, scope, arg)?);
    }
    let term = app(cx, head.term(), &terms);
    eval_at(cx, scope.locals.env(), term, 0)
}

fn cong(
    cx: &mut Cx,
    scope: &Scope<'_>,
    types: (&Value, &Value),
    family: TermId,
    sides: (&Value, &Value),
    eq: TermId,
) -> Result<TermId, CoreError> {
    let cong = cx.signature().builtins().cong.ok_or(CoreError::BadId)?;
    let args = [
        quote(cx, scope, types.0)?,
        quote(cx, scope, types.1)?,
        family,
        quote(cx, scope, sides.0)?,
        quote(cx, scope, sides.1)?,
        eq,
    ];
    Ok(app(cx, Term::Global(cong), &args))
}

fn trans(
    cx: &mut Cx,
    scope: &Scope<'_>,
    ty: &Value,
    ends: (&Value, &Value, &Value),
    ab: TermId,
    bc: TermId,
) -> Result<TermId, CoreError> {
    let trans = cx.signature().builtins().trans.ok_or(CoreError::BadId)?;
    let args = [
        quote(cx, scope, ty)?,
        quote(cx, scope, ends.0)?,
        quote(cx, scope, ends.1)?,
        quote(cx, scope, ends.2)?,
        ab,
        bc,
    ];
    Ok(app(cx, Term::Global(trans), &args))
}

/// The facts the negated goal left, which the search reads first
/// (`lang.md` 3.1).
fn goal_facts(translated: &Translated) -> Vec<u32> {
    translated
        .facts
        .iter()
        .enumerate()
        .filter(|(_, from)| from.is_none())
        .filter_map(|(at, _)| u32::try_from(at).ok())
        .collect()
}

/// A decided term of `goal` in the scope of `locals`: the `Decided` whose
/// goal is the `Pi` over every binder in scope, applied to those binders, so
/// that it stands anywhere (`lang.md` 3.1).
fn decided(
    cx: &mut Cx,
    locals: &Locals,
    goal: &Value,
    hypotheses: &[TermId],
    evidence: Evidence,
) -> Result<TermId, CoreError> {
    let depth = locals.depth();
    let mut closed = quote_at(cx, depth, goal, QuoteMode::Folded, 0)?;
    if depth.0 > 0 {
        let mut binders = Vec::with_capacity(depth.0 as usize);
        for at in 0..depth.0 {
            let ty = locals.ty(Lvl(at)).ok_or(CoreError::BadId)?.clone();
            let ty = quote_at(cx, Lvl(at), &ty, QuoteMode::Folded, 0)?;
            binders.push(Binder::new(
                Name(0),
                ty,
                Written::from_mark(Mark::Erased),
                false,
            ));
        }
        let telescope = cx.store_mut().add_telescope(&binders);
        closed = cx.store_mut().add(
            Term::Pi(telescope, closed, PiClass::Computed),
            Origin::CHECKER,
        );
    }
    let certificate = cx.store_mut().add_evidence(evidence);
    let hypotheses = cx.store_mut().add_terms(hypotheses);
    let id = cx.store_mut().add_decided(DecidedData {
        goal: closed,
        hypotheses,
        certificate: Some(certificate),
    });
    let head = cx.store_mut().add(Term::Decided(id), Origin::CHECKER);
    if depth.0 == 0 {
        return Ok(head);
    }
    let mut args = Vec::with_capacity(depth.0 as usize);
    for at in 0..depth.0 {
        let ix = Lvl(at).to_index(depth).ok_or(CoreError::BadId)?;
        args.push(cx.store_mut().add(Term::Var(ix), Origin::CHECKER));
    }
    let range = cx.store_mut().add_terms(&args);
    Ok(cx.store_mut().add(Term::App(head, range), Origin::CHECKER))
}

/// The type of a value of the scope.
fn type_of_value(cx: &mut Cx, scope: &mut Scope<'_>, value: &Value) -> Result<Value, CoreError> {
    let term = quote(cx, scope, value)?;
    type_of_at(cx, scope.levels, scope.locals, term, 0)
}

// ---- the proof over the steps -----------------------------------------------------

/// The term of `Eq(A, normal.from, normal.term)`: each step lifted to the whole
/// term by `cong` over its path, joined with `trans`, and `Refl` when there
/// is no step. `None` when a lemma of equality is missing from the prelude.
pub fn proof_of(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    normal: &Normal,
) -> Result<Option<TermId>, CoreError> {
    chain(cx, scope, &normal.from, &normal.steps)
}

fn chain(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    from: &Value,
    steps: &[Step],
) -> Result<Option<TermId>, CoreError> {
    let whole_ty = type_of_value(cx, scope, from)?;
    let mut whole = from.clone();
    let mut proved: Option<TermId> = None;
    for step in steps {
        let lifted = if step.path.is_empty() {
            step.proof
        } else {
            let family = family(cx, scope, &whole, &step.path, &step.ty)?;
            cong(
                cx,
                scope,
                (&step.ty, &whole_ty),
                family,
                (&step.redex, &step.contractum),
                step.proof,
            )?
        };
        let next = replace(cx, scope, &whole, &step.path, &step.contractum, 0)?;
        proved = Some(match proved {
            None => lifted,
            Some(before) => trans(cx, scope, &whole_ty, (from, &whole, &next), before, lifted)?,
        });
        whole = next;
    }
    match proved {
        Some(term) => Ok(Some(term)),
        None => refl(cx, scope, &whole_ty, from),
    }
}

// ---- splits ---------------------------------------------------------------------

/// How a goal holds: one normal form, or a split on an equality that 3.1
/// decided neither way, each side under its hypothesis.
#[derive(Clone, Debug)]
pub enum Tree {
    /// The term brought to the constructor the goal needs.
    Leaf {
        /// The steps that brought it there.
        normal: Normal,
        /// The term of `Eq(A, normal.from, normal.term)`, in the scope of
        /// the leaf: the scope of the question with one binder more for each
        /// split above it, the hypothesis of that split.
        proof: TermId,
    },
    /// The goal checked twice (`lang.md` 3.1).
    Split {
        /// The index written.
        left: Value,
        /// The index read.
        right: Value,
        /// Under a binder of `Eq(Nat, left, right)`.
        same: Box<Tree>,
        /// Under a binder of `Not(Eq(Nat, left, right))`.
        other: Box<Tree>,
    },
}

/// The answer of [`reach`].
#[derive(Clone, Debug)]
pub enum Reach {
    /// Every side gives the constructor.
    Holds(Tree),
    /// A side does not: the hypotheses of the splits above it, each an
    /// equality of two indices and whether it holds there, and how far the
    /// steps took the term on that side.
    Fails {
        /// The splits above the side that fails.
        cases: Vec<(Value, Value, bool)>,
        /// The term on that side.
        normal: Normal,
    },
    /// More than [`MAX_SPLITS`] splits: the pairs of indices whose equality
    /// was not decided, which the caller reports as a limit of the compiler.
    Limit {
        /// The indices of each split, the last one being the one refused.
        pairs: Vec<(Value, Value)>,
    },
}

/// Brings `term` to the constructor `want`, splitting on each undecided
/// equality of a read over a write (`lang.md` 3.1).
pub fn reach(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    term: &Value,
    want: CtorId,
) -> Result<Reach, CoreError> {
    let mut cases = Vec::new();
    let mut splits = 0;
    reach_at(cx, scope, term, want, &mut cases, &mut splits)
}

fn reach_at(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    term: &Value,
    want: CtorId,
    cases: &mut Vec<(Value, Value, bool)>,
    splits: &mut u32,
) -> Result<Reach, CoreError> {
    let normal = normalize(cx, scope, term)?;
    if matches!(parts(cx, &normal.term, 0)?, Some((Callee::Ctor(id), _)) if id == want) {
        return Ok(match proof_of(cx, scope, &normal)? {
            Some(proof) => Reach::Holds(Tree::Leaf { normal, proof }),
            None => Reach::Fails {
                cases: cases.clone(),
                normal,
            },
        });
    }
    let Some((left, right)) = normal.undecided.clone() else {
        return Ok(Reach::Fails {
            cases: cases.clone(),
            normal,
        });
    };
    if *splits >= MAX_SPLITS {
        let mut pairs: Vec<(Value, Value)> = cases
            .iter()
            .map(|(a, b, _)| (a.clone(), b.clone()))
            .collect();
        pairs.push((left, right));
        return Ok(Reach::Limit { pairs });
    }
    *splits = splits.saturating_add(1);
    let mut sides = Vec::with_capacity(2);
    for holds in [true, false] {
        let mut run = Run {
            cx,
            scope,
            gathered: &mut Gathered::default(),
            nesting: 0,
        };
        let hypothesis = if holds {
            run.equal(&left, &right)?
        } else {
            run.not_equal(&left, &right)?
        };
        cases.push((left.clone(), right.clone(), holds));
        let answer = under(cx, scope, hypothesis, |cx, scope| {
            reach_at(cx, scope, term, want, cases, splits)
        });
        cases.pop();
        match answer? {
            Reach::Holds(tree) => sides.push(tree),
            other => return Ok(other),
        }
    }
    let (Some(other), Some(same)) = (sides.pop(), sides.pop()) else {
        return Err(CoreError::Malformed);
    };
    Ok(Reach::Holds(Tree::Split {
        left,
        right,
        same: Box::new(same),
        other: Box::new(other),
    }))
}

/// Runs `inside` with one more binder in scope, of type `hypothesis`, which
/// is one more hypothesis.
fn under<T>(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    hypothesis: Value,
    inside: impl FnOnce(&mut Cx, &mut Scope<'_>) -> Result<T, CoreError>,
) -> Result<T, CoreError> {
    let binders = scope.locals.len();
    let facts = scope.hypotheses.len();
    let level = scope.locals.push_bound(hypothesis.clone());
    scope.hypotheses.push((Value::var(level), hypothesis));
    let answer = inside(cx, scope);
    scope.locals.truncate(binders);
    scope.hypotheses.truncate(facts);
    answer
}

// ---- a read -----------------------------------------------------------------------

/// A read of cell `i` of `twin` (`lang.md` 3.1): when the 3.2 closure of
/// `cell_at(twin, i)`, after the steps, holds `.Init(v)`, the value `v` and a
/// term of `Eq(Cell(T), cell_at(twin, i), .Init(v))`.
///
/// A read that needs a split is not answered here: [`reach`] gives each side
/// under its hypothesis.
pub fn full(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    twin: &Value,
    i: &Value,
) -> Result<Option<(Value, TermId)>, CoreError> {
    let names = *scope.names;
    let list_ty = type_of_value(cx, scope, twin)?;
    let Value::TypeCon(list, args) = force_at(cx, list_ty, 0)? else {
        return Ok(None);
    };
    let [cell_ty] = args.as_ref() else {
        return Ok(None);
    };
    if list != names.list {
        return Ok(None);
    }
    let Value::TypeCon(cell, args) = force_at(cx, cell_ty.clone(), 0)? else {
        return Ok(None);
    };
    let [t] = args.as_ref() else {
        return Ok(None);
    };
    if cell != names.cell {
        return Ok(None);
    }
    let t = quote(cx, scope, t)?;
    let twin = quote(cx, scope, twin)?;
    let index = quote(cx, scope, i)?;
    let read = app(cx, Term::Global(names.cell_at), &[t, twin, index]);
    let read = eval_at(cx, scope.locals.env(), read, 0)?;
    full_cell(cx, scope, &read)
}

/// The same for a content that is one cell: the twin of a pointee, or a
/// `cell_at` already written out.
pub fn full_cell(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    content: &Value,
) -> Result<Option<(Value, TermId)>, CoreError> {
    let names = *scope.names;
    let normal = normalize(cx, scope, content)?;
    let Some(steps) = proof_of(cx, scope, &normal)? else {
        return Ok(None);
    };
    if let Some(v) = init_value(cx, &names, &normal.term)? {
        return Ok(Some((v, steps)));
    }
    // The closure over the `Eq` hypotheses may give the normal form a
    // constructor the steps did not (`lang.md` 3.2).
    let Some((v, found, closed)) = closure_init(cx, scope, &normal.term)? else {
        return Ok(None);
    };
    let ty = type_of_value(cx, scope, content)?;
    let joined = trans(
        cx,
        scope,
        &ty,
        (content, &normal.term, &found),
        steps,
        closed,
    )?;
    Ok(Some((v, joined)))
}

/// `v` when the value is `.Init(v)`.
fn init_value(cx: &Cx, names: &CellNames, value: &Value) -> Result<Option<Value>, CoreError> {
    Ok(match parts(cx, value, 0)? {
        Some((Callee::Ctor(id), args)) if id == names.init => match args.as_slice() {
            [_, v] => Some(v.clone()),
            _ => None,
        },
        _ => None,
    })
}

/// A term `.Init(v)` equal to `term` by the `Eq` hypotheses in scope, with
/// `v`, that term, and the proof of the equality.
fn closure_init(
    cx: &mut Cx,
    scope: &mut Scope<'_>,
    term: &Value,
) -> Result<Option<(Value, Value, TermId)>, CoreError> {
    let names = *scope.names;
    let depth = scope.depth();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let mut reasons = Reasons::new();
    let target = curry(
        cx,
        scope.levels,
        scope.locals,
        &mut closure,
        &mut terms,
        term,
        depth,
    )?;
    for (proof, ty) in scope.hypotheses.clone() {
        let Some((_, left, right)) = sides_of_eq(cx, &ty)? else {
            continue;
        };
        let one = curry(
            cx,
            scope.levels,
            scope.locals,
            &mut closure,
            &mut terms,
            &left,
            depth,
        )?;
        let two = curry(
            cx,
            scope.levels,
            scope.locals,
            &mut closure,
            &mut terms,
            &right,
            depth,
        )?;
        let at = u32::try_from(reasons.hypotheses.len()).unwrap_or(u32::MAX);
        reasons.hypotheses.push(quote(cx, scope, &proof)?);
        closure.merge(one, two, Reason::Hypothesis(at));
    }
    for number in 0..closure.count() {
        let node = Node(number);
        if node == target || !closure.same(target, node) {
            continue;
        }
        let Some(value) = terms.value(node).cloned() else {
            continue;
        };
        let Some(v) = init_value(cx, &names, &value)? else {
            continue;
        };
        if let Some(proved) = proof(cx, &mut closure, &terms, &reasons, target, node, depth)? {
            return Ok(Some((v, value, proved)));
        }
    }
    Ok(None)
}
