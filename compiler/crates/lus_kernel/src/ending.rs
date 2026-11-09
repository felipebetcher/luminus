//! Recursion and ending (`lang.md` 2.8, 2.14). A recursive call passes a
//! piece of a parameter, a self name is never a value, a loop calls its name
//! in tail position only, and a loop with a fuel recurses on a piece of its
//! fuel. A loop that stands in tail position of another loop's body may call
//! the outer loop from its own tail positions: that jump is a call of the
//! outer loop and owes the outer loop's decrease. The table of what may not
//! end is the least one closed under 2.8: an entry is true when its
//! definition holds an `unbounded` loop or mentions a true entry, and an
//! erased definition's entry is never true. The kernel searches nothing:
//! the checker writes the positions each recursion decreases on and the
//! rank of each true entry, and each is checked once (`compiler.md` 3.4).
//!
//! The cycles of globals are the strongly connected components of "the body
//! of `a` mentions `b`". They are found once for the program, by `Cycles::of`,
//! and each global is then checked against them.

use lus_term::store::Terms;
use std::collections::BTreeMap;

use lus_term::bits::Bits;
use lus_term::ids::{CtorId, GlobalId, Ix, Lvl, Origin, TelescopeId, TermId, TypeConId};
use lus_term::signature::Signature;
use lus_term::store::Evidence;
use lus_term::term::{FixKind, Term, Unfold};

use crate::class::{kind_of_function, open_binders, takes_or_gives_once_in};
use crate::eval::{Depth, whnf};
use crate::fx::FxSet;
use crate::level::strong_components;
use crate::tables::{self, Broken, Reason, Table};
use crate::typing::{Context, Position};
use crate::value::{Elim, Telescope, Value, ValueKind};
use crate::{Kernel, Refinements, Refusal, Why};

// ---- the parts of a term ----------------------------------------------------

/// How a part of a term stands to the term that holds it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Edge {
    /// An ordinary part: an argument, a type, a scrutinee.
    Other,
    /// A part in tail position when its term is (`lang.md` 2.14): the body of
    /// a `Let`, a branch of a `match`, its catch-all.
    Tail,
    /// The body of a `Fix`, under its binders and then the `Fix` itself.
    FixBody,
    /// A part closed on its own: the goal of a decided hole, and its
    /// hypotheses under the goal's binders. No variable of the scope around
    /// reaches it.
    Closed,
}

/// One part of a term: the term, how many binders the holder puts around it,
/// and how it stands to the holder.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Part {
    /// The part.
    pub(crate) term: TermId,
    /// How many binders of the holder it stands under.
    pub(crate) under: u32,
    /// How it stands to the holder.
    pub(crate) edge: Edge,
}

/// Where a term of a type former stands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    /// In the telescope of the parameters.
    Params,
    /// In the telescope of the indices, after the parameters.
    Indices,
    /// In the fields of a constructor, after the parameters.
    Fields,
    /// An index of the result of a constructor, after the parameters and
    /// the fields.
    Result,
}

/// One term of a type former, as [`former_terms`] gives it.
#[derive(Clone, Copy, Debug)]
pub(crate) enum FormerTerm {
    /// The type or the default of a binder, or an index of the result of a
    /// constructor, under `under` binders of the former.
    Term {
        place: Place,
        term: TermId,
        under: u32,
        default: bool,
    },
    /// A telescope the store does not hold.
    NoTelescope(Place),
    /// A constructor the signature does not hold.
    NoCtor,
}

/// The terms of the type former `id`, in the order they are written: the
/// types and defaults of its parameters and indices, then for each
/// constructor the types and defaults of its fields and the indices of its
/// result. What the store or the signature does not hold stands where it
/// would be. `None` when the signature has no such former.
///
/// # Cost
///
/// One pass over the telescopes of the former: linear in the number of binders
/// of its parameters, its indices and the fields of its constructors, plus the
/// indices of the result of each constructor. It allocates one list and reads
/// nothing below a binder's type, so it costs the size of the declaration and
/// not of the terms in it.
///
/// # Called by
///
/// [`check_former_ending`], [`crate::held::check_former_held`],
/// [`crate::former_mentions`], `crate::positivity::successors`.
pub(crate) fn former_terms<S: Terms>(
    store: &S,
    signature: &Signature,
    id: TypeConId,
) -> Option<Vec<FormerTerm>> {
    let decl = signature.type_con(id)?;
    // The binders of a telescope under `under` binders: how many stand
    // after it.
    let telescope = |out: &mut Vec<FormerTerm>, place: Place, telescope: TelescopeId, under| {
        let Some(binders) = store.telescope(telescope) else {
            out.push(FormerTerm::NoTelescope(place));
            return 0;
        };
        let mut at = under;
        for binder in binders {
            out.push(FormerTerm::Term {
                place,
                term: binder.ty,
                under: at,
                default: false,
            });
            if let Some(default) = binder.default.given() {
                out.push(FormerTerm::Term {
                    place,
                    term: default,
                    under: at,
                    default: true,
                });
            }
            at = at.saturating_add(1);
        }
        at
    };
    let mut out = Vec::new();
    let params = telescope(&mut out, Place::Params, decl.own_params, 0u32);
    telescope(&mut out, Place::Indices, decl.own_indices, params);
    for ctor in &decl.ctors {
        let Some(ctor) = signature.ctor(*ctor) else {
            out.push(FormerTerm::NoCtor);
            continue;
        };
        let fields = telescope(&mut out, Place::Fields, ctor.own_fields, params);
        for index in store.terms(ctor.own_result_indices) {
            out.push(FormerTerm::Term {
                place: Place::Result,
                term: *index,
                under: fields,
                default: false,
            });
        }
    }
    Some(out)
}

/// The parts of a term in the order they are written, each with the number of
/// binders it stands under. `None` when an id of the term is not in the store
/// or the signature, or the term is none of the language.
///
/// # Cost
///
/// One allocation and one [`parts_into`]: the number of parts the one node
/// holds.
///
/// # Called by
///
/// [`crate::running::mentions`].
pub(crate) fn parts<S: Terms>(store: &S, signature: &Signature, term: Term) -> Option<Vec<Part>> {
    let mut out = Vec::new();
    parts_into(store, signature, term, &mut out)?;
    Some(out)
}

/// [`parts`], in `out` in place of what it held: a walk that reads one node
/// at a time fills one list for all of them.
///
/// # Cost
///
/// Reads the one node and never what is under its parts. It clears `out` and
/// pushes one entry per part: linear in the binders of its telescopes, the
/// arguments of a call and, for a `match`, the hypotheses and the body of each
/// branch. A form, array, list, repeat or `constant` goes through `flat_parts` of
/// the store, which builds a list of its own. A caller that walks a whole term
/// calls it once per node, with one `out` for the walk, so the walk costs the
/// number of nodes; a term the store shares among several parents is read again
/// for each parent unless the caller keeps a table of seen terms.
///
/// # Invariants
///
/// Gives the parts in the order they are written, each with the number of
/// binders of the holder it stands under. `None` leaves `out` cleared or half
/// filled, so a caller that gets `None` must not read it.
///
/// # Mirrors
///
/// [`lus_term::children::each_child`], the terms a node holds and the binders
/// each stands under, `lang.md` 2.6. The core gives a decided hole no part;
/// this gives its goal, its hypotheses and its proof, as parts closed on their
/// own.
///
/// # Called by
///
/// `crate::action::binds_cell_in`, `crate::action::holds_action`,
/// [`parts`], [`parts_and_defaults_into`], [`facts_of`],
/// [`crate::forms::frame_mark_ends`].
pub(crate) fn parts_into<S: Terms>(
    store: &S,
    signature: &Signature,
    term: Term,
    out: &mut Vec<Part>,
) -> Option<()> {
    out.clear();
    let plain = |term: TermId, under: u32| Part {
        term,
        under,
        edge: Edge::Other,
    };
    let telescope = |id, out: &mut Vec<Part>| -> Option<u32> {
        let binders = store.telescope(id)?;
        let mut under = 0u32;
        for binder in binders {
            out.push(plain(binder.ty, under));
            under = under.saturating_add(1);
        }
        Some(under)
    };
    match term {
        // An array type, a list, a built-in form of memory or a `constant`
        // binds nothing, so each of its parts stands under no binder of it.
        Term::Form(_)
        | Term::Array(..)
        | Term::List(..)
        | Term::Repeat(..)
        | Term::Const(..)
        | Term::Cast(_)
        | Term::Ap(_) => {
            out.extend(
                store
                    .flat_parts(term)?
                    .into_iter()
                    .map(|part| plain(part, 0)),
            );
        }
        Term::Var(_)
        | Term::Global(..)
        | Term::TypeCon(..)
        | Term::Ctor(..)
        | Term::Meta(_)
        | Term::MetaIn(..)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_) => {}
        Term::Pi(id, body, _) | Term::Lam(id, body) => {
            let under = telescope(id, out)?;
            out.push(plain(body, under));
        }
        Term::TupleTy(id, _) => {
            telescope(id, out)?;
        }
        Term::App(head, args) => {
            out.push(plain(head, 0));
            out.extend(store.terms(args).iter().map(|arg| plain(*arg, 0)));
        }
        Term::Let(id) => {
            let data = store.let_data(id)?;
            out.push(plain(data.ty, 0));
            out.push(plain(data.value, 0));
            out.push(Part {
                term: data.body,
                under: 1,
                edge: Edge::Tail,
            });
        }
        Term::Tuple(ty, fields) => {
            out.push(plain(ty, 0));
            out.extend(store.terms(fields).iter().map(|field| plain(*field, 0)));
        }
        Term::Proj(base, _, _) => out.push(plain(base, 0)),
        Term::Match(id) => {
            let data = store.match_data(id)?;
            out.push(plain(data.scrutinee, 0));
            out.push(plain(data.motive, 1));
            for branch in store.branches(data.branches) {
                // The hypotheses stand after the fields, and the body after
                // them (`lang.md` 2.6).
                let fields = branch_fields(store, signature, branch)?;
                let hypotheses = store.telescope(branch.hypotheses)?;
                let mut under = fields;
                for hypothesis in hypotheses {
                    out.push(plain(hypothesis.ty, under));
                    under = under.saturating_add(1);
                }
                out.push(Part {
                    term: branch.body,
                    under,
                    edge: Edge::Tail,
                });
            }
            if let Some(default) = data.default {
                out.push(Part {
                    term: default,
                    under: 0,
                    edge: Edge::Tail,
                });
            }
            // The cell a `match` on an address reads its tag from
            // (`lang.md` 2.6).
            if let Some(place) = data.place {
                out.push(plain(place.at, 0));
                out.push(plain(place.access, 0));
            }
        }
        Term::Fix(id) => {
            let data = store.fix_data(id)?;
            let under = telescope(data.telescope, out)?;
            out.push(plain(data.result, under));
            out.push(Part {
                term: data.body,
                under: under.saturating_add(1),
                edge: Edge::FixBody,
            });
        }
        Term::Decided(id) => {
            let data = store.decided(id)?;
            out.push(Part {
                term: data.goal,
                under: 0,
                edge: Edge::Closed,
            });
            // The hypotheses stand under the binders of the goal when the
            // goal is a function of the locals of the hole.
            let under = match store.term(data.goal)? {
                Term::Pi(binders, _, _) => store.telescope_len(binders),
                _ => 0,
            };
            out.extend(store.terms(data.hypotheses).iter().map(|hypothesis| Part {
                term: *hypothesis,
                under,
                edge: Edge::Closed,
            }));
            // A proof term stands under the same binders, and what it calls
            // is called (`lang.md` section 3).
            if let Some(Evidence::Term(proof)) = data.certificate.and_then(|id| store.evidence(id))
            {
                out.push(Part {
                    term: *proof,
                    under,
                    edge: Edge::Closed,
                });
            }
        }
    }
    Some(())
}

/// The parts of a term as `parts` gives them, and the default of every binder
/// of a telescope it holds, each under the binders before its own. A default
/// is a term the call runs in place of an argument left out, so it stands
/// where a term of the body does (`lang.md` 2.3).
///
/// # Cost
///
/// One allocation and one [`parts_and_defaults_into`].
///
/// # Called by
///
/// [`Rules::walk_term`], [`Pieces::walk_term`].
pub(crate) fn parts_and_defaults<S: Terms>(
    store: &S,
    signature: &Signature,
    term: Term,
) -> Option<Vec<Part>> {
    let mut out = Vec::new();
    parts_and_defaults_into(store, signature, term, &mut out)?;
    Some(out)
}

/// [`parts_and_defaults`], in `out` in place of what it held.
///
/// # Cost
///
/// One [`parts_into`], then one pass over the binders of the telescope the node
/// holds, if it holds one: linear in the parts of the node and its binders. It
/// never reads below the node.
///
/// # Called by
///
/// [`parts_and_defaults`], `crate::held::only_bound`,
/// `crate::held::globals_in`.
pub(crate) fn parts_and_defaults_into<S: Terms>(
    store: &S,
    signature: &Signature,
    term: Term,
    out: &mut Vec<Part>,
) -> Option<()> {
    parts_into(store, signature, term, out)?;
    let telescope = match term {
        Term::Pi(id, ..) | Term::Lam(id, _) | Term::TupleTy(id, _) => Some(id),
        Term::Fix(id) => Some(store.fix_data(id)?.telescope),
        _ => None,
    };
    if let Some(id) = telescope {
        for (at, binder) in store.telescope(id)?.iter().enumerate() {
            if let Some(default) = binder.default.given() {
                out.push(Part {
                    term: default,
                    under: u32::try_from(at).ok()?,
                    edge: Edge::Other,
                });
            }
        }
    }
    Some(())
}

/// True when `arg` is a variable handed to a decided hole `head` as part of
/// the scope it stood in (`lang.md` 3.1: a hole under locals is a function of
/// them, applied to them). Such a variable is not an occurrence the program
/// wrote: the hole is erased and runs nothing, so a self name there is no
/// value that could be called back (2.8).
pub(crate) fn in_scope_of_hole<S: Terms>(store: &S, head: TermId, arg: TermId) -> bool {
    matches!(store.term(head), Some(Term::Decided(_)))
        && matches!(store.term(arg), Some(Term::Var(_)))
}

/// How many variables a branch binds: the fields of its constructor, or for
/// the one branch of a tuple, one for each name it gives, since the core
/// keeps the tuple's type only in the scrutinee's type.
///
/// # Cost
///
/// Constant: one constructor lookup in the signature and the length of its
/// field telescope, or the number of names a pattern wrote for a tuple.
///
/// # Mirrors
///
/// [`lus_term::children::branch_fields`], how many variables a branch binds,
/// `lang.md` 2.6.
///
/// # Called by
///
/// [`parts_into`], [`Pieces::walk_term`],
/// `crate::positivity::Walker::occurs_term_inner`,
/// `crate::positivity::Walker::occurs_spine`, [`crate::running::mentions`].
pub(crate) fn branch_fields<S: Terms>(
    store: &S,
    signature: &Signature,
    branch: &lus_term::term::BranchData,
) -> Option<u32> {
    match branch.ctor {
        Some(ctor) => Some(store.telescope_len(signature.ctor(ctor)?.own_fields)),
        None => Some(store.names(branch.names).len() as u32),
    }
}

// ---- what a definition mentions --------------------------------------------

/// What the walk of one definition's body finds for the table of what may
/// not end.
#[derive(Clone, Debug, Default)]
struct Facts {
    /// Every global the body mentions, once, with the place of its first
    /// mention, in the order they are met.
    mentions: Vec<(GlobalId, Origin)>,
    /// The first opaque `Fix` of the body: an `unbounded` loop.
    opaque: Option<Origin>,
    /// The globals given to a type former, whose identity is all it reads:
    /// a record there that holds a definition that may not end mentions
    /// nothing of it (`lang.md` 2.8).
    formed: Vec<(GlobalId, Origin)>,
    /// The callees of the calls whose result the body gives back or projects:
    /// what the result holds is read through the table of the records that
    /// hold what may not end, or field by field, so each is a call, and a
    /// mention of what may not end only by its own entry (`lang.md` 2.8).
    called: Vec<(GlobalId, Origin)>,
    /// The fields that are globals the body projects off a record whose
    /// fields are known, each at the place of its projection.
    projected: Vec<(GlobalId, Origin)>,
    /// The names in the fields of a constructor the body writes where the
    /// record is not the value of the definition: what takes it may project
    /// it, so each is a mention, but for a field only code that runs calls
    /// in a definition that runs nothing (`lang.md` 2.8). Each with its
    /// constructor and the number of its field.
    fielded: Vec<(GlobalId, CtorId, usize, Origin)>,
    /// The records written in a field the body projects off a record whose
    /// fields are known, each at the place of its projection: what takes the
    /// field may project it in turn (`lang.md` 2.8).
    projected_records: Vec<(TermId, Origin)>,
    /// The global the body is, when it is one: the definition is an alias
    /// of it, and holds what it holds, so the name is no mention of the
    /// records it holds (`lang.md` 2.8, 2.9).
    alias: Option<GlobalId>,
    /// The place of the body, or the checker's place when there is none.
    origin: Origin,
    /// The body.
    body: Option<TermId>,
}

/// Walks a body in pre-order, parts in the order they are written. A term met
/// twice (the store may share one) in the same standing is read once, which
/// changes nothing of what is found. The body, when it is a record, and a
/// record written in a field of a held record are held: the names in their
/// fields run nothing, and the definition's name stands for the record
/// (`lang.md` 2.8). A record written anywhere else may be projected by what
/// takes it, so the names in its fields are mentions.
fn facts_of<S: Terms>(store: &S, signature: &Signature, body: TermId) -> Option<Facts> {
    let alias = match store.term(body)? {
        Term::Global(id, ..) => Some(id),
        _ => None,
    };
    let mut facts = Facts {
        origin: store.origin(body)?,
        body: Some(body),
        alias,
        ..Facts::default()
    };
    let mut seen_globals: FxSet<GlobalId> = FxSet::default();
    let mut seen_terms: FxSet<(TermId, bool)> = FxSet::default();
    // What a function gives back is held as the value of a definition is:
    // the names in the fields of a record it gives back run nothing there
    // (`lang.md` 2.8).
    let results: FxSet<TermId> = lus_term::children::result_leaves(store, body)
        .into_iter()
        .collect();
    let mut stack = vec![(body, is_record(store, body))];
    let mut parts = Vec::new();
    while let Some((at, held)) = stack.pop() {
        let held = held || (results.contains(&at) && is_record(store, at));
        if !seen_terms.insert((at, held)) {
            continue;
        }
        let term = store.term(at)?;
        let origin = store.origin(at)?;
        match term {
            Term::Global(id, ..) => {
                if seen_globals.insert(id) {
                    facts.mentions.push((id, origin));
                }
            }
            Term::Fix(id) => {
                let data = store.fix_data(id)?;
                if data.unfold == Unfold::Opaque && facts.opaque.is_none() {
                    facts.opaque = Some(origin);
                }
            }
            _ => {}
        }
        // A projection off a record whose fields are known reads one field,
        // and nothing of the rest (`lang.md` 2.8).
        if let Term::Proj(base, field, _) = term
            && let Some(held) = held_fields(store, signature, base, field)
        {
            for held in held {
                if let Some(Term::Global(id, ..)) = store.term(held) {
                    facts.projected.push((id, origin));
                } else if is_record(store, held) {
                    facts.projected_records.push((held, origin));
                }
            }
            // The arguments of a call are read: they are given to it.
            if let Some(Term::App(_, args)) = store.term(base) {
                stack.extend(store.terms(args).iter().rev().map(|arg| (*arg, false)));
            }
            continue;
        }
        // A projection off a call of a global, `{ _ = make(x); _.size }`,
        // reads the field of what the call gives back, as one off a record
        // whose fields are known does: the callee is a mention of what may
        // not end only by its own entry (`lang.md` 2.8).
        if let Some((call, field)) = lus_term::children::projected_call(store, at)
            && let Some(held) = held_fields(store, signature, call, field)
            && let Some(Term::App(head, args)) = store.term(call)
            && let Some(Term::Global(id, ..)) = store.term(head)
        {
            for held in held {
                if let Some(Term::Global(other, ..)) = store.term(held) {
                    facts.projected.push((other, origin));
                } else if is_record(store, held) {
                    facts.projected_records.push((held, origin));
                }
            }
            facts.called.push((id, origin));
            stack.extend(store.terms(args).iter().rev().map(|arg| (*arg, false)));
            continue;
        }
        // A call of a global that stands where the function gives back its
        // result gives back what that global's result holds, which the
        // table of the records that hold what may not end reads: the name
        // is a mention of what may not end only by its own entry
        // (`lang.md` 2.8).
        if let Term::App(head, args) = term
            && results.contains(&at)
            && let Some(Term::Global(id, ..)) = store.term(head)
        {
            facts.called.push((id, origin));
            stack.extend(store.terms(args).iter().rev().map(|arg| (*arg, false)));
            continue;
        }
        let global = |part: TermId| matches!(store.term(part), Some(Term::Global(..)));
        parts_into(store, signature, term, &mut parts)?;
        // A decided hole mentions what its goal and its hypotheses mention,
        // and nothing else (`lang.md` 3.1): the proof term after them is not
        // read.
        if let Term::Decided(id) = term {
            let hypotheses = store.terms(store.decided(id)?.hypotheses).len();
            parts.truncate(hypotheses.saturating_add(1));
        }
        // The parts that are records held as this one is.
        let mut inner: Vec<TermId> = Vec::new();
        match term {
            Term::App(head, args) if matches!(store.term(head), Some(Term::Ctor(..))) => {
                let args = store.terms(args);
                if held {
                    inner.extend(args.iter().copied().filter(|&arg| is_record(store, arg)));
                } else if let Some(Term::Ctor(ctor, ..)) = store.term(head) {
                    // A name in a field is read with its field, and a
                    // parameter of the type for its identity, as a type
                    // former reads it.
                    let params = ctor_params(store, signature, Some(ctor));
                    for (place, &arg) in args.iter().enumerate() {
                        if let Some(Term::Global(id, ..)) = store.term(arg) {
                            let origin = store.origin(arg)?;
                            match place.checked_sub(params) {
                                Some(field) => facts.fielded.push((id, ctor, field, origin)),
                                None => facts.formed.push((id, origin)),
                            }
                        }
                    }
                }
                parts.retain(|part| !(args.contains(&part.term) && global(part.term)));
            }
            Term::Tuple(_, fields) => {
                let fields = store.terms(fields);
                if held {
                    inner.extend(
                        fields
                            .iter()
                            .copied()
                            .filter(|&item| is_record(store, item)),
                    );
                    parts.retain(|part| !(fields.contains(&part.term) && global(part.term)));
                }
            }
            // A type former reads the identity of a global it is given.
            Term::App(head, args) if forms_a_type(store, signature, head) => {
                let args = store.terms(args);
                for part in &parts {
                    if args.contains(&part.term)
                        && let Some(Term::Global(id, ..)) = store.term(part.term)
                    {
                        facts.formed.push((id, store.origin(part.term)?));
                    }
                }
                parts.retain(|part| !(args.contains(&part.term) && global(part.term)));
            }
            _ => {}
        }
        stack.extend(
            parts
                .iter()
                .rev()
                .map(|part| (part.term, inner.contains(&part.term))),
        );
    }
    Some(facts)
}

/// Whether the term is a record written in place: a constructor applied, or
/// a tuple.
///
/// # Cost
///
/// One read of the term, and of the head of an application.
pub(crate) fn is_record<S: Terms>(store: &S, term: TermId) -> bool {
    match store.term(term) {
        Some(Term::App(head, _)) => matches!(store.term(head), Some(Term::Ctor(..))),
        Some(Term::Tuple(..)) => true,
        _ => false,
    }
}

/// How many parameters of its type a constructor is applied to before its
/// fields; none for a tuple.
fn ctor_params<S: Terms>(store: &S, signature: &Signature, ctor: Option<CtorId>) -> usize {
    ctor.and_then(|ctor| signature.ctor(ctor))
        .and_then(|decl| signature.type_con(decl.type_con))
        .map_or(0, |owner| store.telescope_len(owner.own_params) as usize)
}

/// Whether the table of the fields only code that runs calls says yes of
/// the field `field` of the constructor. A constructor or a field it does
/// not reach is a no.
///
/// The table is the checker's, so the read is noted as one of the checker's
/// answers about the constructor.
fn code_only_at(table: &[Vec<bool>], ctor: CtorId, field: usize) -> bool {
    lus_term::read_set::note(|| lus_term::read_set::Read::Ctor(ctor));
    table
        .get(ctor.index() as usize)
        .and_then(|fields| fields.get(field))
        .copied()
        .unwrap_or(false)
}

/// The field `field` of each record a function gives back, when its base is
/// a call of a global function every result of which is a record written in
/// place (`lang.md` 2.8): what a projection off the call reads. `None` for
/// any other base, or a function some result of which is no such record.
fn result_fields<S: Terms>(
    store: &S,
    signature: &Signature,
    base: TermId,
    field: u32,
) -> Option<Vec<TermId>> {
    let Term::App(head, _) = store.term(base)? else {
        return None;
    };
    let Term::Global(id, ..) = store.term(head)? else {
        return None;
    };
    let body = signature.global(id)?.body()?;
    let leaves = lus_term::children::result_leaves(store, body);
    if leaves.is_empty() {
        return None;
    }
    leaves
        .into_iter()
        .map(|leaf| held_field(store, signature, leaf, field))
        .collect()
}

/// What a projection of the field `field` off `base` reads, when the fields
/// of `base` are known: the one term held there, through the bodies of the
/// globals `base` is an alias of ([`held_field`]), or, for a call of a
/// global function, the field of each record it gives back
/// ([`result_fields`]).
///
/// # Cost
///
/// One [`held_field`], then, where it finds nothing, one [`result_fields`].
///
/// # Mirrors
///
/// `lus_core::check::ends::held_fields`, `lang.md` 2.8.
pub(crate) fn held_fields<S: Terms>(
    store: &S,
    signature: &Signature,
    base: TermId,
    field: u32,
) -> Option<Vec<TermId>> {
    match held_field(store, signature, base, field) {
        Some(held) => Some(vec![held]),
        None => result_fields(store, signature, base, field),
    }
}

/// The term held at the field `field` of `base`, where `base` is, through
/// the bodies of globals, a constructor applied in full or a tuple. The
/// arguments of a constructor are the parameters of its type, then its
/// fields.
///
/// # Cost
///
/// Follows the bodies of the globals `base` is an alias of, each once, then
/// reads one argument: constant per step. A chain of aliases that comes back
/// to a global it followed names no record.
///
/// # Invariants
///
/// Never evaluates: it reads terms as they are written.
///
/// # Mirrors
///
/// `lus_core::check::ends::held_field`, the field a projection of a record
/// reads (`lang.md` 2.8).
///
/// # Called by
///
/// `crate::ending::facts_of`, [`projection_in`].
pub(crate) fn held_field<S: Terms>(
    store: &S,
    signature: &Signature,
    base: TermId,
    field: u32,
) -> Option<TermId> {
    let mut at = base;
    let mut followed: FxSet<GlobalId> = FxSet::default();
    loop {
        match store.term(at)? {
            Term::Global(id, ..) if followed.insert(id) => at = signature.global(id)?.body()?,
            Term::App(head, args) => {
                let Some(Term::Ctor(ctor, ..)) = store.term(head) else {
                    return None;
                };
                let decl = signature.ctor(ctor)?;
                let owner = signature.type_con(decl.type_con)?;
                let params = store.telescope_len(owner.own_params) as usize;
                let fields = store.telescope_len(decl.own_fields) as usize;
                let args = store.terms(args);
                if args.len() != params.saturating_add(fields) {
                    return None;
                }
                return args.get(params.saturating_add(field as usize)).copied();
            }
            Term::Tuple(_, fields) => return store.terms(fields).get(field as usize).copied(),
            _ => return None,
        }
    }
}

/// Whether the global is, through the bodies of globals, a constructor or a
/// tuple that holds in a field the name of a definition that may not end, or
/// another such record, named or written in the field (`lang.md` 2.8), as
/// the checker's table has it. With `code_only`, the table of the fields of
/// each constructor that only code that runs calls, those fields are left
/// out: where code has to end, nothing runs what they hold. Without it every
/// field counts, as for the table of what may not end, since what mentions
/// the record may run any field where code runs.
///
/// The table is the checker's, and [`check_holds`] checks each entry against
/// the body of its global.
///
/// # Cost
///
/// Constant: one read of the table.
///
/// # Mirrors
///
/// `lus_core::check::ends::holds_may_not_end`, a record that holds what
/// may not end (`lang.md` 2.8).
///
/// # Called by
///
/// `crate::ending::endless`, `crate::ending::check_entry`, [`held_argument`].
pub(crate) fn holds_endless(
    info: &lus_term::check::CheckInfo,
    code_only: Option<&[Vec<bool>]>,
    id: GlobalId,
) -> bool {
    let bit = match code_only {
        Some(_) => lus_term::check::HOLDS_ENDING,
        None => lus_term::check::HOLDS_ALL,
    };
    holds_entry(info, id) & bit != 0
}

/// The bits of `id` in the checker's table of the records that hold what may
/// not end, none past its end, with the read noted as one of the checker's
/// answers.
fn holds_entry(info: &lus_term::check::CheckInfo, id: GlobalId) -> u8 {
    crate::note_info(id);
    info.holds_endless
        .get(id.index() as usize)
        .copied()
        .unwrap_or(0)
}

/// The reasons the record `record`, a constructor applied or a tuple, gives
/// for holding what may not end: each name in a field of it, or of a record
/// written in a field of it, may not end or holds what may not end
/// (`lang.md` 2.8). With `code_only`, the fields only code that runs calls
/// are left out, and a named record is read by the bit that leaves them out
/// too. Each reason has the place of the name.
///
/// # Cost
///
/// Each record written in place is read once, so it is linear in the fields
/// of the records written there. A named record is read off the table.
fn record_reasons<S: Terms>(
    store: &S,
    signature: &Signature,
    code_only: Option<&[Vec<bool>]>,
    record: TermId,
) -> Vec<Reason> {
    let holds = holds_table(code_only);
    let mut reasons = Vec::new();
    let mut seen_records: FxSet<TermId> = FxSet::default();
    let mut stack: Vec<TermId> = vec![record];
    while let Some(at) = stack.pop() {
        if !seen_records.insert(at) {
            continue;
        }
        let (held, ctor): (&[TermId], _) = match store.term(at) {
            Some(Term::App(head, args)) => match store.term(head) {
                Some(Term::Ctor(ctor, ..)) => (store.terms(args), Some(ctor)),
                _ => continue,
            },
            Some(Term::Tuple(_, fields)) => (store.terms(fields), None),
            _ => continue,
        };
        let params = ctor_params(store, signature, ctor);
        for (place, &term) in held.iter().enumerate() {
            // A field only code that runs calls runs nothing where code has
            // to end.
            let left_out = match (code_only, ctor) {
                (Some(fields), Some(ctor)) => place
                    .checked_sub(params)
                    .is_some_and(|field| code_only_at(fields, ctor, field)),
                _ => false,
            };
            if left_out {
                continue;
            }
            match store.term(term) {
                Some(Term::Global(other, ..)) => {
                    let origin = store.origin(term).unwrap_or(Origin::CHECKER);
                    reasons.push(Reason::through(Table::MayNotEnd, other, origin));
                    reasons.push(Reason::through(holds, other, origin));
                }
                // A record written in a field is held there as a named one
                // is (`lang.md` 2.8).
                _ if is_record(store, term) => stack.push(term),
                _ => {}
            }
        }
    }
    reasons
}

/// The table of the records that hold what may not end that a walk with
/// `code_only` reads: the bit that leaves those fields out with it, the bit
/// that counts every field without.
fn holds_table(code_only: Option<&[Vec<bool>]>) -> Table {
    match code_only {
        Some(_) => Table::HoldsEnding,
        None => Table::HoldsAll,
    }
}

/// Whether the record `record`, a constructor applied or a tuple, holds in a
/// field the name of a definition that may not end, or of a record that
/// holds one as the checker's table has it, or such a record written there.
fn record_endless<S: Terms>(
    kernel: &Kernel<'_, S>,
    code_only: Option<&[Vec<bool>]>,
    record: TermId,
) -> bool {
    record_reasons(kernel.store, kernel.signature, code_only, record)
        .iter()
        .any(|reason| {
            reason
                .through
                .is_some_and(|(table, other)| tables::entry(kernel, table, other))
        })
}

/// The entries of `id` in the table of the records that hold what may not
/// end (`lang.md` 2.8), each way of counting the fields on its own, checked
/// as least tables ([`tables::check_least`]): a body that is an alias of a
/// global holds what that global holds, a record written there holds what
/// [`record_reasons`] finds in it, and any other body, a function's
/// included, holds nothing.
///
/// # Cost
///
/// For a body that is a record, two [`record_reasons`]: linear in its fields
/// and the records written in them. Constant otherwise.
///
/// # Mirrors
///
/// `lus_core::check::ends::fill_may_not_end`, which fills the table
/// (`lang.md` 2.8).
///
/// # Called by
///
/// [`check_ending`].
fn check_holds<S: Terms>(
    kernel: &Kernel<'_, S>,
    cycles: &Cycles,
    id: GlobalId,
) -> Result<(), Refusal> {
    let (store, signature, info) = (kernel.store, kernel.signature, kernel.info);
    let body = signature.global(id).and_then(|decl| decl.body());
    let origin = body
        .and_then(|body| store.origin(body))
        .unwrap_or(Origin::CHECKER);
    // What the definition holds: its value, or what it gives back when it is
    // a function (`lang.md` 2.8).
    let leaves = match (body, signature.body_is_function(store, id)) {
        (Some(body), Some(false)) => vec![body],
        (Some(body), Some(true)) => lus_term::children::result_leaves(store, body),
        _ => Vec::new(),
    };
    for code_only in [None, Some(info.code_only.as_slice())] {
        let table = holds_table(code_only);
        let mut reasons = Vec::new();
        for &leaf in &leaves {
            let at = store.origin(leaf).unwrap_or(origin);
            match store.term(leaf) {
                // An alias of a global holds what it holds.
                Some(Term::Global(other, ..)) => reasons.push(Reason::through(table, other, at)),
                // A call of a global gives back what its result holds.
                Some(Term::App(head, _))
                    if !is_record(store, leaf)
                        && let Some(Term::Global(other, ..)) = store.term(head) =>
                {
                    reasons.push(Reason::through(table, other, at));
                }
                _ if is_record(store, leaf) => {
                    reasons.extend(record_reasons(store, signature, code_only, leaf));
                }
                // Anything else holds nothing new: a parameter was a
                // mention where it was given.
                _ => {}
            }
        }
        if let Err(broken) = tables::check_least(kernel, cycles, table, id, &reasons) {
            let at = match broken {
                Broken::Unclosed(at) => at,
                Broken::Unwitnessed => origin,
            };
            return Err(Refusal {
                origin: at,
                global: id,
                why: Why::Ending(id),
                error: None,
            });
        }
    }
    Ok(())
}

/// Whether the head of a call is a type former: a `type`, or a global whose
/// declared type ends in a sort.
///
/// # Cost
///
/// Walks the `Pi`s of the declared type of a global head, once each.
///
/// # Mirrors
///
/// `lus_core::check::ends::forms_a_type`, the heads whose arguments are
/// read for their identity (`lang.md` 2.8).
///
/// # Called by
///
/// `crate::ending::facts_of`, `crate::typing::app_type`.
pub(crate) fn forms_a_type<S: Terms>(store: &S, signature: &Signature, head: TermId) -> bool {
    match store.term(head) {
        Some(Term::TypeCon(..)) => true,
        Some(Term::Global(id, ..)) => {
            let Some(mut at) = signature.global(id).map(|decl| decl.ty) else {
                return false;
            };
            loop {
                match store.term(at) {
                    Some(Term::Sort(..)) => return true,
                    Some(Term::Pi(_, body, _)) => at = body,
                    _ => return false,
                }
            }
        }
        _ => false,
    }
}

/// True where a mention of the global `id` would let what may not end run
/// where it must end: a definition that may not end, or a record that holds
/// one in a field that code that has to end may call (`lang.md` 2.8).
///
/// # Cost
///
/// One read of the table and one [`holds_endless`].
///
/// # Called by
///
/// [`mention_in`], [`projection_in`], [`held_name`].
pub(crate) fn endless<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> bool {
    entry(&kernel.info.may_not_end, id)
        || holds_endless(kernel.info, Some(&kernel.info.code_only), id)
}

/// The number of parameters of a global, for its recursive calls: the binders
/// of the `Lam` or `Fix` its body is. A body of any other shape takes none.
fn params_of<S: Terms>(store: &S, body: Option<TermId>) -> u32 {
    let Some(body) = body else { return 0 };
    match store.term(body) {
        Some(Term::Lam(binders, _)) => store.telescope_len(binders),
        Some(Term::Fix(id)) => store
            .fix_data(id)
            .map_or(0, |data| store.telescope_len(data.telescope)),
        _ => 0,
    }
}

// ---- the cycles of globals ---------------------------------------------------

/// The cycles of the globals of a program and what the table of what may not
/// end has to say about each. It is found once, before the globals are
/// checked, and read by `check_ending` for each.
///
/// # Invariants
///
/// `order`, `facts`, `component` and `recursive` are parallel: the entry at a
/// position belongs to the global at that position of `order`, and `position`
/// maps each global to it. `members` is indexed by component number, and every
/// global of `order` is in the list of its component, in the order given. A
/// global given twice is held once.
#[derive(Clone, Debug, Default)]
pub struct Cycles {
    /// Where each global given stands in `facts`.
    position: BTreeMap<GlobalId, usize>,
    /// The globals given, each once, in the order given.
    order: Vec<GlobalId>,
    /// What the body of each one mentions.
    facts: Vec<Facts>,
    /// The component of each one.
    component: Vec<u32>,
    /// The members of each component, in the order given.
    members: Vec<Vec<GlobalId>>,
    /// True for a global whose body mentions a global of its component,
    /// itself included: its calls there are recursive.
    recursive: Vec<bool>,
}

impl Cycles {
    /// The cycles of `globals`, the globals to check in the order the
    /// elaborator checked them. A global may be given twice; it counts once.
    /// A term the store does not hold refuses with `Why::Malformed`.
    ///
    /// # Cost
    ///
    /// Walks the body of every given global once, by [`facts_of`], which keeps
    /// a table of seen terms, so each term of a body counts once however often
    /// the store shares it. Then one pass of
    /// [`crate::level::strong_components`] over the graph of mentions: linear
    /// in the globals plus the mentions, with a lookup in a map of positions
    /// for each mention. It is made once for the program, not per global;
    /// [`crate::cycles_of`] calls it before any global is checked.
    ///
    /// # Mirrors
    ///
    /// `lus_elab::passes::globals_of`, which splits the globals of a module
    /// into the strongly connected components of the relation "the body of one
    /// mentions the other" and runs the passes of recursion and ending on each,
    /// `lang.md` 2.8.
    ///
    /// # Called by
    ///
    /// [`crate::cycles_of`].
    pub fn of<S: Terms>(kernel: &Kernel<'_, S>, globals: &[GlobalId]) -> Result<Cycles, Refusal> {
        let (store, signature) = (kernel.store, kernel.signature);
        let mut cycles = Cycles::default();
        for id in globals {
            if cycles.position.contains_key(id) {
                continue;
            }
            let malformed = Refusal {
                origin: Origin::CHECKER,
                global: *id,
                why: Why::Malformed,
                error: None,
            };
            let decl = signature.global(*id).ok_or_else(|| malformed.clone())?;
            let facts = match decl.body() {
                Some(body) => facts_of(store, signature, body).ok_or_else(|| malformed.clone())?,
                None => Facts::default(),
            };
            cycles.position.insert(*id, cycles.order.len());
            cycles.order.push(*id);
            cycles.facts.push(facts);
        }
        let successors: Vec<Vec<u32>> = cycles
            .facts
            .iter()
            .map(|facts| {
                facts
                    .mentions
                    .iter()
                    .chain(&facts.called)
                    .filter_map(|(id, _)| cycles.position.get(id))
                    .map(|at| u32::try_from(*at).unwrap_or(u32::MAX))
                    .collect()
            })
            .collect();
        cycles.component = strong_components(&successors);
        let count = cycles.component.iter().map(|c| c.saturating_add(1)).max();
        cycles.members = vec![Vec::new(); count.unwrap_or(0) as usize];
        for (at, component) in cycles.component.iter().enumerate() {
            if let (Some(members), Some(id)) = (
                cycles.members.get_mut(*component as usize),
                cycles.order.get(at),
            ) {
                members.push(*id);
            }
        }
        cycles.recursive = (0..cycles.order.len())
            .map(|at| {
                let mine = cycles.component.get(at);
                successors
                    .get(at)
                    .into_iter()
                    .flatten()
                    .any(|to| cycles.component.get(*to as usize) == mine)
            })
            .collect();
        Ok(cycles)
    }

    /// The globals of the cycle of `id`, in the order they were given; `id`
    /// alone when it is in no cycle, and nothing when it was not given.
    ///
    /// # Cost
    ///
    /// Logarithmic in the number of globals: a lookup in the map of positions,
    /// then two indexings. It never copies the members.
    ///
    /// # Called by
    ///
    /// [`check_entry`], [`check_recursion`].
    pub fn cycle(&self, id: GlobalId) -> &[GlobalId] {
        self.position
            .get(&id)
            .and_then(|at| self.component.get(*at))
            .and_then(|component| self.members.get(*component as usize))
            .map_or(&[], Vec::as_slice)
    }

    /// True when the body of `id` mentions a global of its own cycle, itself
    /// included, so that the rules of recursion apply to those calls.
    ///
    /// # Cost
    ///
    /// Logarithmic in the number of globals: a lookup in the map of positions.
    ///
    /// # Called by
    ///
    /// [`check_ending`].
    pub fn is_recursive(&self, id: GlobalId) -> bool {
        self.position
            .get(&id)
            .and_then(|at| self.recursive.get(*at))
            .copied()
            .unwrap_or(false)
    }

    /// The facts of a global given.
    fn facts(&self, id: GlobalId) -> Option<&Facts> {
        self.facts.get(*self.position.get(&id)?)
    }
}

// ---- the check of one global -----------------------------------------------

/// Checks the recursion of the global `id` (`Why::Recursion`) and its entry
/// in the table of what may not end (`Why::Ending`), against the cycles of
/// the program. A global that is not in `cycles` refuses with
/// `Why::Malformed`.
///
/// # Cost
///
/// One `check_recursion`, one `check_entry` and one `check_holds`. The first
/// walks the body as a tree, with no table of seen terms. For each local
/// function or loop that calls itself and is not `unbounded` it then walks
/// the body of that function once more, its parameters read at the
/// checker's list, so one nested in another is walked again by each outer
/// one. When `id` is in a cycle it walks the body of `id` once more the same
/// way and checks each call it makes inside the cycle against the callee's
/// list: each member checks its own calls, so a cycle is walked once in all.
/// The other two read the reasons of the body once each, through
/// [`tables::check_least`], with one read of the tables for each.
///
/// # Invariants
///
/// Reads the table of what may not end and the table of kinds as they stand;
/// never writes them. A global that `cycles` does not hold is refused as
/// malformed.
///
/// # Mirrors
///
/// `lus_core::check::recursion::check_globals`, every call in a cycle passes
/// a piece of a parameter and a self name is never a value, `lang.md` 2.8 and
/// 2.14, `lus_core::check::ends::fill_may_not_end`, the table of what may
/// not end, `lang.md` 2.8, and `lus_core::check::ends::term_may_not_end_at`,
/// the reasons a body gives its entry of that table, `lang.md` 2.8.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_ending<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cycles: &Cycles,
    id: GlobalId,
) -> Result<(), Refusal> {
    let refuse = |origin: Origin, why: Why| Refusal {
        origin,
        global: id,
        why,
        error: None,
    };
    let facts = cycles
        .facts(id)
        .ok_or_else(|| refuse(Origin::CHECKER, Why::Malformed))?;
    if let Some(body) = facts.body {
        check_recursion(kernel, cycles, id, body)?;
    }
    // The function the checker makes of a body calls itself by its own
    // name, so a definition alone is read too.
    crate::expansion::check_expansion(kernel, cycles.cycle(id), id)?;
    check_entry(kernel, cycles, id, facts)?;
    check_holds(kernel, cycles, id)
}

/// The rules of recursion on what a global declares besides its body: the
/// type it is given, the same rules as a body's for every loop and function in
/// it or in a default of a binder of it (`lang.md` 2.8, 2.14). The type is
/// checked as written, so a loop that never ends in it is refused where it
/// stands. It names the global `kernel.global`.
///
/// # Cost
///
/// One walk of the declared type as a tree, with the rules of recursion, and
/// for each local function or loop in it that calls itself the same walks as in
/// [`check_ending`] for a body. No cycle is read.
///
/// # Mirrors
///
/// `lus_core::check::recursion::check_globals`, where the declared type of
/// each global of a cycle is walked for its loops too, `lang.md` 2.8 and 2.14.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_declared<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let decl = kernel
        .signature
        .global(id)
        .ok_or_else(|| kernel.refuse(Origin::CHECKER, Why::Malformed))?;
    let mut rules = declaration_rules(kernel, decl.ty);
    rules.walk_under(decl.ty, 0)
}

/// The rules of recursion on a type former: the types and defaults of its
/// parameters and indices, the fields of each constructor under the
/// parameters, and the indices of its result. It names the global
/// `kernel.global`.
///
/// # Cost
///
/// One walk, as a tree, of every term [`former_terms`] gives: a type or default
/// of a binder or an index of a result. Each walk first pushes one entry for
/// each binder the term stands under, so a term under `u` binders costs its
/// size plus `u`.
///
/// # Called by
///
/// [`crate::check_rest`], [`crate::check_former`].
pub fn check_former_ending<S: Terms>(
    kernel: &Kernel<'_, S>,
    type_con: TypeConId,
) -> Result<(), Refusal> {
    let malformed = || kernel.refuse(Origin::CHECKER, Why::Malformed);
    let terms = former_terms(kernel.store, kernel.signature, type_con).ok_or_else(malformed)?;
    let mut rules = declaration_rules(kernel, TermId::new(0));
    for found in terms {
        match found {
            FormerTerm::Term { term, under, .. } => rules.walk_under(term, under)?,
            FormerTerm::NoTelescope(_) => return Err(rules.refuse(rules.top, Why::Malformed)),
            FormerTerm::NoCtor => return Err(malformed()),
        }
    }
    Ok(())
}

/// The entries of the table of the fields that only code that runs calls,
/// for the constructors of one type former: each field the table says yes
/// of is declared of a function type that runs and takes or gives a value
/// used once, under the parameters of its type and the fields before it. A
/// call through such a field is no term, so it stands only where code runs
/// (rule 6 of `lang.md` 1.3), and a definition that may not end held there
/// never runs where code has to end (`lang.md` 2.8). An entry that says no
/// asks nothing: the field counts as any other. It names the global
/// `kernel.global`.
///
/// # Cost
///
/// Nothing for a constructor whose entries all say no. Otherwise one
/// opening of the parameters and of the fields, each binder's type evaluated
/// once, then for each field that says yes one `whnf`, one
/// [`kind_of_function`] and one [`takes_or_gives_once_in`].
///
/// # Mirrors
///
/// `lus_core::check::ends::fill_code_only`, which fills the table
/// (`lang.md` 2.8, rule 6 of 1.3).
///
/// # Called by
///
/// [`crate::check_rest`], [`crate::check_former`].
pub fn check_code_only<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    type_con: TypeConId,
) -> Result<(), Refusal> {
    let malformed = |kernel: &Kernel<'_, S>| kernel.refuse(Origin::CHECKER, Why::Malformed);
    let Some(decl) = kernel.signature.type_con(type_con) else {
        return Err(malformed(kernel));
    };
    let (params, ctors) = (decl.own_params, decl.ctors.clone());
    let says = |kernel: &Kernel<'_, S>, ctor: CtorId| {
        lus_term::read_set::note(|| lus_term::read_set::Read::Ctor(ctor));
        kernel
            .info
            .code_only
            .get(ctor.index() as usize)
            .cloned()
            .unwrap_or_default()
    };
    if ctors
        .iter()
        .all(|&ctor| !says(kernel, ctor).contains(&true))
    {
        return Ok(());
    }
    let cx = Context::new().erased();
    let (after_params, _) =
        open_binders(kernel, &cx, &Telescope::of_term(cx.env().clone(), params))?;
    for ctor in ctors {
        let answers = says(kernel, ctor);
        if !answers.contains(&true) {
            continue;
        }
        let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.own_fields) else {
            return Err(malformed(kernel));
        };
        if answers.len() != kernel.store.telescope_len(fields) as usize {
            return Err(malformed(kernel));
        }
        let telescope = Telescope::of_term(after_params.env().clone(), fields);
        let (inner, _) = open_binders(kernel, &after_params, &telescope)?;
        let base = after_params.depth().0 as usize;
        for (place, _) in answers.iter().enumerate().filter(|(_, says)| **says) {
            let level = u32::try_from(base.saturating_add(place)).map_err(|_| malformed(kernel))?;
            let Some(ty) = inner.at_level(Lvl(level)).map(|local| local.ty.clone()) else {
                return Err(malformed(kernel));
            };
            // A tracked function is called in tracked code, and an erased one,
            // as one whose result is a type, anywhere: only one that runs is
            // called where code runs alone (`lang.md` 1.2).
            let normal = whnf(kernel, &ty)?;
            let runs =
                kind_of_function(kernel, &inner, &normal)? == Some(lus_term::check::Kind::Runs);
            if !runs || !takes_or_gives_once_in(kernel, &inner, &normal)? {
                return Err(kernel.refuse(Origin::CHECKER, Why::Ending(kernel.global)));
            }
        }
    }
    Ok(())
}

/// A walk for a declaration: no cycle, since a type is no call of the
/// definitions around it, and no function whose binders are the global's.
fn declaration_rules<'a, S: Terms>(kernel: &'a Kernel<'a, S>, top: TermId) -> Rules<'a, S> {
    Rules {
        store: kernel.store,
        signature: kernel.signature,
        info: kernel.info,
        refinements: &kernel.refinements,
        global: kernel.global,
        cycle: &[],
        scope: Vec::new(),
        fixes: Vec::new(),
        depth: Depth::default(),
        top,
    }
}

/// A mention of the global `id` where typing stands, at `at`. In an erased
/// position, and in a tracked function, it must not be a definition that may
/// not end (`lang.md` 2.8): such a definition is never erased, so it cannot
/// stand for a proof, and a tracked function ends. Nor may it be a record
/// that holds one, which what takes it may project. A
/// binding of one is never `ghost` for the same reason, and its value is typed at
/// the binding's mark, so it is caught here too.
///
/// # Cost
///
/// The position and the tables of what may not end and of the records that
/// hold it are read: constant.
///
/// # Mirrors
///
/// `lus_core::check::ends::erased_may_not_end_at`, a mention of a definition
/// that may not end in a position that has to end, `lang.md` 2.8.
///
/// # Called by
///
/// `crate::forms::constant_type`, `crate::typing::type_of_term`.
pub fn mention_in<S: Terms>(
    kernel: &Kernel<'_, S>,
    cx: &Context,
    id: GlobalId,
    at: Origin,
) -> Result<(), Refusal> {
    if must_end(cx) && endless(kernel, id) {
        return Err(kernel.refuse(at, Why::MayNotEnd(id)));
    }
    Ok(())
}

/// A projection of the field `field` of `base` where typing stands, at `at`:
/// where it must end, the field may not be a definition that may not end,
/// or a record that holds one (`lang.md` 2.8). True when `base` is a global
/// whose fields are known: the projection reads that field and nothing of
/// the rest, so the base is no mention.
///
/// # Cost
///
/// One [`held_field`], and where the position must end and the field is a
/// global, one [`holds_endless`].
///
/// # Mirrors
///
/// `lus_core::check::ends::erased_may_not_end_at`, a projection of a field
/// that may not end in a position that has to end (`lang.md` 2.8).
///
/// # Called by
///
/// `crate::typing::proj_type`.
pub fn projection_in<S: Terms>(
    kernel: &Kernel<'_, S>,
    cx: &Context,
    base: TermId,
    field: u32,
    at: Origin,
) -> Result<bool, Refusal> {
    let Some(held) = held_fields(kernel.store, kernel.signature, base, field) else {
        return Ok(false);
    };
    if must_end(cx) {
        for held in held {
            if let Some(Term::Global(id, ..)) = kernel.store.term(held)
                && endless(kernel, id)
            {
                return Err(kernel.refuse(at, Why::MayNotEnd(id)));
            }
            // A record written in the field is held there, and what takes it
            // may project it.
            if is_record(kernel.store, held)
                && record_endless(kernel, Some(&kernel.info.code_only), held)
            {
                return Err(kernel.refuse(at, Why::MayNotEnd(kernel.global)));
            }
        }
    }
    Ok(matches!(
        kernel.store.term(base),
        Some(Term::Global(..) | Term::App(..))
    ))
}

/// The callee of a call whose field a projection reads, where typing
/// stands, at `at`: where code has to end it may not be a definition that
/// may not end (`lang.md` 2.8). What it gives back is read by the
/// projection, field by field ([`projection_in`]), so the records it holds
/// are no mention here.
///
/// # Cost
///
/// One read of the table of what may not end.
///
/// # Called by
///
/// `crate::typing::type_of_term`.
pub fn callee_in<S: Terms>(
    kernel: &Kernel<'_, S>,
    cx: &Context,
    id: GlobalId,
    at: Origin,
) -> Result<(), Refusal> {
    if must_end(cx) && entry(&kernel.info.may_not_end, id) {
        return Err(kernel.refuse(at, Why::MayNotEnd(id)));
    }
    Ok(())
}

/// True when the global given as the argument at `place` of the
/// constructor `head` may skip the check of a mention. Where code need not
/// end, a name held in a field runs nothing, the name of a definition that
/// may not end included. Where it has to end, what takes the record may
/// project it, so only a field only code that runs calls holds a name that
/// is no mention there, and a parameter of the type is read for its
/// identity (`lang.md` 2.8, rule 6 of 1.3).
///
/// # Cost
///
/// Where code need not end, one read of the table and one [`holds_endless`];
/// where it has to end, one read of the table of the fields only code that
/// runs calls.
///
/// # Called by
///
/// `crate::typing::app_type`.
pub fn held_name<S: Terms>(
    kernel: &Kernel<'_, S>,
    cx: &Context,
    head: TermId,
    place: usize,
    id: GlobalId,
) -> bool {
    if !must_end(cx) {
        return endless(kernel, id);
    }
    let Some(Term::Ctor(ctor, ..)) = kernel.store.term(head) else {
        return false;
    };
    // A parameter of the type is read for its identity, as a type former
    // reads its arguments.
    let params = ctor_params(kernel.store, kernel.signature, Some(ctor));
    match place.checked_sub(params) {
        Some(field) => code_only_at(&kernel.info.code_only, ctor, field),
        None => held_argument(kernel, id),
    }
}

/// True when the global given as an argument may skip the check of a
/// mention: a record that holds what may not end, given to a constructor or
/// a type former, which hold or read its identity, or to a key of a call
/// that runs, which is the instance the callee is built for (`lang.md` 2.8).
///
/// # Cost
///
/// One read of the table and one [`holds_endless`].
///
/// # Called by
///
/// `crate::typing::app_type`.
pub fn held_argument<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> bool {
    !entry(&kernel.info.may_not_end, id) && holds_endless(kernel.info, None, id)
}

/// A local function or loop where typing stands, at `at`: an `unbounded`
/// loop, which is opaque, is an error in an erased position and in a tracked
/// function (`lang.md` 2.8).
/// It names the entry of the global being checked, which the loop makes true.
///
/// # Cost
///
/// Constant time.
///
/// # Mirrors
///
/// `lus_core::check::ends::erased_may_not_end_at`, an unbounded loop in a
/// position that has to end, `lang.md` 2.8.
///
/// # Called by
///
/// `crate::typing::fix_type`.
pub fn loop_in<S: Terms>(
    kernel: &Kernel<'_, S>,
    cx: &Context,
    unfold: Unfold,
    at: Origin,
) -> Result<(), Refusal> {
    if must_end(cx) && unfold == Unfold::Opaque {
        return Err(kernel.refuse(at, Why::MayNotEnd(kernel.global)));
    }
    Ok(())
}

/// True where what stands has to end: in an erased position, and in the body
/// of a tracked function (`lang.md` 2.8).
fn must_end(cx: &Context) -> bool {
    cx.position() == Position::Erased || cx.in_tracked_function()
}

/// The entry of `id` in a table by global, false past its end.
///
/// Every table by global it is given is the checker's table of what may not
/// end, so the read is noted as one of the checker's answers.
fn entry(table: &[bool], id: GlobalId) -> bool {
    crate::note_info(id);
    table.get(id.index() as usize).copied().unwrap_or(false)
}

/// The entry of `id` in the table of what may not end, checked as a least
/// table ([`tables::check_least`]): its reasons are an opaque loop in its
/// body, and each global the body mentions, gives a type former, projects
/// or holds in a field of a record it writes, which may not end or holds
/// what may not end (`lang.md` 2.8). A mention is enough and a call is not,
/// so a call of a function value adds nothing. An erased or tracked
/// definition says no.
fn check_entry<S: Terms>(
    kernel: &Kernel<'_, S>,
    cycles: &Cycles,
    id: GlobalId,
    facts: &Facts,
) -> Result<(), Refusal> {
    let refuse = |origin: Origin| Refusal {
        origin,
        global: id,
        why: Why::Ending(id),
        error: None,
    };
    let info = kernel.info;
    let given = entry(&info.may_not_end, id);
    let ends = matches!(
        crate::listed_kind(info, id),
        Some(lus_term::check::Kind::Erased | lus_term::check::Kind::Tracked)
    );
    if given && ends {
        // An erased definition never runs, so nothing of it may be a loop
        // that runs (`lang.md` 2.8: never erased), and a tracked function
        // ends.
        return Err(refuse(facts.origin));
    }
    // A definition that runs may run any field of a record it mentions. One
    // that is erased or tracked runs nothing, so a field only code that runs
    // calls holds nothing there (`lang.md` 2.8, rule 6 of 1.3).
    let code_only = ends.then_some(info.code_only.as_slice());
    let reasons = reasons_of(kernel, facts, code_only);
    match tables::check_least(kernel, cycles, Table::MayNotEnd, id, &reasons) {
        Ok(()) => Ok(()),
        Err(Broken::Unclosed(origin)) => Err(refuse(origin)),
        Err(Broken::Unwitnessed) => Err(refuse(facts.origin)),
    }
}

/// The reasons a body gives its entry of the table of what may not end, in
/// the order of their places: an opaque loop in it, and each name that
/// counts as a mention, read through the tables of what may not end and of
/// the records that hold it.
fn reasons_of<S: Terms>(
    kernel: &Kernel<'_, S>,
    facts: &Facts,
    code_only: Option<&[Vec<bool>]>,
) -> Vec<Reason> {
    let holds = holds_table(code_only);
    let mut reasons: Vec<Reason> = facts.opaque.map(Reason::own).into_iter().collect();
    // A mention of a record that holds what may not end counts as one of
    // what it holds, since what takes the record may project it; given to a
    // type former it is only its identity, and a projection reads the one
    // field it names (`lang.md` 2.8).
    let endless = |reasons: &mut Vec<Reason>, other: GlobalId, origin: Origin| {
        reasons.push(Reason::through(Table::MayNotEnd, other, origin));
        reasons.push(Reason::through(holds, other, origin));
    };
    for &(other, origin) in &facts.mentions {
        match facts.alias == Some(other) {
            true => reasons.push(Reason::through(Table::MayNotEnd, other, origin)),
            false => endless(&mut reasons, other, origin),
        }
    }
    for &(other, origin) in facts.formed.iter().chain(&facts.called) {
        reasons.push(Reason::through(Table::MayNotEnd, other, origin));
    }
    for &(other, origin) in &facts.projected {
        endless(&mut reasons, other, origin);
    }
    // A name in a field of a record the body writes is a mention, but for a
    // field only code that runs calls in a definition that runs nothing.
    for &(other, ctor, field, origin) in &facts.fielded {
        if !code_only.is_some_and(|table| code_only_at(table, ctor, field)) {
            endless(&mut reasons, other, origin);
        }
    }
    for &(record, origin) in &facts.projected_records {
        let inner = record_reasons(kernel.store, kernel.signature, code_only, record);
        reasons.extend(inner.into_iter().map(|reason| Reason { origin, ..reason }));
    }
    reasons.sort_by_key(|reason| reason.origin.0);
    reasons
}

/// The rules of recursion on the body of `id`: every occurrence of a self
/// name is a call with every argument, a loop's calls are in tail position,
/// every local function or loop that is not opaque recurses on a piece of a
/// parameter, and so does the cycle of `id` when `id` is recursive.
fn check_recursion<S: Terms>(
    kernel: &Kernel<'_, S>,
    cycles: &Cycles,
    id: GlobalId,
    body: TermId,
) -> Result<(), Refusal> {
    let (store, signature) = (kernel.store, kernel.signature);
    let cycle: Vec<(GlobalId, u32)> = if cycles.is_recursive(id) {
        cycles
            .cycle(id)
            .iter()
            .map(|member| {
                let body = signature.global(*member).and_then(|decl| decl.body());
                (*member, params_of(store, body))
            })
            .collect()
    } else {
        Vec::new()
    };
    let refinements = &kernel.refinements;
    let mut rules = Rules {
        store,
        signature,
        info: kernel.info,
        refinements,
        global: id,
        cycle: &cycle,
        scope: Vec::new(),
        fixes: Vec::new(),
        depth: Depth::default(),
        top: body,
    };
    rules.walk(body, None)?;
    if !cycle.is_empty() {
        decreases_in_cycle(kernel, id, body, &cycle)?;
    }
    Ok(())
}

/// What a variable of the scope is to the walk of the rules.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Bound {
    /// A variable with no rule of its own.
    Plain,
    /// The self name of the local function or loop of that number.
    Fix(usize),
}

/// A local function or loop whose body the walk is in.
#[derive(Clone, Copy, Debug)]
struct FixFrame {
    /// How many parameters it takes.
    arity: u32,
    /// Whether a `function` or a `loop` made it.
    kind: FixKind,
    /// How many times its body calls it, the jumps of inner loops included.
    calls: u32,
    /// For a loop, the loop in whose tail position it stands, if any: a tail
    /// position of its body is one of that loop's body too (`lang.md` 2.14).
    outer: Option<usize>,
}

/// The walk that checks every occurrence of a self name and the tail
/// position of every loop call, and runs the structural check of each local
/// function or loop that is not opaque.
struct Rules<'w, S: Terms> {
    store: &'w S,
    signature: &'w Signature,
    /// The checker's answers, which give the positions each local function
    /// or loop decreases on.
    info: &'w lus_term::check::CheckInfo,
    /// What typing learned in each branch.
    refinements: &'w Refinements,
    /// The global being checked, which every refusal names.
    global: GlobalId,
    /// The globals of its cycle and how many parameters each takes; empty
    /// when it does not recurse.
    cycle: &'w [(GlobalId, u32)],
    /// The variables in scope, the first bound first.
    scope: Vec<Bound>,
    /// The local functions and loops met so far.
    fixes: Vec<FixFrame>,
    /// How deep the walk is.
    depth: Depth,
    /// The body of the global: the binders of the function it is are the
    /// global's parameters.
    top: TermId,
}

impl<S: Terms> Rules<'_, S> {
    fn refuse(&self, term: TermId, why: Why) -> Refusal {
        Refusal {
            origin: self.store.origin(term).unwrap_or(Origin::CHECKER),
            global: self.global,
            why,
            error: None,
        }
    }

    /// What the variable `ix` means in the scope, or `None` when it is out of
    /// it.
    fn bound(&self, ix: Ix) -> Option<Bound> {
        let at = self
            .scope
            .len()
            .checked_sub(ix.0 as usize)?
            .checked_sub(1)?;
        self.scope.get(at).copied()
    }

    /// The number of parameters of `id` when it is a global of the cycle.
    fn in_cycle(&self, id: GlobalId) -> Option<u32> {
        self.cycle
            .iter()
            .find(|(member, _)| *member == id)
            .map(|(_, params)| *params)
    }

    /// True when a term that stands in tail position of the body of `tail`
    /// stands in tail position of the body of `fix`: `tail` is `fix`, or a
    /// loop in tail position of a body that is (`lang.md` 2.14). An outer
    /// loop is always met before the loops inside it, so the chain goes down
    /// and ends.
    fn tail_of(&self, tail: Option<usize>, fix: usize) -> bool {
        let mut at = tail;
        while let Some(here) = at {
            if here == fix {
                return true;
            }
            at = self
                .fixes
                .get(here)
                .and_then(|frame| frame.outer)
                .filter(|outer| *outer < here);
        }
        false
    }

    /// A call of the local function or loop `fix` with `arguments` arguments at
    /// `term`. `tail` is the innermost function or loop for which the call
    /// stands in tail position of its body.
    fn call(
        &mut self,
        fix: usize,
        args: u32,
        term: TermId,
        tail: Option<usize>,
    ) -> Result<(), Refusal> {
        let frame = *self
            .fixes
            .get(fix)
            .ok_or_else(|| self.refuse(term, Why::Malformed))?;
        // A self name is not a value (`lang.md` 2.8, 2.14): it is called with
        // every argument, and a bare name is a call only of a loop with no
        // state, whose `Fix` is its value.
        if args != frame.arity {
            return Err(self.refuse(term, Why::Recursion));
        }
        if frame.kind == FixKind::Loop && !self.tail_of(tail, fix) {
            return Err(self.refuse(term, Why::Recursion));
        }
        if let Some(frame) = self.fixes.get_mut(fix) {
            frame.calls = frame.calls.saturating_add(1);
        }
        Ok(())
    }

    /// The function the body of the global is: its binders are the global's
    /// parameters.
    fn walk_top(
        &mut self,
        telescope: lus_term::ids::TelescopeId,
        body: TermId,
    ) -> Result<(), Refusal> {
        let malformed = self.refuse(body, Why::Malformed);
        let binders = self
            .store
            .telescope(telescope)
            .ok_or_else(|| malformed.clone())?;
        let base = self.scope.len();
        for binder in binders {
            self.walk(binder.ty, None)?;
            self.walk_default(binder)?;
            self.scope.push(Bound::Plain);
        }
        let walked = self.walk(body, None);
        self.scope.truncate(base);
        walked
    }

    /// The default of a binder, walked where the binder's type is: under the
    /// binders before it, which the scope holds.
    fn walk_default(&mut self, binder: &lus_term::term::Binder) -> Result<(), Refusal> {
        match binder.default.given() {
            Some(default) => self.walk(default, None),
            None => Ok(()),
        }
    }

    /// A term that stands under `under` binders, none of them a key or a
    /// self name: a type, a default or an index of a declaration.
    fn walk_under(&mut self, term: TermId, under: u32) -> Result<(), Refusal> {
        let base = self.scope.len();
        self.scope.extend((0..under).map(|_| Bound::Plain));
        let walked = self.walk(term, None);
        self.scope.truncate(base);
        walked
    }

    fn walk(&mut self, term: TermId, tail: Option<usize>) -> Result<(), Refusal> {
        if !self.depth.enter() {
            return Err(self.refuse(term, Why::Limit));
        }
        let walked = self.walk_term(term, tail);
        self.depth.leave();
        walked
    }

    fn walk_term(&mut self, term: TermId, tail: Option<usize>) -> Result<(), Refusal> {
        let malformed = self.refuse(term, Why::Malformed);
        let node = self.store.term(term).ok_or_else(|| malformed.clone())?;
        match node {
            Term::Var(ix) => match self.bound(ix).ok_or_else(|| malformed.clone())? {
                Bound::Fix(fix) => self.call(fix, 0, term, tail),
                Bound::Plain => Ok(()),
            },
            Term::Lam(telescope, body) if term == self.top => self.walk_top(telescope, body),
            Term::Global(id, ..) => match self.in_cycle(id) {
                Some(params) if params != 0 => Err(self.refuse(term, Why::Recursion)),
                _ => Ok(()),
            },
            Term::App(head, args) => {
                let args = self.store.terms(args);
                let count = args.len() as u32;
                match self.store.term(head).ok_or_else(|| malformed.clone())? {
                    Term::Var(ix) => {
                        if let Bound::Fix(fix) = self.bound(ix).ok_or_else(|| malformed.clone())? {
                            self.call(fix, count, term, tail)?;
                        }
                    }
                    Term::Global(id, ..) => {
                        if let Some(params) = self.in_cycle(id)
                            && params != count
                        {
                            return Err(self.refuse(term, Why::Recursion));
                        }
                    }
                    // A loop applied to its first values runs where it is
                    // written, so it keeps the tail position of the call.
                    Term::Fix(id) => self.walk_fix(head, id, tail, count)?,
                    _ => self.walk(head, None)?,
                }
                for arg in args {
                    if !in_scope_of_hole(self.store, head, *arg) {
                        self.walk(*arg, None)?;
                    }
                }
                Ok(())
            }
            // A loop with no state runs where it is written, bare.
            Term::Fix(id) => self.walk_fix(term, id, tail, 0),
            // A decided hole is erased and runs nothing (`lang.md` 3.1): its
            // goal restates the types of the locals it stood under, a
            // hypothesis of a branch among them, and each of those is walked
            // where it is bound. A call there, `self(k)` read out of the
            // hypothesis of a `match` on `self(k)`, is no call of the
            // recursion (2.8).
            Term::Decided(_) => Ok(()),
            _ => {
                let parts = parts_and_defaults(self.store, self.signature, node)
                    .ok_or_else(|| malformed.clone())?;
                self.walk_parts(&parts, tail)
            }
        }
    }

    /// The parts of a term, each under its binders. A part in tail position
    /// keeps the loop it is a tail of; any other part is a tail of none.
    fn walk_parts(&mut self, parts: &[Part], tail: Option<usize>) -> Result<(), Refusal> {
        let base = self.scope.len();
        let mut saved = None;
        for part in parts {
            self.scope.truncate(base);
            if part.edge == Edge::Closed && saved.is_none() {
                saved = Some(std::mem::take(&mut self.scope));
            }
            if part.edge == Edge::Closed {
                self.scope.clear();
            }
            for _ in 0..part.under {
                self.scope.push(Bound::Plain);
            }
            let here = if part.edge == Edge::Tail { tail } else { None };
            self.walk(part.term, here)?;
        }
        if let Some(saved) = saved {
            self.scope = saved;
        }
        self.scope.truncate(base);
        Ok(())
    }

    /// A local function or loop, applied to `arguments` arguments where it stands:
    /// its binders and result, then its body with its self name bound last,
    /// and then, when it is not opaque and calls itself, the structural check
    /// of `lang.md` 2.8. A loop given all its first values in tail position of
    /// the body of `tail` runs there, so its body's tail positions are that
    /// body's too (2.14).
    fn walk_fix(
        &mut self,
        term: TermId,
        id: lus_term::ids::FixId,
        tail: Option<usize>,
        args: u32,
    ) -> Result<(), Refusal> {
        let malformed = self.refuse(term, Why::Malformed);
        let data = self.store.fix_data(id).ok_or_else(|| malformed.clone())?;
        let binders = self
            .store
            .telescope(data.telescope)
            .ok_or_else(|| malformed.clone())?;
        let base = self.scope.len();
        for binder in binders {
            self.walk(binder.ty, None)?;
            self.walk_default(binder)?;
            self.scope.push(Bound::Plain);
        }
        self.walk(data.result, None)?;
        let fix = self.fixes.len();
        let arity = binders.len() as u32;
        let runs_here = data.kind == FixKind::Loop && args == arity;
        self.fixes.push(FixFrame {
            arity,
            kind: data.kind,
            calls: 0,
            outer: if runs_here { tail } else { None },
        });
        self.scope.push(Bound::Fix(fix));
        let walked = self.walk(data.body, Some(fix));
        self.scope.truncate(base);
        walked?;
        let calls = self.fixes.get(fix).map_or(0, |frame| frame.calls);
        // An `unbounded` loop owes no measure (`lang.md` 2.14); every other
        // recursion is structural, a loop with a fuel on its fuel. The jumps
        // of inner loops are calls of this one: the walk of the pieces meets
        // them in the inner bodies, where the variables of this body are what
        // they were at its entry, so they owe the same decrease as a `self`.
        if data.unfold == Unfold::Opaque || calls == 0 {
            return Ok(());
        }
        let list = fix_list(self.info, id);
        let mut kinds = vec![Rel::default(); base];
        kinds.extend(listed(arity, &list));
        kinds.push(Rel::self_fix());
        let sites = Pieces::run(
            self.store,
            self.signature,
            self.refinements,
            self.global,
            self.global,
            Target::Fix,
            kinds,
            data.body,
        )?;
        match sites.iter().find(|site| !decreases(site, &list, &list)) {
            None => Ok(()),
            Some(site) => Err(self.refuse(site.term, Why::Recursion)),
        }
    }
}

// ---- pieces -----------------------------------------------------------------

/// What a term is to the places of the list of decreasing positions of the
/// recursion checked (`lang.md` 2.8), one number for each place: in `same`
/// when it is the parameter at that place itself, or a binding of it, and in
/// `piece` when it is a piece of it: a variable a pattern bound while taking
/// it apart, a field of it, or such a piece of function type applied. A term
/// in neither for a place is nothing to it there.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
struct Rel {
    same: Bits,
    piece: Bits,
    /// True for the self name of the local function or loop being checked.
    self_fix: bool,
}

impl Rel {
    /// The self name of the local function or loop being checked.
    fn self_fix() -> Rel {
        Rel {
            self_fix: true,
            ..Rel::default()
        }
    }

    /// What taking it apart, or reading a field of it, gives: a piece of
    /// each parameter it is or is a piece of.
    fn taken_apart(&self) -> Rel {
        Rel {
            piece: self.same.or(&self.piece),
            ..Rel::default()
        }
    }

    /// What applying it gives: a piece of function type applied is a piece,
    /// and a parameter itself applied is not.
    fn applied(&self) -> Rel {
        Rel {
            piece: self.piece.clone(),
            ..Rel::default()
        }
    }

    /// This, with what `other` says of each place this says nothing of.
    fn or_where_plain(&self, other: &Rel) -> Rel {
        let known = self.same.or(&self.piece);
        Rel {
            same: self.same.or(&other.same.minus(&known)),
            piece: self.piece.or(&other.piece.minus(&known)),
            self_fix: self.self_fix,
        }
    }
}

/// What the `arity` parameters of a function are to its list of decreasing
/// positions: the parameter at each place of `list` is itself at that place.
fn listed(arity: u32, list: &[u32]) -> Vec<Rel> {
    (0..arity)
        .map(|param| {
            let mut same = Bits::EMPTY;
            for (place, at) in (0u32..).zip(list) {
                if *at == param {
                    same.insert(place);
                }
            }
            Rel {
                same,
                ..Rel::default()
            }
        })
        .collect()
}

/// The checker's list of the positions a global recurses on (`compiler.md`
/// 3.4), with the read noted.
fn global_list(info: &lus_term::check::CheckInfo, id: GlobalId) -> Vec<u32> {
    crate::note_info(id);
    info.certificates
        .get(id.index() as usize)
        .map(|given| given.decreasing.clone())
        .unwrap_or_default()
}

/// The checker's list of the positions a local function or loop recurses on.
fn fix_list(info: &lus_term::check::CheckInfo, id: lus_term::ids::FixId) -> Vec<u32> {
    info.fix_certificates
        .get(id.index() as usize)
        .map(|given| given.decreasing.clone())
        .unwrap_or_default()
}

/// True when the call `site` decreases in the lexicographic order of the
/// lists (`lang.md` 2.8): at some place of them its argument at the callee's
/// position is a piece of the caller's parameter there, and at each place
/// before it the parameter itself. `mine` is the caller's list, `theirs` the
/// callee's.
fn decreases(site: &Site, mine: &[u32], theirs: &[u32]) -> bool {
    for (place, &position) in (0u32..).zip(theirs).take(mine.len()) {
        let Some(rel) = site.args.get(position as usize) else {
            return false;
        };
        if rel.piece.contains(place) {
            return true;
        }
        if !rel.same.contains(place) {
            return false;
        }
    }
    false
}

/// Which calls are recursive.
#[derive(Clone, Copy, Debug)]
enum Target<'c> {
    /// Calls of the variable that is the self name.
    Fix,
    /// Calls of these globals, each with its number of parameters.
    Cycle(&'c [(GlobalId, u32)]),
}

/// One recursive call: which of the callees it calls, and what each argument
/// is to the caller's list.
#[derive(Clone, Debug)]
struct Site {
    /// The number of the callee in the cycle, `0` for a local function.
    callee: usize,
    /// What each argument is.
    args: Vec<Rel>,
    /// The call.
    term: TermId,
}

/// The walk that finds the recursive calls of a body and, for each, what its
/// arguments are to the places of the caller's list (the table of `lang.md`
/// 2.8: a binding, a pattern, a field, a call of a piece of function type).
struct Pieces<'w, S: Terms> {
    store: &'w S,
    signature: &'w Signature,
    /// What typing learned in each branch: a variable a branch makes equal to
    /// a piece is a piece.
    refinements: &'w Refinements,
    global: GlobalId,
    /// The global whose body is walked, whose typing learned what its
    /// branches define.
    owner: GlobalId,
    target: Target<'w>,
    /// What each variable in scope is, the first bound first.
    kinds: Vec<Rel>,
    /// The recursive calls found, in the order they are met.
    sites: Vec<Site>,
    depth: Depth,
}

impl<'w, S: Terms> Pieces<'w, S> {
    /// The recursive calls of `body`, a part of the body of `owner`, with
    /// `kinds` the variables in scope. A refusal names `global`.
    #[allow(clippy::too_many_arguments)]
    fn run(
        store: &'w S,
        signature: &'w Signature,
        refinements: &'w Refinements,
        global: GlobalId,
        owner: GlobalId,
        target: Target<'w>,
        kinds: Vec<Rel>,
        body: TermId,
    ) -> Result<Vec<Site>, Refusal> {
        let mut pieces = Pieces {
            store,
            signature,
            refinements,
            global,
            owner,
            target,
            kinds,
            sites: Vec::new(),
            depth: Depth::default(),
        };
        pieces.walk(body)?;
        Ok(pieces.sites)
    }

    fn refuse(&self, term: TermId, why: Why) -> Refusal {
        Refusal {
            origin: self.store.origin(term).unwrap_or(Origin::CHECKER),
            global: self.global,
            why,
            error: None,
        }
    }

    fn kind(&self, ix: Ix) -> Rel {
        self.kinds
            .len()
            .checked_sub(ix.0 as usize)
            .and_then(|at| at.checked_sub(1))
            .and_then(|at| self.kinds.get(at))
            .cloned()
            .unwrap_or_default()
    }

    /// The callee when `head` is a recursive name.
    fn callee(&self, head: Term) -> Option<usize> {
        match (head, self.target) {
            (Term::Var(ix), Target::Fix) if self.kind(ix).self_fix => Some(0),
            (Term::Global(id, ..), Target::Cycle(cycle)) => {
                cycle.iter().position(|(member, _)| *member == id)
            }
            _ => None,
        }
    }

    /// What a term is: a variable, a field of the parameter or of a piece,
    /// or a piece of function type applied. Anything built is nothing.
    fn classify(&self, mut term: TermId) -> Rel {
        // The projections and applications from the outside in, read back
        // from the variable out.
        let mut steps: Vec<bool> = Vec::new();
        let base = loop {
            match self.store.term(term) {
                Some(Term::Var(ix)) => break self.kind(ix),
                Some(Term::Proj(base, _, _)) => {
                    steps.push(true);
                    term = base;
                }
                Some(Term::App(head, _)) => {
                    steps.push(false);
                    term = head;
                }
                _ => return Rel::default(),
            }
        };
        if base.self_fix {
            return Rel::default();
        }
        steps
            .iter()
            .rev()
            .fold(base, |rel, projected| match projected {
                true => rel.taken_apart(),
                false => rel.applied(),
            })
    }

    /// Reads what typing learned in the branch whose body is `body`, entered
    /// at the depth `base`. A definition is an equation, so a variable the
    /// branch made equal to the parameter or to a piece is one too, and so
    /// is the variable on the other side: `view_less_or_equal_is_reflexive` says that `m` and the
    /// predecessor `n1` are one number, whichever of the two unification
    /// defined (`lang.md` 2.6, 2.8). One equation may name what another made
    /// a piece, so this repeats until nothing changes; each round only grows
    /// a finite set, so it ends.
    fn refine(&mut self, body: TermId, base: usize) {
        let depth = Lvl(u32::try_from(base).unwrap_or(u32::MAX));
        let Some(learned) = self.refinements.get(&(self.owner, body, depth)) else {
            return;
        };
        loop {
            let mut changed = false;
            for (lvl, value) in learned {
                let here = self.kinds.get(lvl.0 as usize).cloned().unwrap_or_default();
                let there = self.value_kind(value);
                changed |= self.grow(lvl.0 as usize, &there);
                if let ValueKind::Var(other, spine) = value.kind()
                    && spine.is_empty()
                {
                    changed |= self.grow(other.0 as usize, &here);
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Gives a variable what `rel` says of each place it says nothing of.
    /// True when that changed something.
    fn grow(&mut self, at: usize, rel: &Rel) -> bool {
        match self.kinds.get_mut(at) {
            Some(slot) if !slot.self_fix => {
                let grown = slot.or_where_plain(rel);
                let changed = grown != *slot;
                *slot = grown;
                changed
            }
            _ => false,
        }
    }

    /// What a value is, by the rules [`Pieces::classify`] reads a term with.
    fn value_kind(&self, value: &Value) -> Rel {
        let ValueKind::Var(lvl, spine) = value.kind() else {
            return Rel::default();
        };
        let mut rel = self.kinds.get(lvl.0 as usize).cloned().unwrap_or_default();
        if rel.self_fix {
            return Rel::default();
        }
        for elim in spine {
            rel = match elim {
                Elim::Proj(_) => rel.taken_apart(),
                Elim::App(_) => rel.applied(),
                _ => Rel::default(),
            };
        }
        rel
    }

    fn walk(&mut self, term: TermId) -> Result<(), Refusal> {
        if !self.depth.enter() {
            return Err(self.refuse(term, Why::Limit));
        }
        let walked = self.walk_term(term);
        self.depth.leave();
        walked
    }

    fn walk_term(&mut self, term: TermId) -> Result<(), Refusal> {
        let malformed = self.refuse(term, Why::Malformed);
        let node = self.store.term(term).ok_or_else(|| malformed.clone())?;
        match node {
            Term::Var(_) | Term::Global(..) => {
                if let Some(callee) = self.callee(node) {
                    self.sites.push(Site {
                        callee,
                        args: Vec::new(),
                        term,
                    });
                }
                Ok(())
            }
            Term::App(head, args) => {
                let head_node = self.store.term(head).ok_or_else(|| malformed.clone())?;
                let args = self.store.terms(args);
                match self.callee(head_node) {
                    Some(callee) => {
                        let args = args.iter().map(|arg| self.classify(*arg)).collect();
                        self.sites.push(Site { callee, args, term });
                    }
                    None => self.walk(head)?,
                }
                for arg in args {
                    if !in_scope_of_hole(self.store, head, *arg) {
                        self.walk(*arg)?;
                    }
                }
                Ok(())
            }
            Term::Let(id) => {
                let data = self.store.let_data(id).ok_or_else(|| malformed.clone())?;
                self.walk(data.ty)?;
                self.walk(data.value)?;
                // A binding is transparent, so what the value is the name is
                // (`lang.md` 2.8).
                let kind = self.classify(data.value);
                self.kinds.push(kind);
                let walked = self.walk(data.body);
                self.kinds.pop();
                walked
            }
            Term::Match(id) => {
                let data = self.store.match_data(id).ok_or_else(|| malformed.clone())?;
                self.walk(data.scrutinee)?;
                // A `match` on an address takes apart the value in the cell
                // as any `match` takes apart its scrutinee, and names the
                // address and the access as well (`lang.md` 2.6).
                if let Some(place) = data.place {
                    self.walk(place.at)?;
                    self.walk(place.access)?;
                }
                // Taking the parameter, or a piece of it, apart gives pieces
                // (`lang.md` 2.6 and 2.8).
                let field = self.classify(data.scrutinee).taken_apart();
                self.kinds.push(Rel::default());
                let walked = self.walk(data.motive);
                self.kinds.pop();
                walked?;
                for branch in self.store.branches(data.branches) {
                    let count = branch_fields(self.store, self.signature, branch)
                        .ok_or_else(|| malformed.clone())?;
                    let hypotheses = self
                        .store
                        .telescope(branch.hypotheses)
                        .ok_or_else(|| malformed.clone())?;
                    let base = self.kinds.len();
                    self.kinds.extend((0..count).map(|_| field.clone()));
                    // The hypotheses stand after the fields, erased, and are
                    // no piece of anything (`lang.md` 2.6).
                    let mut walked = Ok(());
                    for hypothesis in hypotheses {
                        walked = walked.and_then(|()| self.walk(hypothesis.ty));
                        self.kinds.push(Rel::default());
                    }
                    self.refine(branch.body, base);
                    let walked = walked.and_then(|()| self.walk(branch.body));
                    self.kinds.truncate(base);
                    walked?;
                }
                if let Some(default) = data.default {
                    self.walk(default)?;
                }
                Ok(())
            }
            // The goal of a decided hole holds no call of the recursion, as
            // `Rules` reads it.
            Term::Decided(_) => Ok(()),
            _ => {
                let parts = parts_and_defaults(self.store, self.signature, node)
                    .ok_or_else(|| malformed.clone())?;
                let base = self.kinds.len();
                let mut saved = None;
                for part in &parts {
                    self.kinds.truncate(base);
                    if part.edge == Edge::Closed {
                        if saved.is_none() {
                            saved = Some(std::mem::take(&mut self.kinds));
                        }
                        self.kinds.clear();
                    }
                    // The binders a term makes, an inner function's self
                    // name among them, are nothing to the parameter.
                    self.kinds.extend((0..part.under).map(|_| Rel::default()));
                    self.walk(part.term)?;
                }
                if let Some(saved) = saved {
                    self.kinds = saved;
                }
                self.kinds.truncate(base);
                Ok(())
            }
        }
    }
}

/// The calls the global `id` makes inside its cycle each decrease in the
/// lexicographic order of the checker's lists (`lang.md` 2.8): one walk of
/// the body of `id` with its parameters read at its list, then each call
/// checked against the callee's list. A recursive global with no list, or a
/// call that does not decrease, is refused. Each member checks its own calls
/// in its own turn, so the whole cycle is checked once.
///
/// # Cost
///
/// One walk of the body of `id`, then for each call it makes inside the
/// cycle one read of the callee's list and a pass over its places.
fn decreases_in_cycle<S: Terms>(
    kernel: &Kernel<'_, S>,
    id: GlobalId,
    body: TermId,
    cycle: &[(GlobalId, u32)],
) -> Result<(), Refusal> {
    let (store, signature) = (kernel.store, kernel.signature);
    let params = cycle
        .iter()
        .find(|(member, _)| *member == id)
        .map_or(0, |(_, params)| *params);
    let list = global_list(kernel.info, id);
    let (kinds, inner) = parameters(store, body, params, &list);
    let sites = Pieces::run(
        store,
        signature,
        &kernel.refinements,
        id,
        id,
        Target::Cycle(cycle),
        kinds,
        inner,
    )?;
    for site in &sites {
        let callee = cycle.get(site.callee).map(|(member, _)| *member);
        let theirs = callee.map(|callee| global_list(kernel.info, callee));
        if !theirs.is_some_and(|theirs| decreases(site, &list, &theirs)) {
            return Err(Refusal {
                origin: store.origin(site.term).unwrap_or(Origin::CHECKER),
                global: id,
                why: Why::Recursion,
                error: None,
            });
        }
    }
    Ok(())
}

/// What the parameters of a global's body are to its list of decreasing
/// positions, and the term under them. The body is a `Lam` or a `Fix`; the
/// self name of a `Fix` is nothing to this cycle.
fn parameters<S: Terms>(store: &S, body: TermId, params: u32, list: &[u32]) -> (Vec<Rel>, TermId) {
    let mut kinds = listed(params, list);
    match store.term(body) {
        Some(Term::Lam(_, inner)) => (kinds, inner),
        Some(Term::Fix(id)) => match store.fix_data(id) {
            Some(data) => {
                kinds.push(Rel::default());
                (kinds, data.body)
            }
            None => (Vec::new(), body),
        },
        _ => (Vec::new(), body),
    }
}
