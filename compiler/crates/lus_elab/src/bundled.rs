//! A family of a cast and a function of a `cong` that the checker builds,
//! closed over what they would capture (`lang.md` 2.5). A lambda mentions no
//! variable of the scope around it whose type `Objective` refutes or does
//! not decide, and the families the checker writes name the values a cast is
//! about: the content held, the item stored, the cells cut. So each such
//! value is taken out: the family takes one first binder, a tuple of the
//! values it names, and the call of `cast_with` or `cong_with` of the
//! prelude gives it that tuple. The types its binder and its result have are
//! functions of the tuple too. The tuple is built in the body, not in a
//! lambda, and the family names nothing of the scope that the rule keeps out.
//!
//! A value is a variable with the fields taken from it, `vector.items` or
//! `data.ref`, and not the whole variable: a family that names the address of
//! a local cell takes the address, and leaves the frame mark beside it alone
//! (`lang.md` 2.10). The tuple also takes each other value the family names
//! whose type names one it takes, so the family is typed where the tuple
//! stands for them. A decided hole of the family that reads a value taken is
//! taken whole, applied to the locals of its site: what its arguments are
//! typed by stays as it was (`lang.md` 3.1).

use std::collections::{BTreeMap, BTreeSet};

use lus_core::check::nosize::is_fact_of;
use lus_core::check::typing::{field_type, type_of};
use lus_core::children::children;
use lus_core::eval::project;
use lus_core::ids::{GlobalId, Ix, Lvl, Name, Origin, TelescopeId, TermId};
use lus_core::objective::{Objective, objective};
use lus_core::strict::decided_reads;
use lus_core::term::{Binder, Form, Range, Term, Written};
use lus_core::value::Value;
use lus_core::zonk::zonk;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use lus_core::error::CoreError;

/// `cast(T, from, to, family, value, eq)` of the prelude, as `cast_with`
/// over the family closed where it names a value the rule keeps out.
pub fn cast_call(
    ctx: &mut Ctx,
    cast: GlobalId,
    [ty, from, to, family, value, eq]: [TermId; 6],
    origin: Origin,
) -> Elab<TermId> {
    let with = ctx.cx().signature().builtins().cast_with;
    if let Some(with) = with
        && let Some(closed) = close(ctx, family, &[ty], origin)?
        && let [ty] = closed.types.as_slice()
    {
        let args = [
            closed.held_ty,
            *ty,
            closed.function,
            closed.held,
            from,
            to,
            value,
            eq,
        ];
        return Ok(call(ctx, with, &args, origin));
    }
    Ok(call(ctx, cast, &[ty, from, to, family, value, eq], origin))
}

/// `cong(A, B, f, a, b, eq)` of the prelude, as `cong_with` over the
/// function closed where it names a value the rule keeps out.
pub fn cong_call(
    ctx: &mut Ctx,
    cong: GlobalId,
    [from, into, function, a, b, eq]: [TermId; 6],
    origin: Origin,
) -> Elab<TermId> {
    let with = ctx.cx().signature().builtins().cong_with;
    if let Some(with) = with
        && let Some(closed) = close(ctx, function, &[from, into], origin)?
        && let [from, into] = closed.types.as_slice()
    {
        let args = [
            closed.held_ty,
            *from,
            *into,
            closed.function,
            closed.held,
            a,
            b,
            eq,
        ];
        return Ok(call(ctx, with, &args, origin));
    }
    Ok(call(ctx, cong, &[from, into, function, a, b, eq], origin))
}

/// A call of a global.
fn call(ctx: &mut Ctx, global: GlobalId, args: &[TermId], origin: Origin) -> TermId {
    let head = ctx.add(Term::Global(global), origin);
    let range = ctx.cx_mut().store_mut().add_terms(args);
    ctx.add(Term::App(head, range), origin)
}

/// A function closed over the values of the scope it named.
pub struct Closed {
    /// The tuple type of the values, each field typed by the ones before.
    pub held_ty: TermId,
    /// The tuple of the values, as they stand in the scope.
    pub held: TermId,
    /// `function (held, x) { .. }`, which names nothing the rule keeps out.
    pub function: TermId,
    /// Each type asked, as `function (held) { .. }`.
    pub types: Vec<TermId>,
}

/// A variable of the scope and the fields taken from it, outermost first:
/// `vector.items` is the level of `vector` and the field `items`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Path {
    level: Lvl,
    fields: Vec<(u32, Name)>,
}

impl Path {
    /// Whether `self` is `other`, or `other` with more fields taken.
    fn within(&self, other: &Path) -> bool {
        self.level == other.level
            && self.fields.len() >= other.fields.len()
            && self.fields.starts_with(&other.fields)
    }
}

/// What the tuple takes: a value of the scope; or a decided hole, or an
/// unknown not solved yet, applied to values of the scope, each by its
/// application and the binders it stands under where it was found. Once the
/// unknown is solved, the tuple holds the solution.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Atom {
    Path(Path),
    Hole(TermId, u32),
    Meta(TermId, u32),
}

/// What a term names of the scope, where a rewrite can replace it.
#[derive(Default)]
struct Named {
    paths: BTreeSet<Path>,
    /// Each decided hole and each unknown applied to values of the scope,
    /// with what the arguments it reads name.
    holes: BTreeMap<Atom, BTreeSet<Path>>,
    /// A form the rewrite does not take apart: a binding, a `match`, a
    /// recursion, the cell of a local, or a decided hole whose reads are not
    /// known.
    opaque: bool,
}

impl Named {
    fn merge(&mut self, other: Named) {
        self.paths.extend(other.paths);
        for (key, reads) in other.holes {
            self.holes.entry(key).or_default().extend(reads);
        }
        self.opaque |= other.opaque;
    }
}

/// `function (x: X) { body }`, standing in the scope, over a first binder
/// that bundles the values of the scope it names and the rule keeps out,
/// with each of `types` a function of that binder. `None` where it names no
/// such value, or the term is no lambda of one binder: it is closed as it
/// is, and the rule of 2.5 reads it then.
fn close(ctx: &mut Ctx, lambda: TermId, types: &[TermId], origin: Origin) -> Elab<Option<Closed>> {
    // What the checker solved is read as solved: an unknown stands applied to
    // every variable of the scope, and names none of them once it is known.
    let depth = ctx.depth();
    let lambda = zonk(ctx.cx_mut(), depth, lambda)?;
    let mut solved = Vec::with_capacity(types.len());
    for ty in types {
        solved.push(zonk(ctx.cx_mut(), depth, *ty)?);
    }
    let types = solved.as_slice();
    let Some(Term::Lam(telescope, body)) = ctx.cx().store().term(lambda) else {
        return Ok(None);
    };
    let binder = match ctx.cx().store().telescope(telescope) {
        Some([one]) => *one,
        _ => return Ok(None),
    };
    let mut named = names(ctx, binder.ty, 0, depth);
    named.merge(names(ctx, body, 1, depth));
    for ty in types {
        named.merge(names(ctx, *ty, 0, depth));
    }
    let mut rule = Rule::new(ctx)?;
    let Some(taken) = atoms(ctx, &mut rule, named)? else {
        return Ok(None);
    };
    if taken.atoms.is_empty() {
        return Ok(None);
    }
    build(ctx, &taken, (&binder, body), types, origin)
}

/// What the tuple takes, in an order where the type of each names only the
/// ones before it: every value the family names through a variable the rule
/// keeps out; every other value it names whose type names one taken; every
/// decided hole that reads one taken; and what the types of those name
/// through a variable the rule keeps out. `None` where the family holds what
/// cannot be taken apart, and one of those is needed.
fn atoms(ctx: &mut Ctx, rule: &mut Rule, mut named: Named) -> Elab<Option<Taken>> {
    let depth = ctx.depth();
    let mut taken: BTreeSet<Atom> = BTreeSet::new();
    // The values each taken one's type names, and the type of each value.
    let mut deps: BTreeMap<Atom, Named> = BTreeMap::new();
    let mut types: BTreeMap<Path, Option<Named>> = BTreeMap::new();
    let mut quoted: BTreeMap<Atom, TermId> = BTreeMap::new();
    loop {
        let mut more: Vec<Atom> = Vec::new();
        for path in &named.paths {
            if covered(&taken, path) {
                continue;
            }
            let keep_out = rule.keeps_out(ctx, path.level)?;
            let names_taken = match keep_out {
                true => true,
                false => {
                    if !types.contains_key(path) {
                        let found = match path_type(ctx, path)? {
                            Some(ty) => {
                                let term = ctx.quote(&ty)?;
                                Some(names(ctx, term, 0, depth))
                            }
                            None => None,
                        };
                        types.insert(path.clone(), found);
                    }
                    match types.get(path) {
                        Some(Some(of)) => names_any(of, &taken),
                        _ => true,
                    }
                }
            };
            if names_taken {
                more.push(Atom::Path(path.clone()));
            }
        }
        for (atom, reads) in &named.holes {
            if taken.contains(atom) {
                continue;
            }
            let mut reads_taken = false;
            for path in reads {
                let inside = taken.iter().any(|other| match other {
                    Atom::Path(other) => path.within(other) || other.within(path),
                    _ => false,
                });
                if inside || rule.keeps_out(ctx, path.level)? {
                    reads_taken = true;
                }
            }
            if reads_taken {
                more.push(atom.clone());
            }
        }
        if more.is_empty() {
            break;
        }
        for atom in more {
            if !taken.insert(atom.clone()) {
                continue;
            }
            // What the type of the atom names is rewritten too.
            let Some(ty) = atom_type(ctx, &atom)? else {
                return Ok(None);
            };
            let term = ctx.quote(&ty)?;
            quoted.insert(atom.clone(), term);
            let of = names(ctx, term, 0, depth);
            named.paths.extend(of.paths.iter().cloned());
            for (key, reads) in &of.holes {
                named
                    .holes
                    .entry(key.clone())
                    .or_default()
                    .extend(reads.iter().cloned());
            }
            named.opaque |= of.opaque;
            deps.insert(atom, of);
        }
    }
    if named.opaque {
        return Ok(None);
    }
    // A value taken whole carries the fields of it that are named too.
    let whole: Vec<Path> = taken
        .iter()
        .filter_map(|atom| match atom {
            Atom::Path(path) => Some(path.clone()),
            Atom::Hole(..) | Atom::Meta(..) => None,
        })
        .collect();
    taken.retain(|atom| match atom {
        Atom::Path(path) => !whole
            .iter()
            .any(|other| path != other && path.within(other)),
        Atom::Hole(..) | Atom::Meta(..) => true,
    });
    Ok(ordered(&taken, &deps).map(|atoms| Taken { atoms, quoted }))
}

/// The atoms of a family in their order, with the type of each as a term of
/// the scope. A decided hole in that type is named by its place there, so
/// the type is quoted once.
struct Taken {
    atoms: Vec<Atom>,
    quoted: BTreeMap<Atom, TermId>,
}

/// Whether a value taken stands for `path`: `path` is it, or a field of it.
fn covered(taken: &BTreeSet<Atom>, path: &Path) -> bool {
    taken.iter().any(|atom| match atom {
        Atom::Path(other) => path.within(other),
        Atom::Hole(..) | Atom::Meta(..) => false,
    })
}

/// Whether what `named` names holds a value taken, or a part of one, or a
/// decided hole taken.
fn names_any(named: &Named, taken: &BTreeSet<Atom>) -> bool {
    named.paths.iter().any(|path| {
        taken.iter().any(|atom| match atom {
            Atom::Path(other) => path.within(other) || other.within(path),
            Atom::Hole(..) | Atom::Meta(..) => false,
        })
    }) || named.holes.keys().any(|atom| taken.contains(atom))
}

/// The atoms in an order where the type of each names only the ones before
/// it, the first in the order of `Atom` among those that are ready. `None`
/// where the types name each other around.
fn ordered(taken: &BTreeSet<Atom>, deps: &BTreeMap<Atom, Named>) -> Option<Vec<Atom>> {
    let needs = |atom: &Atom| -> Vec<Atom> {
        let Some(of) = deps.get(atom) else {
            return Vec::new();
        };
        taken
            .iter()
            .filter(|other| *other != atom)
            .filter(|other| match other {
                Atom::Path(path) => of
                    .paths
                    .iter()
                    .any(|named| named.within(path) || path.within(named)),
                Atom::Hole(..) | Atom::Meta(..) => of.holes.contains_key(*other),
            })
            .cloned()
            .collect()
    };
    let mut left: Vec<Atom> = taken.iter().cloned().collect();
    let mut out: Vec<Atom> = Vec::with_capacity(left.len());
    while !left.is_empty() {
        let ready = left
            .iter()
            .position(|atom| needs(atom).iter().all(|need| out.contains(need)))?;
        out.push(left.remove(ready));
    }
    Some(out)
}

/// The rule of 2.5 at the place of the cast: which variables of the scope no
/// lambda names, asked once for each.
struct Rule {
    /// The type of each fact `Objective(P)` in scope.
    known: Vec<Value>,
    asked: BTreeMap<Lvl, bool>,
}

impl Rule {
    fn new(ctx: &Ctx) -> Elab<Rule> {
        let former = ctx.cx().signature().builtins().objective;
        let mut known = Vec::new();
        for ty in ctx.types_in_scope().iter() {
            if is_fact_of(ctx.cx(), former, ty, 0)? {
                known.push(ty.clone());
            }
        }
        Ok(Rule {
            known,
            asked: BTreeMap::new(),
        })
    }

    /// Whether no lambda names the variable at `level`: `Objective` refutes
    /// or does not decide its type, whatever its class.
    fn keeps_out(&mut self, ctx: &mut Ctx, level: Lvl) -> Elab<bool> {
        if let Some(answer) = self.asked.get(&level) {
            return Ok(*answer);
        }
        let answer = match ctx.local_at(level).map(|local| local.ty.clone()) {
            Some(ty) => {
                let types = ctx.types_in_scope();
                let locals = lus_core::class::Locals::Types(&types);
                let (cx, levels) = ctx.core_mut();
                !matches!(
                    objective(cx, levels, locals, &ty, &self.known)?,
                    Objective::Yes
                )
            }
            None => true,
        };
        self.asked.insert(level, answer);
        Ok(answer)
    }
}

/// The tuple type, the tuple, the function and the types.
fn build(
    ctx: &mut Ctx,
    Taken { atoms, quoted }: &Taken,
    (binder, body): (&Binder, TermId),
    types: &[TermId],
    origin: Origin,
) -> Elab<Option<Closed>> {
    let depth = ctx.depth();
    let index: BTreeMap<Atom, usize> = atoms
        .iter()
        .enumerate()
        .map(|(at, atom)| (atom.clone(), at))
        .collect();
    let mut names = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let name = match atom {
            Atom::Path(path) => match path.fields.last() {
                Some((_, name)) => *name,
                None => match ctx.local_at(path.level) {
                    Some(local) => local.name,
                    None => return Ok(None),
                },
            },
            Atom::Hole(..) | Atom::Meta(..) => ctx.no_name(),
        };
        names.push(name);
    }
    // Each field is typed by the fields before it, which stand for the
    // values they take.
    let mut fields = Vec::with_capacity(atoms.len());
    let mut parts = Vec::with_capacity(atoms.len());
    for (at, atom) in atoms.iter().enumerate() {
        let Some(written) = quoted.get(atom).copied() else {
            return Ok(None);
        };
        let moved = Rewrite {
            depth,
            index: &index,
            names: &names,
            write: Write::Fields(at),
        };
        let Some(term) = moved.term(ctx, written, 0, true)? else {
            return Ok(None);
        };
        let name = names.get(at).copied().unwrap_or_else(|| ctx.no_name());
        fields.push(Binder::new(name, term, Written::None, false));
        parts.push(atom_term(ctx, atom, origin)?);
    }
    let fields = ctx.cx_mut().store_mut().add_telescope(&fields);
    let held_ty = ctx.add(Term::TupleTy(fields, None), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&parts);
    let held = ctx.add(Term::Tuple(held_ty, range), origin);
    let held_name = ctx.made_name("held");
    let moved = Rewrite {
        depth,
        index: &index,
        names: &names,
        write: Write::Binder,
    };
    let mut closed_types = Vec::with_capacity(types.len());
    for ty in types {
        let Some(body) = moved.term(ctx, *ty, 0, true)? else {
            return Ok(None);
        };
        closed_types.push(lambda(ctx, &[(held_name, held_ty)], body, origin));
    }
    let Some(x_ty) = moved.term(ctx, binder.ty, 0, true)? else {
        return Ok(None);
    };
    let Some(body) = moved.term(ctx, body, 1, true)? else {
        return Ok(None);
    };
    let telescope = ctx.cx_mut().store_mut().add_telescope(&[
        Binder::new(held_name, held_ty, Written::None, false),
        Binder::new(binder.name, x_ty, binder.written, binder.implicit),
    ]);
    let function = ctx.add(Term::Lam(telescope, body), origin);
    Ok(Some(Closed {
        held_ty,
        held,
        function,
        types: closed_types,
    }))
}

/// How an atom is written where a rewrite puts it.
enum Write {
    /// As the field of the first binder of the family: `held.k`.
    Binder,
    /// As a field before field `n` in the tuple type, which binds them.
    Fields(usize),
    /// Nowhere: the term moves out of `n` binders of the family, and names
    /// none of them.
    Lower(u32),
}

/// A term of the scope moved under the binders a rewrite adds, with each
/// atom written as `write` says.
struct Rewrite<'a> {
    depth: Lvl,
    index: &'a BTreeMap<Atom, usize>,
    names: &'a [Name],
    write: Write,
}

impl Rewrite<'_> {
    /// How many binders the term moves under, or out of where negative.
    fn shift(&self) -> i64 {
        match self.write {
            Write::Binder => 1,
            Write::Fields(n) => i64::from(count(n)),
            Write::Lower(n) => -i64::from(n),
        }
    }

    /// The term of atom `k`, under `under` binders of the term moved. `None`
    /// for an atom the fields before field `n` do not hold.
    fn atom(&self, ctx: &mut Ctx, k: usize, under: u32) -> Option<TermId> {
        let origin = Origin::CHECKER;
        match self.write {
            Write::Binder => {
                let held = ctx.add(Term::Var(Ix(under)), origin);
                let name = self.names.get(k).copied().unwrap_or_else(|| ctx.no_name());
                Some(ctx.add(Term::Proj(held, count(k), name), origin))
            }
            Write::Fields(n) => {
                let back = n.checked_sub(k)?.checked_sub(1)?;
                Some(ctx.add(Term::Var(Ix(under.saturating_add(count(back)))), origin))
            }
            Write::Lower(_) => None,
        }
    }

    /// The level a variable names, where it stands under `under` binders of
    /// the term past the scope; `None` for one of those binders.
    fn level(&self, ix: Ix, under: u32) -> Option<Lvl> {
        let outer = ix.0.checked_sub(under)?;
        self.depth.0.checked_sub(outer.saturating_add(1)).map(Lvl)
    }

    /// `term` moved, standing under `under` binders of its own. Where `swap`
    /// is false nothing is replaced: the term only moves. `None` where it
    /// holds a form this does not take apart, or an atom the place cannot
    /// name.
    fn term(&self, ctx: &mut Ctx, term: TermId, under: u32, swap: bool) -> Elab<Option<TermId>> {
        let Some(node) = ctx.cx().store().term(term) else {
            return Ok(None);
        };
        let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
        let made = match node {
            Term::Var(ix) => {
                if ix.0 < under {
                    return Ok(Some(term));
                }
                if swap
                    && let Some(level) = self.level(ix, under)
                    && let Some(k) = self.index.get(&Atom::Path(Path {
                        level,
                        fields: Vec::new(),
                    }))
                {
                    return Ok(self.atom(ctx, *k, under));
                }
                let moved = i64::from(ix.0) + self.shift();
                if moved < i64::from(under) {
                    return Ok(None);
                }
                Term::Var(Ix(u32::try_from(moved).unwrap_or(u32::MAX)))
            }
            Term::Proj(base, field, name) => {
                if swap && let Some((level, fields)) = path_of(ctx, term, under, self.depth) {
                    for len in (0..=fields.len()).rev() {
                        let prefix = Path {
                            level,
                            fields: fields[..len].to_vec(),
                        };
                        if let Some(k) = self.index.get(&Atom::Path(prefix)) {
                            let Some(mut made) = self.atom(ctx, *k, under) else {
                                return Ok(None);
                            };
                            for (field, name) in &fields[len..] {
                                made = ctx.add(Term::Proj(made, *field, *name), origin);
                            }
                            return Ok(Some(made));
                        }
                    }
                }
                let Some(base) = self.term(ctx, base, under, swap)? else {
                    return Ok(None);
                };
                Term::Proj(base, field, name)
            }
            Term::App(fun, args) => {
                match ctx.cx().store().term(fun) {
                    Some(Term::Decided(_)) => {
                        // A hole taken stands for the whole application; any
                        // other reads nothing taken, and only moves.
                        if swap && let Some(k) = self.index.get(&Atom::Hole(term, under)) {
                            return Ok(self.atom(ctx, *k, under));
                        }
                        let Some(args) = self.terms(ctx, args, under, false)? else {
                            return Ok(None);
                        };
                        Term::App(fun, args)
                    }
                    Some(Term::Meta(_)) => {
                        // So for an unknown: what its solution names is not
                        // known yet, so it is taken whole or not at all.
                        if swap && let Some(k) = self.index.get(&Atom::Meta(term, under)) {
                            return Ok(self.atom(ctx, *k, under));
                        }
                        let Some(args) = self.terms(ctx, args, under, false)? else {
                            return Ok(None);
                        };
                        Term::App(fun, args)
                    }
                    _ => {
                        let Some(fun) = self.term(ctx, fun, under, swap)? else {
                            return Ok(None);
                        };
                        let Some(args) = self.terms(ctx, args, under, swap)? else {
                            return Ok(None);
                        };
                        Term::App(fun, args)
                    }
                }
            }
            Term::Global(_)
            | Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Sort(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Meta(_)
            | Term::Decided(_) => return Ok(Some(term)),
            Term::Pi(telescope, result, class) => {
                let Some((telescope, inside)) = self.telescope(ctx, telescope, under, swap)? else {
                    return Ok(None);
                };
                let Some(result) = self.term(ctx, result, inside, swap)? else {
                    return Ok(None);
                };
                Term::Pi(telescope, result, class)
            }
            Term::Lam(telescope, body) => {
                let Some((telescope, inside)) = self.telescope(ctx, telescope, under, swap)? else {
                    return Ok(None);
                };
                let Some(body) = self.term(ctx, body, inside, swap)? else {
                    return Ok(None);
                };
                Term::Lam(telescope, body)
            }
            Term::TupleTy(telescope, class) => {
                let Some((telescope, _)) = self.telescope(ctx, telescope, under, swap)? else {
                    return Ok(None);
                };
                Term::TupleTy(telescope, class)
            }
            Term::Tuple(ty, fields) => {
                let Some(ty) = self.term(ctx, ty, under, swap)? else {
                    return Ok(None);
                };
                let Some(fields) = self.terms(ctx, fields, under, swap)? else {
                    return Ok(None);
                };
                Term::Tuple(ty, fields)
            }
            Term::Array(item, length) => {
                let Some(item) = self.term(ctx, item, under, swap)? else {
                    return Ok(None);
                };
                let Some(length) = self.term(ctx, length, under, swap)? else {
                    return Ok(None);
                };
                Term::Array(item, length)
            }
            Term::List(ty, items) => {
                let Some(ty) = self.term(ctx, ty, under, swap)? else {
                    return Ok(None);
                };
                let Some(items) = self.terms(ctx, items, under, swap)? else {
                    return Ok(None);
                };
                Term::List(ty, items)
            }
            Term::Repeat(ty, item, length) => {
                let mut made = [ty, item, length];
                for part in &mut made {
                    let Some(moved) = self.term(ctx, *part, under, swap)? else {
                        return Ok(None);
                    };
                    *part = moved;
                }
                let [ty, item, length] = made;
                Term::Repeat(ty, item, length)
            }
            Term::Const(ty, value) => {
                let Some(ty) = self.term(ctx, ty, under, swap)? else {
                    return Ok(None);
                };
                let Some(value) = self.term(ctx, value, under, swap)? else {
                    return Ok(None);
                };
                Term::Const(ty, value)
            }
            Term::Form(id) => {
                let Some(form) = ctx.cx().store().form(id) else {
                    return Ok(None);
                };
                let Some(form) = self.form(ctx, form, under, swap)? else {
                    return Ok(None);
                };
                let id = ctx.cx_mut().store_mut().add_form(form);
                Term::Form(id)
            }
            Term::Let(_) | Term::Match(_) | Term::Fix(_) => return Ok(None),
        };
        Ok(Some(ctx.add(made, origin)))
    }

    /// A form of the core moved. The cell of a local stands only as the
    /// value of a binding, which this does not take apart.
    fn form(&self, ctx: &mut Ctx, form: Form, under: u32, swap: bool) -> Elab<Option<Form>> {
        let one = |ctx: &mut Ctx, term: TermId| self.term(ctx, term, under, swap);
        Ok(match form {
            Form::Cell(_) => None,
            Form::Frame(at) => one(ctx, at)?.map(Form::Frame),
            Form::Field(at, field, name) => one(ctx, at)?.map(|at| Form::Field(at, field, name)),
            Form::Cut(access) => one(ctx, access)?.map(Form::Cut),
            Form::ValueRef(value) => one(ctx, value)?.map(Form::ValueRef),
            Form::ValueFrozen(value) => one(ctx, value)?.map(Form::ValueFrozen),
            Form::End(frame, access) => match (one(ctx, frame)?, one(ctx, access)?) {
                (Some(frame), Some(access)) => Some(Form::End(frame, access)),
                _ => None,
            },
            Form::Sized(list, proof) => match (one(ctx, list)?, one(ctx, proof)?) {
                (Some(list), Some(proof)) => Some(Form::Sized(list, proof)),
                _ => None,
            },
            Form::Mend(content, parts) => {
                let Some(content) = one(ctx, content)? else {
                    return Ok(None);
                };
                self.terms(ctx, parts, under, swap)?
                    .map(|parts| Form::Mend(content, parts))
            }
            Form::Bytes(_) | Form::Frozen(_) | Form::ConstantRef(_) | Form::ConstantFrozen(_) => {
                Some(form)
            }
        })
    }

    /// Each term of a list moved.
    fn terms(
        &self,
        ctx: &mut Ctx,
        terms: Range<TermId>,
        under: u32,
        swap: bool,
    ) -> Elab<Option<Range<TermId>>> {
        let list = ctx.cx().store().terms(terms).to_vec();
        let mut made = Vec::with_capacity(list.len());
        for term in list {
            let Some(moved) = self.term(ctx, term, under, swap)? else {
                return Ok(None);
            };
            made.push(moved);
        }
        Ok(Some(ctx.cx_mut().store_mut().add_terms(&made)))
    }

    /// A telescope moved, each binder under the ones before it, with the
    /// count of binders past the scope after it.
    fn telescope(
        &self,
        ctx: &mut Ctx,
        telescope: TelescopeId,
        under: u32,
        swap: bool,
    ) -> Elab<Option<(TelescopeId, u32)>> {
        let Some(list) = ctx
            .cx()
            .store()
            .telescope(telescope)
            .map(<[Binder]>::to_vec)
        else {
            return Ok(None);
        };
        let mut made = Vec::with_capacity(list.len());
        let mut inside = under;
        for binder in list {
            let Some(ty) = self.term(ctx, binder.ty, inside, swap)? else {
                return Ok(None);
            };
            let default = match binder.default {
                Some(default) => match self.term(ctx, default, inside, swap)? {
                    Some(moved) => Some(moved),
                    None => return Ok(None),
                },
                None => None,
            };
            made.push(binder.with_ty(ty).with_default(default));
            inside = inside.saturating_add(1);
        }
        let telescope = ctx.cx_mut().store_mut().add_telescope(&made);
        Ok(Some((telescope, inside)))
    }
}

/// The variable of the scope and the fields a chain of projections takes
/// from it, where it stands under `under` binders past the scope at `depth`.
fn path_of(ctx: &Ctx, term: TermId, under: u32, depth: Lvl) -> Option<(Lvl, Vec<(u32, Name)>)> {
    let store = ctx.cx().store();
    let mut fields = Vec::new();
    let mut at = term;
    loop {
        match store.term(at)? {
            Term::Proj(base, field, name) => {
                fields.push((field, name));
                at = base;
            }
            Term::Var(ix) => {
                let outer = ix.0.checked_sub(under)?;
                let level = depth.0.checked_sub(outer.saturating_add(1))?;
                fields.reverse();
                return Some((Lvl(level), fields));
            }
            _ => return None,
        }
    }
}

/// The type of an atom, where the scope reads it. `None` where a field is
/// taken from what has none.
fn atom_type(ctx: &mut Ctx, atom: &Atom) -> Elab<Option<Value>> {
    match atom {
        Atom::Path(path) => path_type(ctx, path),
        Atom::Hole(..) => {
            let term = atom_term(ctx, atom, Origin::CHECKER)?;
            let mut locals = ctx.scope_locals();
            let (cx, levels) = ctx.core_mut();
            Ok(type_of(cx, levels, &mut locals, term).ok())
        }
        // The type of an unknown is a function type over the locals of its
        // scope, given here the values it is applied to.
        Atom::Meta(..) => {
            let term = atom_term(ctx, atom, Origin::CHECKER)?;
            let store = ctx.cx().store();
            let Some(Term::App(head, args)) = store.term(term) else {
                return Ok(None);
            };
            let Some(Term::Meta(meta)) = store.term(head) else {
                return Ok(None);
            };
            let args = store.terms(args).to_vec();
            let Some(ty) = ctx.cx().metas().ty(meta).cloned() else {
                return Ok(None);
            };
            let Value::Pi(closure, _) = ctx.force(&ty)? else {
                return Ok(None);
            };
            if ctx.cx().store().telescope_len(closure.telescope) as usize != args.len() {
                return Ok(None);
            }
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                values.push(ctx.eval(arg)?);
            }
            let env = closure.env.extend(values);
            Ok(Some(ctx.eval_in(&env, closure.body)?))
        }
    }
}

/// The type of the value a path names, where the scope reads it. `None`
/// where a field is taken from what has none.
fn path_type(ctx: &Ctx, path: &Path) -> Elab<Option<Value>> {
    let Some(mut ty) = ctx.local_at(path.level).map(|local| local.ty.clone()) else {
        return Ok(None);
    };
    let mut base = ctx
        .env()
        .at_level(path.level)
        .cloned()
        .unwrap_or_else(|| Value::var(path.level));
    for (field, name) in &path.fields {
        let Ok((_, next)) = field_type(ctx.cx(), &base, &ty, *field) else {
            return Ok(None);
        };
        ty = next;
        base = project(ctx.cx(), base, *field, *name)?;
    }
    Ok(Some(ty))
}

/// The term of an atom, standing in the scope.
fn atom_term(ctx: &mut Ctx, atom: &Atom, origin: Origin) -> Elab<TermId> {
    match atom {
        Atom::Path(path) => path_term(ctx, path, origin),
        // The application as it stands in the family, under `under` of its
        // binders, moved out of them: its arguments name the scope only.
        Atom::Hole(term, under) | Atom::Meta(term, under) => {
            let empty = BTreeMap::new();
            let moved = Rewrite {
                depth: ctx.depth(),
                index: &empty,
                names: &[],
                write: Write::Lower(*under),
            };
            match moved.term(ctx, *term, 0, false)? {
                Some(term) => Ok(term),
                None => Err(ElabError::Core(CoreError::Malformed)),
            }
        }
    }
}

/// The term of the value a path names, standing in the scope.
fn path_term(ctx: &mut Ctx, path: &Path, origin: Origin) -> Elab<TermId> {
    let mut term = crate::memory::var(ctx, path.level, origin)?;
    for (field, name) in &path.fields {
        term = ctx.add(Term::Proj(term, *field, *name), origin);
    }
    Ok(term)
}

/// `function (binders) { body }`.
fn lambda(ctx: &mut Ctx, binders: &[(Name, TermId)], body: TermId, origin: Origin) -> TermId {
    let binders: Vec<Binder> = binders
        .iter()
        .map(|(name, ty)| Binder::new(*name, *ty, Written::None, false))
        .collect();
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    ctx.add(Term::Lam(telescope, body), origin)
}

/// A position in a list as the number of a field.
fn count(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

/// What `term` names of the scope at `depth`, where it stands under `under`
/// binders of its own past the scope: each value as a variable and the
/// fields taken from it, and each decided hole applied to values of the
/// scope with what it reads (`lang.md` 2.5).
fn names(ctx: &Ctx, term: TermId, under: u32, depth: Lvl) -> Named {
    let store = ctx.cx().store();
    let signature = ctx.cx().signature();
    let mut named = Named::default();
    let mut todo = vec![(term, under)];
    while let Some((at, under)) = todo.pop() {
        let Some(node) = store.term(at) else {
            named.opaque = true;
            continue;
        };
        match node {
            Term::Var(_) | Term::Proj(..) => {
                if let Some((level, fields)) = path_of(ctx, at, under, depth) {
                    named.paths.insert(Path { level, fields });
                    continue;
                }
                if let Term::Proj(base, ..) = node {
                    todo.push((base, under));
                }
                continue;
            }
            Term::Form(id) if !matches!(store.form(id), Some(Form::Cell(_)) | None) => {}
            Term::Let(_) | Term::Match(_) | Term::Fix(_) | Term::Form(_) => {
                named.opaque = true;
            }
            Term::App(fun, args) => match store.term(fun) {
                Some(Term::Decided(_)) => {
                    let Some(read) = decided_reads(ctx.cx(), at).ok().flatten() else {
                        named.opaque = true;
                        continue;
                    };
                    let mut reads = BTreeSet::new();
                    for (arg, read) in store.terms(args).iter().zip(read) {
                        if !read {
                            continue;
                        }
                        let inner = names(ctx, *arg, under, depth);
                        reads.extend(inner.paths);
                        for (_, more) in inner.holes {
                            reads.extend(more);
                        }
                        named.opaque |= inner.opaque;
                    }
                    named
                        .holes
                        .entry(Atom::Hole(at, under))
                        .or_default()
                        .extend(reads);
                    continue;
                }
                Some(Term::Meta(_)) => {
                    // An unknown may come to name any of its arguments.
                    let mut reads = BTreeSet::new();
                    for arg in store.terms(args) {
                        let inner = names(ctx, *arg, under, depth);
                        reads.extend(inner.paths);
                        for (_, more) in inner.holes {
                            reads.extend(more);
                        }
                        named.opaque |= inner.opaque;
                    }
                    named
                        .holes
                        .entry(Atom::Meta(at, under))
                        .or_default()
                        .extend(reads);
                    continue;
                }
                _ => {}
            },
            _ => {}
        }
        let Ok(parts) = children(store, signature, node) else {
            named.opaque = true;
            continue;
        };
        for part in parts {
            todo.push((part.term, under.saturating_add(part.binders)));
        }
    }
    named
}
