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
//!
//! The scope is the locals where the checker writes a cast, or the binders
//! a proof stands under: the goal of a decided hole, whose proof is a chain
//! of `cong` over the terms of the goal (`lang.md` 3.2), or the scope of a
//! read of cells.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::check::nosize::is_fact_of;
use lus_core::check::typing::{Locals, field_type, type_of};
use lus_core::children::children;
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval, force, project};
use lus_core::ids::{GlobalId, Ix, Lvl, Name, Origin, TelescopeId, TermId};
use lus_core::level::LevelGraph;

use lus_core::library::Known;
use lus_core::objective::{Objective, objective};
use lus_core::quote::{QuoteMode, quote};
use lus_core::strict::decided_reads;
use lus_core::term::{Binder, Form, Range, Term, Written};
use lus_core::value::{Env, Value};
use lus_core::zonk::zonk;

type Core<T> = Result<T, CoreError>;

/// The scope a family stands in: the type and the value of each variable,
/// by level, and the names a closed family is written with.
pub struct Scope {
    /// How many variables are in scope.
    pub depth: Lvl,
    /// The type of each variable.
    pub types: Rc<[Value]>,
    /// What each variable stands for there, with the refinements of the
    /// `match`es around it.
    pub values: Env,
    /// The name of each variable.
    pub names: Rc<[Name]>,
    /// The scope as typing reads it, with what each defined variable is.
    pub locals: Locals,
    /// The name of the first binder of a closed family.
    pub held: Name,
    /// The name of a field that stands for no variable.
    pub blank: Name,
}

impl Scope {
    /// The scope of the binders of a telescope that stands closed, each
    /// standing for itself.
    pub fn of_telescope(cx: &Cx, telescope: TelescopeId, blank: Name) -> Core<Scope> {
        let binders = cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut values = Env::empty();
        let mut types = Vec::with_capacity(binders.len());
        for binder in &binders {
            let ty = eval(cx, &values, binder.ty)?;
            values = values.push(Value::var(Lvl(count(types.len()))));
            types.push(ty);
        }
        let names = binders.iter().map(|binder| binder.name).collect();
        Ok(Scope::of_binders(types, names, blank))
    }

    /// The scope of the binders of a typing scope, as they stand there, with
    /// no names.
    pub fn of_locals(locals: &Locals, blank: Name) -> Scope {
        let depth = locals.depth();
        let types: Vec<Value> = (0..depth.0)
            .filter_map(|level| locals.ty(Lvl(level)).cloned())
            .collect();
        let names = vec![blank; types.len()];
        Scope {
            depth,
            types: types.into(),
            values: locals.env().clone(),
            names: names.into(),
            locals: locals.clone(),
            held: blank,
            blank,
        }
    }

    /// The scope of binders of these types and names, each standing for
    /// itself.
    pub fn of_binders(types: Vec<Value>, names: Vec<Name>, blank: Name) -> Scope {
        let mut locals = Locals::new();
        for ty in &types {
            locals.push_bound(ty.clone());
        }
        Scope {
            depth: Lvl(count(types.len())),
            types: types.into(),
            values: locals.env().clone(),
            names: names.into(),
            locals,
            held: blank,
            blank,
        }
    }
}

/// What a closing works with: the core, its levels, and the scope.
struct Run<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    scope: &'a Scope,
}

impl Run<'_> {
    fn add(&mut self, term: Term, origin: Origin) -> TermId {
        self.cx.store_mut().add(term, origin)
    }

    fn quote(&mut self, value: &Value) -> Core<TermId> {
        quote(self.cx, self.scope.depth, value, QuoteMode::Folded)
    }

    fn ty(&self, level: Lvl) -> Option<Value> {
        self.scope.types.get(level.0 as usize).cloned()
    }

    fn value(&self, level: Lvl) -> Value {
        self.scope
            .values
            .at_level(level)
            .cloned()
            .unwrap_or_else(|| Value::var(level))
    }
}

/// `cast(T, from, to, family, value, eq)` of the prelude, as `cast_with`
/// over the family closed where it names a value the rule keeps out. A
/// proof among the arguments has the calls of its chain closed too.
pub fn cast(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &Scope,
    cast: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> Result<TermId, CoreError> {
    let mut run = Run { cx, levels, scope };
    let mut chained = args;
    for arg in &mut chained {
        *arg = chain(&mut run, *arg)?;
    }
    cast_in(&mut run, cast, chained, origin)
}

/// `cong(A, B, f, a, b, eq)` of the prelude, as `cong_with` over the
/// function closed where it names a value the rule keeps out. A proof among
/// the arguments has the calls of its chain closed too.
pub fn cong(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &Scope,
    cong: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> Result<TermId, CoreError> {
    let mut run = Run { cx, levels, scope };
    let mut chained = args;
    for arg in &mut chained {
        *arg = chain(&mut run, *arg)?;
    }
    cong_in(&mut run, cong, chained, origin)
}

/// A proof that stands in `scope`, with each `cong` and each `cast` of its
/// chain closed where its function names a value the rule keeps out. What
/// stands under a binder of the proof is left as it is.
pub fn closed_proof(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    scope: &Scope,
    proof: TermId,
) -> Result<TermId, CoreError> {
    let mut run = Run { cx, levels, scope };
    chain(&mut run, proof)
}

/// The proof with the calls of its chain closed.
fn chain(run: &mut Run<'_>, proof: TermId) -> Core<TermId> {
    let Some(Term::App(fun, args)) = run.cx.store().term(proof) else {
        return Ok(proof);
    };
    let origin = run.cx.store().origin(proof).unwrap_or(Origin::CHECKER);
    let list = run.cx.store().terms(args).to_vec();
    let mut made = Vec::with_capacity(list.len());
    for arg in &list {
        made.push(chain(run, *arg)?);
    }
    let builtins = *run.cx.signature().builtins();
    let head = run.cx.store().term(fun);
    if let (Some(Term::Global(id)), Ok(six)) = (head, <[TermId; 6]>::try_from(made.as_slice())) {
        if Some(id) == builtins.global(Known::PreludeCong) {
            return cong_in(run, id, six, origin);
        }
        if Some(id) == builtins.global(Known::PreludeCast) {
            return cast_in(run, id, six, origin);
        }
    }
    if made == list {
        return Ok(proof);
    }
    let range = run.cx.store_mut().add_terms(&made);
    Ok(run.add(Term::App(fun, range), origin))
}

fn cast_in(
    run: &mut Run<'_>,
    cast: GlobalId,
    [ty, from, to, family, value, eq]: [TermId; 6],
    origin: Origin,
) -> Core<TermId> {
    let with = run.cx.signature().builtins().global(Known::PreludeCastWith);
    if let Some(with) = with
        && let Some(closed) = close(run, family, &[ty], origin)?
        && let [ty] = closed.types.as_slice()
        && still_typed(run, family, closed.function)?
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
        return Ok(call(run, with, &args, origin));
    }
    Ok(call(run, cast, &[ty, from, to, family, value, eq], origin))
}

fn cong_in(
    run: &mut Run<'_>,
    cong: GlobalId,
    [from, into, function, a, b, eq]: [TermId; 6],
    origin: Origin,
) -> Core<TermId> {
    let with = run.cx.signature().builtins().global(Known::PreludeCongWith);
    if let Some(with) = with
        && let Some(closed) = close(run, function, &[from, into], origin)?
        && let [from, into] = closed.types.as_slice()
        && still_typed(run, function, closed.function)?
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
        return Ok(call(run, with, &args, origin));
    }
    Ok(call(run, cong, &[from, into, function, a, b, eq], origin))
}

/// Whether the closed function is typed wherever the function it closes
/// was. A value of the scope can be another by conversion only there, by
/// what a `match` around it refined or a binding defined: the closed function
/// takes one of the two and names the other, and the two are no longer one.
/// It is then left as it was. The two bodies have their calls in one order,
/// since a rewrite replaces only what no call is read in, so each argument
/// of the one is read against the same argument of the other.
fn still_typed(run: &mut Run<'_>, function: TermId, closed: TermId) -> Core<bool> {
    let before = applications_typed(run, function)?;
    let after = applications_typed(run, closed)?;
    if before.len() != after.len() {
        return Ok(false);
    }
    Ok(before.iter().zip(&after).all(|(was, is)| *is || !*was))
}

/// For each argument of a call in the body of `function`, in order, whether
/// it has the type its parameter asks, by conversion, or typing does not
/// read it.
fn applications_typed(run: &mut Run<'_>, function: TermId) -> Core<Vec<bool>> {
    let mut verdicts = Vec::new();
    let Some(Term::Lam(telescope, body)) = run.cx.store().term(function) else {
        return Ok(verdicts);
    };
    let mut locals = run.scope.locals.clone();
    let binders = run
        .cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    for binder in binders {
        let ty = eval(run.cx, locals.env(), binder.ty)?;
        locals.push_bound(ty);
    }
    calls_typed(run, &mut locals, body, &mut verdicts)?;
    Ok(verdicts)
}

fn calls_typed(
    run: &mut Run<'_>,
    locals: &mut Locals,
    term: TermId,
    verdicts: &mut Vec<bool>,
) -> Core<()> {
    let Some(node) = run.cx.store().term(term) else {
        return Ok(());
    };
    match node {
        Term::App(fun, args) => {
            // A decided hole or an unknown is applied to the scope as it
            // stands: the rewrite moves its arguments as they are.
            if matches!(
                run.cx.store().term(fun),
                Some(Term::Decided(_) | Term::Meta(_))
            ) {
                return Ok(());
            }
            let args = run.cx.store().terms(args).to_vec();
            for arg in &args {
                calls_typed(run, locals, *arg, verdicts)?;
            }
            let Ok(callee) = type_of(run.cx, run.levels, locals, fun) else {
                return Ok(());
            };
            let Value::Pi(closure, _) = force(run.cx, callee)? else {
                return Ok(());
            };
            let binders = run
                .cx
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            let mut env = closure.env.clone();
            for (binder, arg) in binders.iter().zip(&args) {
                let expected = eval(run.cx, &env, binder.ty)?;
                let typed = match type_of(run.cx, run.levels, locals, *arg) {
                    Ok(found) => {
                        let depth = locals.depth();
                        converts(run, depth, &found, &expected)?
                    }
                    Err(_) => true,
                };
                verdicts.push(typed);
                env = env.push(eval(run.cx, locals.env(), *arg)?);
            }
            Ok(())
        }
        Term::Proj(base, ..) => calls_typed(run, locals, base, verdicts),
        Term::Tuple(_, fields) => {
            let fields = run.cx.store().terms(fields).to_vec();
            for field in fields {
                calls_typed(run, locals, field, verdicts)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// A call of a global.
fn call(run: &mut Run<'_>, global: GlobalId, args: &[TermId], origin: Origin) -> TermId {
    let head = run.add(Term::Global(global), origin);
    let range = run.cx.store_mut().add_terms(args);
    run.add(Term::App(head, range), origin)
}

/// A function closed over the values of the scope it named.
struct Closed {
    /// The tuple type of the values, each field typed by the ones before.
    held_ty: TermId,
    /// The tuple of the values, as they stand in the scope.
    held: TermId,
    /// `function (held, x) { .. }`, which names nothing the rule keeps out.
    function: TermId,
    /// Each type asked, as `function (held) { .. }`.
    types: Vec<TermId>,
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
fn close(
    run: &mut Run<'_>,
    lambda: TermId,
    types: &[TermId],
    origin: Origin,
) -> Core<Option<Closed>> {
    // What the checker solved is read as solved: an unknown stands applied to
    // every variable of the scope, and names none of them once it is known.
    let depth = run.scope.depth;
    let lambda = zonk(run.cx, depth, lambda)?;
    let mut solved = Vec::with_capacity(types.len());
    for ty in types {
        solved.push(zonk(run.cx, depth, *ty)?);
    }
    let types = solved.as_slice();
    let Some(Term::Lam(telescope, body)) = run.cx.store().term(lambda) else {
        return Ok(None);
    };
    let binder = match run.cx.store().telescope(telescope) {
        Some([one]) => *one,
        _ => return Ok(None),
    };
    let mut named = names(run.cx, binder.ty, 0, depth);
    named.merge(names(run.cx, body, 1, depth));
    for ty in types {
        named.merge(names(run.cx, *ty, 0, depth));
    }
    let mut rule = Rule::new(run)?;
    let Some(taken) = atoms(run, &mut rule, named)? else {
        return Ok(None);
    };
    if taken.atoms.is_empty() {
        return Ok(None);
    }
    build(run, &taken, (&binder, body), types, origin)
}

/// What the tuple takes, in an order where the type of each names only the
/// ones before it: every value the family names through a variable the rule
/// keeps out; every other value it names whose type names one taken; every
/// decided hole that reads one taken; and what the types of those name
/// through a variable the rule keeps out. `None` where the family holds what
/// cannot be taken apart, and one of those is needed.
fn atoms(run: &mut Run<'_>, rule: &mut Rule, mut named: Named) -> Core<Option<Taken>> {
    let depth = run.scope.depth;
    let mut taken: BTreeSet<Atom> = BTreeSet::new();
    // The values each taken one's type names, and the type of each value.
    let mut deps: BTreeMap<Atom, Named> = BTreeMap::new();
    let mut types: BTreeMap<Path, Option<Named>> = BTreeMap::new();
    let mut hole_types: BTreeMap<Atom, Option<Named>> = BTreeMap::new();
    let mut quoted: BTreeMap<Atom, TermId> = BTreeMap::new();
    loop {
        let mut more: Vec<Atom> = Vec::new();
        for path in &named.paths {
            if covered(&taken, path) {
                continue;
            }
            let names_taken = match rule.keeps_out(run, path.level)? {
                true => true,
                false => {
                    // What the type names, and what the value the scope
                    // knows for the path names: a value read off a taken
                    // one is that one by conversion, and is no longer so
                    // where the tuple stands for it.
                    if !types.contains_key(path) {
                        let found = match path_type(run, path)? {
                            Some(ty) => {
                                let term = run.quote(&ty)?;
                                let mut found = names(run.cx, term, 0, depth);
                                let value = path_value(run, path)?;
                                let term = run.quote(&value)?;
                                let mut of_value = names(run.cx, term, 0, depth);
                                of_value.paths.remove(path);
                                found.merge(of_value);
                                Some(found)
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
                if inside || rule.keeps_out(run, path.level)? {
                    reads_taken = true;
                }
            }
            // One whose type names a value taken is taken too: its type is
            // read where it stands, and there the value is the tuple's.
            if !reads_taken && !taken.is_empty() {
                if !hole_types.contains_key(atom) {
                    let found = match atom_type(run, atom)? {
                        Some(ty) => {
                            let term = run.quote(&ty)?;
                            Some(names(run.cx, term, 0, depth))
                        }
                        None => None,
                    };
                    hole_types.insert(atom.clone(), found);
                }
                reads_taken = match hole_types.get(atom) {
                    Some(Some(of)) => names_any(of, &taken),
                    _ => true,
                };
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
            let Some(ty) = atom_type(run, &atom)? else {
                return Ok(None);
            };
            let term = run.quote(&ty)?;
            quoted.insert(atom.clone(), term);
            let of = names(run.cx, term, 0, depth);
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
    // A value the family names that the scope knows to be one taken, by a
    // `match` around it or a binding, is written as that one: taken apart,
    // the two would be two values in the family.
    let mut aliases = Vec::new();
    let mut kept: Vec<Path> = Vec::new();
    let paths: Vec<Path> = taken
        .iter()
        .filter_map(|atom| match atom {
            Atom::Path(path) => Some(path.clone()),
            Atom::Hole(..) | Atom::Meta(..) => None,
        })
        .collect();
    for path in paths {
        let value = path_value(run, &path)?;
        let mut same = None;
        for other in &kept {
            let known = path_value(run, other)?;
            if converts(run, depth, &value, &known)? {
                same = Some(other.clone());
                break;
            }
        }
        match same {
            Some(other) => {
                taken.remove(&Atom::Path(path.clone()));
                aliases.push((path, other));
            }
            None => kept.push(path),
        }
    }
    for path in &named.paths {
        if covered(&taken, path) || rule.keeps_out(run, path.level)? {
            continue;
        }
        let value = path_value(run, path)?;
        for atom in &taken {
            let Atom::Path(other) = atom else {
                continue;
            };
            let known = path_value(run, other)?;
            if converts(run, depth, &value, &known)? {
                aliases.push((path.clone(), other.clone()));
                break;
            }
        }
    }
    Ok(ordered(&taken, &deps).map(|atoms| Taken {
        atoms,
        quoted,
        aliases,
    }))
}

/// The atoms of a family in their order, with the type of each as a term of
/// the scope. A decided hole in that type is named by its place there, so
/// the type is quoted once.
struct Taken {
    atoms: Vec<Atom>,
    quoted: BTreeMap<Atom, TermId>,
    /// Each value written as a taken one it is by conversion.
    aliases: Vec<(Path, Path)>,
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

/// The rule of 2.5 in the scope: which variables no lambda names, asked
/// once for each.
struct Rule {
    /// The type of each fact `Objective(P)` in scope.
    known: Vec<Value>,
    asked: BTreeMap<Lvl, bool>,
}

impl Rule {
    fn new(run: &Run<'_>) -> Core<Rule> {
        let former = run
            .cx
            .signature()
            .builtins()
            .global(Known::PreludeObjective);
        let mut known = Vec::new();
        for ty in run.scope.types.iter() {
            if is_fact_of(run.cx, former, ty, 0)? {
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
    fn keeps_out(&mut self, run: &mut Run<'_>, level: Lvl) -> Core<bool> {
        if let Some(answer) = self.asked.get(&level) {
            return Ok(*answer);
        }
        let answer = match run.ty(level) {
            Some(ty) => {
                let locals = lus_core::class::Locals::Types(&run.scope.types);
                // A walk cut short at its depth decides nothing: `Filled` of a
                // value at an array type unfolds over a list it never reaches
                // the end of.
                match objective(run.cx, run.levels, locals, &ty, &self.known) {
                    Ok(found) => !matches!(found, Objective::Yes),
                    Err(CoreError::TooDeep) => true,
                    Err(other) => return Err(other),
                }
            }
            None => true,
        };
        self.asked.insert(level, answer);
        Ok(answer)
    }
}

/// The tuple type, the tuple, the function and the types.
fn build(
    run: &mut Run<'_>,
    Taken {
        atoms,
        quoted,
        aliases,
    }: &Taken,
    (binder, body): (&Binder, TermId),
    types: &[TermId],
    origin: Origin,
) -> Core<Option<Closed>> {
    let depth = run.scope.depth;
    let mut index: BTreeMap<Atom, usize> = atoms
        .iter()
        .enumerate()
        .map(|(at, atom)| (atom.clone(), at))
        .collect();
    for (alias, path) in aliases {
        if let Some(k) = index.get(&Atom::Path(path.clone())).copied() {
            index.insert(Atom::Path(alias.clone()), k);
        }
    }
    let mut names = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let name = match atom {
            Atom::Path(path) => match path.fields.last() {
                Some((_, name)) => *name,
                None => match run.scope.names.get(path.level.0 as usize) {
                    Some(name) => *name,
                    None => return Ok(None),
                },
            },
            Atom::Hole(..) | Atom::Meta(..) => run.scope.blank,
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
        let Some(term) = moved.term(run, written, 0, true)? else {
            return Ok(None);
        };
        let name = names.get(at).copied().unwrap_or(run.scope.blank);
        fields.push(Binder::new(name, term, Written::None, false));
        parts.push(atom_term(run, atom, origin)?);
    }
    let fields = run.cx.store_mut().add_telescope(&fields);
    let held_ty = run.add(Term::TupleTy(fields, None), origin);
    let range = run.cx.store_mut().add_terms(&parts);
    let held = run.add(Term::Tuple(held_ty, range), origin);
    let held_name = run.scope.held;
    let moved = Rewrite {
        depth,
        index: &index,
        names: &names,
        write: Write::Binder,
    };
    let mut closed_types = Vec::with_capacity(types.len());
    for ty in types {
        let Some(body) = moved.term(run, *ty, 0, true)? else {
            return Ok(None);
        };
        closed_types.push(lambda(run, &[(held_name, held_ty)], body, origin));
    }
    let Some(x_ty) = moved.term(run, binder.ty, 0, true)? else {
        return Ok(None);
    };
    let Some(body) = moved.term(run, body, 1, true)? else {
        return Ok(None);
    };
    let telescope = run.cx.store_mut().add_telescope(&[
        Binder::new(held_name, held_ty, Written::None, false),
        Binder::new(binder.name, x_ty, binder.written, binder.implicit),
    ]);
    let function = run.add(Term::Lam(telescope, body), origin);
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
    fn atom(&self, run: &mut Run<'_>, k: usize, under: u32) -> Option<TermId> {
        let origin = Origin::CHECKER;
        match self.write {
            Write::Binder => {
                let held = run.add(Term::Var(Ix(under)), origin);
                let name = self.names.get(k).copied().unwrap_or(run.scope.blank);
                Some(run.add(Term::Proj(held, count(k), name), origin))
            }
            Write::Fields(n) => {
                let back = n.checked_sub(k)?.checked_sub(1)?;
                Some(run.add(Term::Var(Ix(under.saturating_add(count(back)))), origin))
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
    fn term(
        &self,
        run: &mut Run<'_>,
        term: TermId,
        under: u32,
        swap: bool,
    ) -> Core<Option<TermId>> {
        let Some(node) = run.cx.store().term(term) else {
            return Ok(None);
        };
        let origin = run.cx.store().origin(term).unwrap_or(Origin::CHECKER);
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
                    return Ok(self.atom(run, *k, under));
                }
                let moved = i64::from(ix.0) + self.shift();
                if moved < i64::from(under) {
                    return Ok(None);
                }
                Term::Var(Ix(u32::try_from(moved).unwrap_or(u32::MAX)))
            }
            Term::Proj(base, field, name) => {
                if swap && let Some((level, fields)) = path_of(run.cx, term, under, self.depth) {
                    for len in (0..=fields.len()).rev() {
                        let prefix = Path {
                            level,
                            fields: fields[..len].to_vec(),
                        };
                        if let Some(k) = self.index.get(&Atom::Path(prefix)) {
                            let Some(mut made) = self.atom(run, *k, under) else {
                                return Ok(None);
                            };
                            for (field, name) in &fields[len..] {
                                made = run.add(Term::Proj(made, *field, *name), origin);
                            }
                            return Ok(Some(made));
                        }
                    }
                }
                let Some(base) = self.term(run, base, under, swap)? else {
                    return Ok(None);
                };
                Term::Proj(base, field, name)
            }
            Term::App(fun, args) => {
                match run.cx.store().term(fun) {
                    Some(Term::Decided(_)) => {
                        // A hole taken stands for the whole application; any
                        // other reads nothing taken, and only moves.
                        if swap && let Some(k) = self.index.get(&Atom::Hole(term, under)) {
                            return Ok(self.atom(run, *k, under));
                        }
                        let Some(args) = self.terms(run, args, under, false)? else {
                            return Ok(None);
                        };
                        Term::App(fun, args)
                    }
                    Some(Term::Meta(_)) => {
                        // So for an unknown: what its solution names is not
                        // known yet, so it is taken whole or not at all.
                        if swap && let Some(k) = self.index.get(&Atom::Meta(term, under)) {
                            return Ok(self.atom(run, *k, under));
                        }
                        let Some(args) = self.terms(run, args, under, false)? else {
                            return Ok(None);
                        };
                        Term::App(fun, args)
                    }
                    _ => {
                        let Some(fun) = self.term(run, fun, under, swap)? else {
                            return Ok(None);
                        };
                        let Some(args) = self.terms(run, args, under, swap)? else {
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
                let Some((telescope, inside)) = self.telescope(run, telescope, under, swap)? else {
                    return Ok(None);
                };
                let Some(result) = self.term(run, result, inside, swap)? else {
                    return Ok(None);
                };
                Term::Pi(telescope, result, class)
            }
            Term::Lam(telescope, body) => {
                let Some((telescope, inside)) = self.telescope(run, telescope, under, swap)? else {
                    return Ok(None);
                };
                let Some(body) = self.term(run, body, inside, swap)? else {
                    return Ok(None);
                };
                Term::Lam(telescope, body)
            }
            Term::TupleTy(telescope, class) => {
                let Some((telescope, _)) = self.telescope(run, telescope, under, swap)? else {
                    return Ok(None);
                };
                Term::TupleTy(telescope, class)
            }
            Term::Tuple(ty, fields) => {
                let Some(ty) = self.term(run, ty, under, swap)? else {
                    return Ok(None);
                };
                let Some(fields) = self.terms(run, fields, under, swap)? else {
                    return Ok(None);
                };
                Term::Tuple(ty, fields)
            }
            Term::Array(item, length) => {
                let Some(item) = self.term(run, item, under, swap)? else {
                    return Ok(None);
                };
                let Some(length) = self.term(run, length, under, swap)? else {
                    return Ok(None);
                };
                Term::Array(item, length)
            }
            Term::List(ty, items) => {
                let Some(ty) = self.term(run, ty, under, swap)? else {
                    return Ok(None);
                };
                let Some(items) = self.terms(run, items, under, swap)? else {
                    return Ok(None);
                };
                Term::List(ty, items)
            }
            Term::Repeat(ty, item, length) => {
                let mut made = [ty, item, length];
                for part in &mut made {
                    let Some(moved) = self.term(run, *part, under, swap)? else {
                        return Ok(None);
                    };
                    *part = moved;
                }
                let [ty, item, length] = made;
                Term::Repeat(ty, item, length)
            }
            Term::Const(ty, value) => {
                let Some(ty) = self.term(run, ty, under, swap)? else {
                    return Ok(None);
                };
                let Some(value) = self.term(run, value, under, swap)? else {
                    return Ok(None);
                };
                Term::Const(ty, value)
            }
            Term::Form(id) => {
                let Some(form) = run.cx.store().form(id) else {
                    return Ok(None);
                };
                let Some(form) = self.form(run, form, under, swap)? else {
                    return Ok(None);
                };
                let id = run.cx.store_mut().add_form(form);
                Term::Form(id)
            }
            Term::Let(_) | Term::Match(_) | Term::Fix(_) => return Ok(None),
        };
        Ok(Some(run.add(made, origin)))
    }

    /// A form of the core moved. The cell of a local stands only as the
    /// value of a binding, which this does not take apart.
    fn form(&self, run: &mut Run<'_>, form: Form, under: u32, swap: bool) -> Core<Option<Form>> {
        let one = |run: &mut Run<'_>, term: TermId| self.term(run, term, under, swap);
        Ok(match form {
            Form::Cell(_) => None,
            Form::Frame(at) => one(run, at)?.map(Form::Frame),
            Form::Field(at, field, name) => one(run, at)?.map(|at| Form::Field(at, field, name)),
            Form::Cut(access) => one(run, access)?.map(Form::Cut),
            Form::ValueRef(ty, value) => match (one(run, ty)?, one(run, value)?) {
                (Some(ty), Some(value)) => Some(Form::ValueRef(ty, value)),
                _ => None,
            },
            Form::ValueFrozen(ty, value) => match (one(run, ty)?, one(run, value)?) {
                (Some(ty), Some(value)) => Some(Form::ValueFrozen(ty, value)),
                _ => None,
            },
            Form::End(frame, access) => match (one(run, frame)?, one(run, access)?) {
                (Some(frame), Some(access)) => Some(Form::End(frame, access)),
                _ => None,
            },
            Form::Sized(list, proof) => match (one(run, list)?, one(run, proof)?) {
                (Some(list), Some(proof)) => Some(Form::Sized(list, proof)),
                _ => None,
            },
            Form::Mend(content, parts) => {
                let Some(content) = one(run, content)? else {
                    return Ok(None);
                };
                self.terms(run, parts, under, swap)?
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
        run: &mut Run<'_>,
        terms: Range<TermId>,
        under: u32,
        swap: bool,
    ) -> Core<Option<Range<TermId>>> {
        let list = run.cx.store().terms(terms).to_vec();
        let mut made = Vec::with_capacity(list.len());
        for term in list {
            let Some(moved) = self.term(run, term, under, swap)? else {
                return Ok(None);
            };
            made.push(moved);
        }
        Ok(Some(run.cx.store_mut().add_terms(&made)))
    }

    /// A telescope moved, each binder under the ones before it, with the
    /// count of binders past the scope after it.
    fn telescope(
        &self,
        run: &mut Run<'_>,
        telescope: TelescopeId,
        under: u32,
        swap: bool,
    ) -> Core<Option<(TelescopeId, u32)>> {
        let Some(list) = run.cx.store().telescope(telescope).map(<[Binder]>::to_vec) else {
            return Ok(None);
        };
        let mut made = Vec::with_capacity(list.len());
        let mut inside = under;
        for binder in list {
            let Some(ty) = self.term(run, binder.ty, inside, swap)? else {
                return Ok(None);
            };
            let default = match binder.default {
                Some(default) => match self.term(run, default, inside, swap)? {
                    Some(moved) => Some(moved),
                    None => return Ok(None),
                },
                None => None,
            };
            made.push(binder.with_ty(ty).with_default(default));
            inside = inside.saturating_add(1);
        }
        let telescope = run.cx.store_mut().add_telescope(&made);
        Ok(Some((telescope, inside)))
    }
}

/// The variable of the scope and the fields a chain of projections takes
/// from it, where it stands under `under` binders past the scope at `depth`.
fn path_of(cx: &Cx, term: TermId, under: u32, depth: Lvl) -> Option<(Lvl, Vec<(u32, Name)>)> {
    let store = cx.store();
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
fn atom_type(run: &mut Run<'_>, atom: &Atom) -> Core<Option<Value>> {
    match atom {
        Atom::Path(path) => path_type(run, path),
        Atom::Hole(..) => {
            let term = atom_term(run, atom, Origin::CHECKER)?;
            let mut locals = Locals::new();
            for ty in run.scope.types.iter() {
                locals.push_bound(ty.clone());
            }
            Ok(type_of(run.cx, run.levels, &mut locals, term).ok())
        }
        // The type of an unknown is a function type over the locals of its
        // scope, given here the values it is applied to.
        Atom::Meta(..) => {
            let term = atom_term(run, atom, Origin::CHECKER)?;
            let store = run.cx.store();
            let Some(Term::App(head, args)) = store.term(term) else {
                return Ok(None);
            };
            let Some(Term::Meta(meta)) = store.term(head) else {
                return Ok(None);
            };
            let args = store.terms(args).to_vec();
            let Some(ty) = run.cx.metas().ty(meta).cloned() else {
                return Ok(None);
            };
            let Value::Pi(closure, _) = force(run.cx, ty)? else {
                return Ok(None);
            };
            if run.cx.store().telescope_len(closure.telescope) as usize != args.len() {
                return Ok(None);
            }
            let mut values = Vec::with_capacity(args.len());
            for arg in args {
                values.push(eval(run.cx, &run.scope.values, arg)?);
            }
            let env = closure.env.extend(values);
            Ok(Some(eval(run.cx, &env, closure.body)?))
        }
    }
}

/// The type of the value a path names, where the scope reads it. `None`
/// where a field is taken from what has none.
fn path_type(run: &Run<'_>, path: &Path) -> Core<Option<Value>> {
    let Some(mut ty) = run.ty(path.level) else {
        return Ok(None);
    };
    let mut base = run.value(path.level);
    for (field, name) in &path.fields {
        let Ok((_, next)) = field_type(run.cx, &base, &ty, *field) else {
            return Ok(None);
        };
        ty = next;
        base = project(run.cx, base, *field, *name)?;
    }
    Ok(Some(ty))
}

/// Whether two values of the scope are one by conversion there.
fn converts(run: &mut Run<'_>, depth: Lvl, left: &Value, right: &Value) -> Core<bool> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    match convert(run.cx, run.levels, at, left, right, &mut NoSolving) {
        Ok(answer) => Ok(answer.is_equal()),
        Err(CoreError::TooDeep) => Err(CoreError::TooDeep),
        Err(_) => Ok(false),
    }
}

/// The value the scope knows for a path.
fn path_value(run: &Run<'_>, path: &Path) -> Core<Value> {
    let mut value = force(run.cx, run.value(path.level))?;
    for (field, name) in &path.fields {
        value = force(run.cx, project(run.cx, value, *field, *name)?)?;
    }
    Ok(value)
}

/// The term of an atom, standing in the scope.
fn atom_term(run: &mut Run<'_>, atom: &Atom, origin: Origin) -> Core<TermId> {
    match atom {
        Atom::Path(path) => {
            let ix = path
                .level
                .to_index(run.scope.depth)
                .ok_or(CoreError::BadId)?;
            let mut term = run.add(Term::Var(ix), origin);
            for (field, name) in &path.fields {
                term = run.add(Term::Proj(term, *field, *name), origin);
            }
            Ok(term)
        }
        // The application as it stands in the family, under `under` of its
        // binders, moved out of them: its arguments name the scope only.
        Atom::Hole(term, under) | Atom::Meta(term, under) => {
            let empty = BTreeMap::new();
            let moved = Rewrite {
                depth: run.scope.depth,
                index: &empty,
                names: &[],
                write: Write::Lower(*under),
            };
            moved
                .term(run, *term, 0, false)?
                .ok_or(CoreError::Malformed)
        }
    }
}

/// `function (binders) { body }`.
fn lambda(run: &mut Run<'_>, binders: &[(Name, TermId)], body: TermId, origin: Origin) -> TermId {
    let binders: Vec<Binder> = binders
        .iter()
        .map(|(name, ty)| Binder::new(*name, *ty, Written::None, false))
        .collect();
    let telescope = run.cx.store_mut().add_telescope(&binders);
    run.add(Term::Lam(telescope, body), origin)
}

/// A position in a list as the number of a field.
fn count(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

/// What `term` names of the scope at `depth`, where it stands under `under`
/// binders of its own past the scope: each value as a variable and the
/// fields taken from it, and each decided hole applied to values of the
/// scope with what it reads (`lang.md` 2.5).
fn names(cx: &Cx, term: TermId, under: u32, depth: Lvl) -> Named {
    let store = cx.store();
    let signature = cx.signature();
    let mut named = Named::default();
    let mut todo = vec![(term, under)];
    while let Some((at, under)) = todo.pop() {
        let Some(node) = store.term(at) else {
            named.opaque = true;
            continue;
        };
        match node {
            Term::Var(_) | Term::Proj(..) => {
                if let Some((level, fields)) = path_of(cx, at, under, depth) {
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
                    let Some(read) = decided_reads(cx, at).ok().flatten() else {
                        named.opaque = true;
                        continue;
                    };
                    let mut reads = BTreeSet::new();
                    for (arg, read) in store.terms(args).iter().zip(read) {
                        if !read {
                            continue;
                        }
                        let inner = names(cx, *arg, under, depth);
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
                        let inner = names(cx, *arg, under, depth);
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
