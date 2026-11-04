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

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::check::nosize::is_fact_of;
use lus_core::check::typing::{Locals, field_type, type_of};
use lus_core::children::{Child, children, map_children};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval, force, project};
use lus_core::ids::{GlobalId, Ix, Lvl, Name, Origin, TelescopeId, TermId};
use lus_core::level::LevelGraph;
use lus_core::region::Region;

use lus_core::library::Known;
use lus_core::objective::{Objective, objective};
use lus_core::quote::{QuoteMode, quote};
use lus_core::strict::decided_reads;
use lus_core::term::{Binder, Form, Term, Written};
use lus_core::value::{Env, Value};
use lus_core::zonk::zonk;

type Core<T> = Result<T, CoreError>;

/// The scope a family stands in: the type and the value of each variable,
/// by level, and the names a closed family is written with.
pub struct Scope<'r> {
    /// How many variables are in scope.
    pub depth: Lvl,
    /// The type of each variable.
    pub types: Rc<[Value<'r>]>,
    /// What each variable stands for there, with the refinements of the
    /// `match`es around it.
    pub values: Env<'r>,
    /// The name of each variable.
    pub names: Rc<[Name]>,
    /// The scope as typing reads it, with what each defined variable is.
    pub locals: Locals<'r>,
    /// The name of the first binder of a closed family.
    pub held: Name,
    /// The name of a field that stands for no variable.
    pub blank: Name,
    /// What the rule of 2.5 said of the variables of the scope, for every
    /// family closed in it.
    pub rule: KeptRule<'r>,
}

/// What the rule of 2.5 said of the variables of a scope: the facts
/// `Objective` among their types, and which of them no lambda names. Both
/// read the types of the scope alone, which do not change, so one reading
/// serves every family closed in the scope.
#[derive(Default)]
pub struct KeptRule<'r>(RefCell<Option<Rule<'r>>>);

impl<'r> Scope<'r> {
    /// The scope of the binders of a telescope that stands closed, each
    /// standing for itself.
    pub fn of_telescope(cx: &Cx<'r>, telescope: TelescopeId, blank: Name) -> Core<Scope<'r>> {
        let binders = cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut values = Env::empty();
        let mut types = Vec::with_capacity(binders.len());
        for binder in &binders {
            let ty = eval(cx, &values, binder.ty)?;
            values = values.push(cx.region(), Value::var(Lvl(count(types.len()))));
            types.push(ty);
        }
        let names = binders.iter().map(|binder| binder.name).collect();
        Ok(Scope::of_binders(cx.region(), types, names, blank))
    }

    /// The scope of the binders of a typing scope, as they stand there, with
    /// no names.
    pub fn of_locals(locals: &Locals<'r>, blank: Name) -> Scope<'r> {
        let depth = locals.depth();
        let types: Vec<Value> = (0..depth.0)
            .filter_map(|level| locals.ty(Lvl(level)).cloned())
            .collect();
        let names = vec![blank; types.len()];
        Scope {
            depth,
            types: types.into(),
            values: *locals.env(),
            names: names.into(),
            locals: locals.clone(),
            held: blank,
            blank,
            rule: KeptRule::default(),
        }
    }

    /// The scope of binders of these types and names, each standing for
    /// itself.
    pub fn of_binders(
        region: &'r Region,
        types: Vec<Value<'r>>,
        names: Vec<Name>,
        blank: Name,
    ) -> Scope<'r> {
        let mut locals = Locals::new(region);
        for ty in &types {
            locals.push_bound(*ty);
        }
        Scope {
            depth: Lvl(count(types.len())),
            types: types.into(),
            values: *locals.env(),
            names: names.into(),
            locals,
            held: blank,
            blank,
            rule: KeptRule::default(),
        }
    }
}

/// What a closing works with: the core, its levels, and the scope.
struct Run<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    scope: &'a Scope<'r>,
}

impl<'r> Run<'_, 'r> {
    fn add(&mut self, term: Term, origin: Origin) -> TermId {
        self.cx.store_mut().add(term, origin)
    }

    fn quote(&mut self, value: &Value<'r>) -> Core<TermId> {
        quote(self.cx, self.scope.depth, value, QuoteMode::Folded)
    }

    fn ty(&self, level: Lvl) -> Option<Value<'r>> {
        self.scope.types.get(level.0 as usize).cloned()
    }

    fn value(&self, level: Lvl) -> Value<'r> {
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
pub fn cast<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &Scope<'r>,
    cast: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> Result<TermId, CoreError> {
    let mut run = Run { cx, levels, scope };
    let mut chained = args;
    for arg in &mut chained {
        let written = scopes_written(&mut run, *arg)?;
        *arg = chain(&mut run, written)?;
    }
    cast_in(&mut run, cast, chained, origin)
}

/// `cong(A, B, f, a, b, eq)` of the prelude, as `cong_with` over the
/// function closed where it names a value the rule keeps out. A proof among
/// the arguments has the calls of its chain closed too.
pub fn cong<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &Scope<'r>,
    cong: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> Result<TermId, CoreError> {
    let mut run = Run { cx, levels, scope };
    let mut chained = args;
    for arg in &mut chained {
        let written = scopes_written(&mut run, *arg)?;
        *arg = chain(&mut run, written)?;
    }
    cong_in(&mut run, cong, chained, origin)
}

/// `ap(family, left, right, eq)` of `lang.md` 1.5, closed where the family
/// names a value the rule keeps out (section 2.5): then it is the `ap` of
/// a family over the pair of those values and its binder, between the pairs
/// of the values with each side, along the pair of `.Refl` and `eq`, which
/// the equality of two pairs computes to. A proof among the arguments has
/// the calls of its chain closed too.
///
/// # Cost
///
/// That of [`cong`]: one closing of the family, and a few terms written.
pub fn ap<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &Scope<'r>,
    args: [TermId; 5],
    origin: Origin,
) -> Result<TermId, CoreError> {
    let mut run = Run { cx, levels, scope };
    let mut chained = args;
    for arg in &mut chained {
        let written = scopes_written(&mut run, *arg)?;
        *arg = chain(&mut run, written)?;
    }
    let [ty, family, left, right, eq] = chained;
    let builtins = *run.cx.signature().builtins();
    if let (Some(refl), Some(equal)) = (
        builtins.ctor(Known::PreludeEqCtorRefl),
        builtins.type_con(Known::PreludeEq),
    ) && let Some(closed) = close(&mut run, family, &[ty], origin)?
        && let [index] = closed.types.as_slice()
        && still_typed(&mut run, family, closed.function)?
    {
        let index = *index;
        return ap_closed(
            &mut run,
            &closed,
            index,
            (refl, equal),
            [left, right, eq],
            origin,
        );
    }
    let data = lus_core::term::ApData {
        family,
        left,
        right,
        eq,
    };
    Ok(run.cx.store_mut().add_ap(data, origin))
}

/// The `ap` of [`ap`] over the pair of the values `closed` holds and the
/// binder of the family: `index` is the type of that binder as a function
/// of the values.
fn ap_closed<'r>(
    run: &mut Run<'_, 'r>,
    closed: &Closed,
    index: TermId,
    (refl, equal): (lus_core::ids::CtorId, lus_core::ids::TypeConId),
    [left, right, eq]: [TermId; 3],
    origin: Origin,
) -> Core<TermId> {
    let depth = Lvl(run.scope.depth.0);
    let (held_name, blank) = (run.scope.held, run.scope.blank);
    let apply = |run: &mut Run<'_, 'r>, head: TermId, args: &[TermId]| {
        let range = run.cx.store_mut().add_terms(args);
        run.add(Term::App(head, range), origin)
    };
    let up = |run: &mut Run<'_, 'r>, term: TermId| lus_core::weaken::weaken(run.cx, term, depth, 1);
    // `(held: H, x: index(held))`.
    let index_up = up(run, index)?;
    let first = run.add(Term::Var(Ix(0)), origin);
    let x_ty = apply(run, index_up, &[first]);
    let pair = run.cx.store_mut().add_telescope(&[
        Binder::new(held_name, closed.held_ty, Written::None, false),
        Binder::new(blank, x_ty, Written::None, false),
    ]);
    let pair = run.add(Term::TupleTy(pair, None), origin);
    // `function (p: pair) { function(p.held, p.x) }`.
    let function = up(run, closed.function)?;
    let whole = run.add(Term::Var(Ix(0)), origin);
    let held = run.add(Term::Proj(whole, 0, held_name), origin);
    let x = run.add(Term::Proj(whole, 1, blank), origin);
    let body = apply(run, function, &[held, x]);
    let parameter =
        run.cx
            .store_mut()
            .add_telescope(&[Binder::new(blank, pair, Written::None, false)]);
    let family = run.add(Term::Lam(parameter, body), origin);
    let tuple = |run: &mut Run<'_, 'r>, ty: TermId, fields: &[TermId]| {
        let fields = run.cx.store_mut().add_terms(fields);
        run.add(Term::Tuple(ty, fields), origin)
    };
    let one = tuple(run, pair, &[closed.held, left]);
    let other = tuple(run, pair, &[closed.held, right]);
    // `(.Refl, eq)`, typed as the equality of the two pairs computes.
    let former = run.add(Term::TypeCon(equal), origin);
    let first_ty = apply(run, former, &[closed.held_ty, closed.held, closed.held]);
    let parts = [index, closed.held, left, right];
    let mut moved = [index; 4];
    for (at, part) in parts.iter().enumerate() {
        moved[at] = up(run, *part)?;
    }
    let [index_up, held_up, left_up, right_up] = moved;
    let x_there = apply(run, index_up, &[held_up]);
    let former_up = run.add(Term::TypeCon(equal), origin);
    let second_ty = apply(run, former_up, &[x_there, left_up, right_up]);
    let row = run.cx.store_mut().add_telescope(&[
        Binder::new(held_name, first_ty, Written::None, false),
        Binder::new(blank, second_ty, Written::None, false),
    ]);
    let row = run.add(Term::TupleTy(row, None), origin);
    let reflexive = run.add(Term::Ctor(refl), origin);
    let reflexive = apply(run, reflexive, &[closed.held_ty, closed.held]);
    let proof = tuple(run, row, &[reflexive, eq]);
    let data = lus_core::term::ApData {
        family,
        left: one,
        right: other,
        eq: proof,
    };
    Ok(run.cx.store_mut().add_ap(data, origin))
}

/// A proof that stands in `scope`, with each `cong` and each `cast` of its
/// chain closed where its function names a value the rule keeps out. What
/// stands under a binder of the proof is left as it is.
pub fn closed_proof<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &Scope<'r>,
    proof: TermId,
) -> Result<TermId, CoreError> {
    let mut run = Run { cx, levels, scope };
    let written = scopes_written(&mut run, proof)?;
    chain(&mut run, written)
}

/// The term with each meta that reads its own scope written with the
/// variables of that scope (`lang.md` 2.3): what a meta reads is then
/// arguments the closing moves, as it moves those of a call.
fn scopes_written<'r>(run: &mut Run<'_, 'r>, term: TermId) -> Core<TermId> {
    lus_core::weaken::rename(run.cx, term, run.scope.depth, &mut Ok)
}

/// The proof with the calls of its chain closed.
fn chain<'r>(run: &mut Run<'_, 'r>, proof: TermId) -> Core<TermId> {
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

fn cast_in<'r>(
    run: &mut Run<'_, 'r>,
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

fn cong_in<'r>(
    run: &mut Run<'_, 'r>,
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
fn still_typed<'r>(run: &mut Run<'_, 'r>, function: TermId, closed: TermId) -> Core<bool> {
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
fn applications_typed<'r>(run: &mut Run<'_, 'r>, function: TermId) -> Core<Vec<bool>> {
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

fn calls_typed<'r>(
    run: &mut Run<'_, 'r>,
    locals: &mut Locals<'r>,
    term: TermId,
    verdicts: &mut Vec<bool>,
) -> Core<()> {
    let Some(node) = run.cx.store().term(term) else {
        return Ok(());
    };
    match node {
        // An unknown is given the values of its scope as they stand: the
        // rewrite moves them as they are.
        Term::MetaIn(..) => Ok(()),
        Term::App(fun, args) => {
            // A decided hole is applied to the scope as it stands: the
            // rewrite moves its arguments as they are.
            if matches!(run.cx.store().term(fun), Some(Term::Decided(_))) {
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
            let mut env = closure.env;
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
                env = env.push(run.cx.region(), eval(run.cx, locals.env(), *arg)?);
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
fn call<'r>(run: &mut Run<'_, 'r>, global: GlobalId, args: &[TermId], origin: Origin) -> TermId {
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
fn close<'r>(
    run: &mut Run<'_, 'r>,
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
    let kept = run.scope.rule.0.take();
    let mut rule = match kept {
        Some(rule) => rule,
        None => Rule::new(run)?,
    };
    let taken = atoms(run, &mut rule, named);
    run.scope.rule.0.replace(Some(rule));
    let Some(taken) = taken? else {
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
fn atoms<'r>(run: &mut Run<'_, 'r>, rule: &mut Rule<'r>, mut named: Named) -> Core<Option<Taken>> {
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
struct Rule<'r> {
    /// The type of each fact `Objective(P)` in scope.
    known: Vec<Value<'r>>,
    asked: BTreeMap<Lvl, bool>,
}

impl<'r> Rule<'r> {
    fn new(run: &Run<'_, 'r>) -> Core<Rule<'r>> {
        let former = run
            .cx
            .signature()
            .builtins()
            .global(Known::PreludeObjective);
        let mut known = Vec::new();
        for ty in run.scope.types.iter() {
            if is_fact_of(run.cx, former, ty, 0)? {
                known.push(*ty);
            }
        }
        Ok(Rule {
            known,
            asked: BTreeMap::new(),
        })
    }

    /// Whether no lambda names the variable at `level`: `Objective` refutes
    /// or does not decide its type, whatever its class.
    fn keeps_out(&mut self, run: &mut Run<'_, 'r>, level: Lvl) -> Core<bool> {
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
fn build<'r>(
    run: &mut Run<'_, 'r>,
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
    fn atom<'r>(&self, run: &mut Run<'_, 'r>, k: usize, under: u32) -> Option<TermId> {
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
    fn term<'r>(
        &self,
        run: &mut Run<'_, 'r>,
        term: TermId,
        under: u32,
        swap: bool,
    ) -> Core<Option<TermId>> {
        let Some(node) = run.cx.store().term(term) else {
            return Ok(None);
        };
        let origin = run.cx.store().origin(term).unwrap_or(Origin::CHECKER);
        match node {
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
                let moved = Term::Var(Ix(u32::try_from(moved).unwrap_or(u32::MAX)));
                Ok(Some(run.add(moved, origin)))
            }
            Term::Proj(..) => {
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
                self.children(run, term, node, under, swap)
            }
            // A hole taken stands for the whole application, and an unknown
            // for itself with the values of its scope: what its solution
            // names is not known yet, so it is taken whole or not at all. Its
            // arguments read nothing taken, and only move.
            Term::App(..) | Term::MetaIn(..) => {
                let atom = match (node, node_head(run.cx.store(), node)) {
                    (Term::MetaIn(..), _) => Atom::Meta(term, under),
                    (_, Some(Term::Decided(_))) => Atom::Hole(term, under),
                    _ => return self.children(run, term, node, under, swap),
                };
                if swap && let Some(k) = self.index.get(&atom) {
                    return Ok(self.atom(run, *k, under));
                }
                self.children(run, term, node, under, false)
            }
            // A node that binds what follows it is not taken apart, nor the
            // cell of a local, which stands only as the value of a binding.
            Term::Let(_) | Term::Match(_) | Term::Fix(_) => Ok(None),
            Term::Form(id) if matches!(run.cx.store().form(id), None | Some(Form::Cell(_))) => {
                Ok(None)
            }
            _ => self.children(run, term, node, under, swap),
        }
    }

    /// `term`, whose node is `node`, with each term it holds moved, each
    /// under the binders it stands under past the node.
    fn children<'r>(
        &self,
        run: &mut Run<'_, 'r>,
        term: TermId,
        node: Term,
        under: u32,
        swap: bool,
    ) -> Core<Option<TermId>> {
        let mut stuck = false;
        let mut one = |cx: &mut Cx<'r>, child: Child| {
            if stuck {
                return Ok(child.term);
            }
            let mut run = Run {
                cx,
                levels: &mut *run.levels,
                scope: run.scope,
            };
            let inside = under.saturating_add(child.binders);
            match self.term(&mut run, child.term, inside, swap)? {
                Some(moved) => Ok(moved),
                None => {
                    stuck = true;
                    Ok(child.term)
                }
            }
        };
        let made = map_children(run.cx, node, &mut one)?;
        if stuck {
            return Ok(None);
        }
        let origin = run.cx.store().origin(term).unwrap_or(Origin::CHECKER);
        Ok(Some(match made {
            Some(made) => run.add(made, origin),
            None => term,
        }))
    }
}

/// The variable of the scope and the fields a chain of projections takes
/// from it, where it stands under `under` binders past the scope at `depth`.
fn path_of<'r>(
    cx: &Cx<'r>,
    term: TermId,
    under: u32,
    depth: Lvl,
) -> Option<(Lvl, Vec<(u32, Name)>)> {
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
fn atom_type<'r>(run: &mut Run<'_, 'r>, atom: &Atom) -> Core<Option<Value<'r>>> {
    match atom {
        Atom::Path(path) => path_type(run, path),
        Atom::Hole(..) => {
            let term = atom_term(run, atom, Origin::CHECKER)?;
            let mut locals = Locals::new(run.cx.region());
            for ty in run.scope.types.iter() {
                locals.push_bound(*ty);
            }
            Ok(type_of(run.cx, run.levels, &mut locals, term).ok())
        }
        // The type of an unknown is a function type over the locals of its
        // scope, given here the values it is applied to.
        Atom::Meta(..) => {
            let term = atom_term(run, atom, Origin::CHECKER)?;
            let store = run.cx.store();
            let Some(Term::MetaIn(meta, args)) = store.term(term) else {
                return Ok(None);
            };
            let args = store.terms(args).to_vec();
            if run.cx.metas().ty(meta).is_none() {
                return Ok(None);
            }
            let ty = lus_core::meta::closed_type(run.cx, meta)?;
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
            let env = closure.env.extend(run.cx.region(), values);
            Ok(Some(eval(run.cx, &env, closure.body)?))
        }
    }
}

/// The type of the value a path names, where the scope reads it. `None`
/// where a field is taken from what has none.
fn path_type<'r>(run: &Run<'_, 'r>, path: &Path) -> Core<Option<Value<'r>>> {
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
fn converts<'r>(
    run: &mut Run<'_, 'r>,
    depth: Lvl,
    left: &Value<'r>,
    right: &Value<'r>,
) -> Core<bool> {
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
fn path_value<'r>(run: &Run<'_, 'r>, path: &Path) -> Core<Value<'r>> {
    let mut value = force(run.cx, run.value(path.level))?;
    for (field, name) in &path.fields {
        value = force(run.cx, project(run.cx, value, *field, *name)?)?;
    }
    Ok(value)
}

/// The term of an atom, standing in the scope.
fn atom_term<'r>(run: &mut Run<'_, 'r>, atom: &Atom, origin: Origin) -> Core<TermId> {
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
fn lambda<'r>(
    run: &mut Run<'_, 'r>,
    binders: &[(Name, TermId)],
    body: TermId,
    origin: Origin,
) -> TermId {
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
fn names<'r>(cx: &Cx<'r>, term: TermId, under: u32, depth: Lvl) -> Named {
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
            Term::App(fun, args) if matches!(store.term(fun), Some(Term::Decided(_))) => {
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
            Term::MetaIn(_, args) => {
                // An unknown may come to name any value of its scope.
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
/// The head of a call, the node itself for anything else.
fn node_head(store: &lus_core::store::TermStore, node: Term) -> Option<Term> {
    match node {
        Term::App(fun, _) => store.term(fun),
        other => Some(other),
    }
}
