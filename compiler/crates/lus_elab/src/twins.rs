//! Twins: the erased content of a cell that memory can change (`lang.md`
//! 2.10).
//!
//! The pointee of a `Ptr` and every array have a twin, a hidden erased
//! binder of type `Content(T)`, or `List(Content(T))` for an array, whose
//! `twin_of` names the cell. The environment knows it as that cell's
//! content, so a fact about `p.deref` reads it. Every operation on a cell
//! binds a new twin right after it, by an erased `Let`.

use std::rc::Rc;

use lus_core::error::CoreError;
use lus_core::ids::{GlobalId, Ix, Lvl, Mark, Name, Origin, TermId};
use lus_core::term::{Binder, LetData, Place, Role, Term, Written};
use lus_core::value::{Args, Head, PlaceValue, Value};
use lus_diag::span::Loc;
use lus_syntax::intern::Symbol;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::places::{PlacePath, Step};

/// An erased binding the block puts after the statement being elaborated:
/// a new twin of a cell, or a proof the statement owes.
#[derive(Clone, Debug)]
pub struct Rebind {
    /// The name, `_` for a binder the checker made.
    pub name: Name,
    /// The type.
    pub ty: Value,
    /// The value.
    pub value: Value,
    /// The cell whose twin this is, or `None` for a proof.
    pub place: Option<PlacePath>,
    /// Set when a branch of a `match` made the change: only that branch
    /// took it, so it is no twin of the cell after the `match`.
    pub branch: Option<Branched>,
    /// The name of the local from outside a block that a write inside the
    /// block gave this new value: it is bound again after the statement
    /// that holds the block (`lang.md` 2.7).
    pub local: Option<Symbol>,
    /// The hidden tuple a block left and the field of it that holds the
    /// value at run time, so that it is read there, not computed again
    /// (`lang.md` 2.7).
    pub from: Option<(Lvl, u32)>,
}

/// Where a branch changed a cell that outlives the `match`, and the name at
/// the head of its place: the block after the `match` may not read that
/// cell until the twin after a `match` is built (`lang.md` 2.10).
#[derive(Clone, Copy, Debug)]
pub struct Branched {
    /// The branch.
    pub at: Loc,
    /// The name the place starts at, when the source wrote one.
    pub root: Option<Symbol>,
    /// What the refusal of a read after it says is not built.
    pub why: &'static str,
}

/// What a read after a change in a branch says is not built.
pub const IN_A_BRANCH: &str = "a change in a branch that reaches the block";

/// The name the local at that level was written with, when it has one.
pub fn root_of(ctx: &Ctx, head: Lvl) -> Option<Symbol> {
    ctx.locals()
        .iter()
        .rev()
        .find(|local| {
            local.level == head
                && matches!(
                    local.kind,
                    crate::ctx::LocalKind::Bound | crate::ctx::LocalKind::Defined(_)
                )
        })
        .and_then(|local| local.sym)
}

/// The name of a binder the checker made, which the printer writes `_`.
pub const HIDDEN: Name = Name(0);

/// A builtin the checker needs, or LUS9003 when the prelude sets none.
fn builtin<X>(found: Option<X>) -> Elab<X> {
    found.ok_or(ElabError::Core(CoreError::BadId))
}

/// A global applied to values, evaluated.
fn apply(ctx: &mut Ctx, global: GlobalId, args: &[Value]) -> Elab<Value> {
    let head = ctx.add(Term::Global(global), Origin::CHECKER);
    let mut terms = Vec::with_capacity(args.len());
    for arg in args {
        terms.push(ctx.quote(arg)?);
    }
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let app = ctx.add(Term::App(head, range), Origin::CHECKER);
    ctx.eval(app)
}

/// `u64` of the machine module.
pub fn u64_type(ctx: &mut Ctx) -> Elab<Value> {
    let id = builtin(ctx.cx().signature().builtins().u64_type)?;
    let term = ctx.add(Term::Global(id), Origin::CHECKER);
    ctx.eval(term)
}

/// The number of an index: `nat(i)` for a `u64`, the index itself for a
/// `Nat`.
pub fn nat_of(ctx: &mut Ctx, index: &Value, ty: &Value) -> Elab<Value> {
    let builtins = *ctx.cx().signature().builtins();
    let forced = ctx.force(ty)?;
    match forced {
        Value::Rigid(Head::Global(id), _) if Some(id) == builtins.u64_type => {
            let nat = builtin(builtins.nat_of_u64)?;
            apply(ctx, nat, std::slice::from_ref(index))
        }
        _ => Ok(index.clone()),
    }
}

/// `Nat` of the prelude.
pub fn nat_type(ctx: &Ctx) -> Elab<Value> {
    let nat = builtin(ctx.cx().signature().builtins().nat)?;
    Ok(Value::TypeCon(nat, Args::from(Vec::new())))
}

/// `Lt(m, n)` of the prelude.
pub fn lt(ctx: &mut Ctx, m: &Value, n: &Value) -> Elab<Value> {
    let lt = builtin(ctx.cx().signature().builtins().lt)?;
    apply(ctx, lt, &[m.clone(), n.clone()])
}

/// `Content(T)`.
pub fn content_type(ctx: &Ctx, elem: Value) -> Elab<Value> {
    let content = builtin(ctx.cx().signature().builtins().content)?;
    Ok(Value::TypeCon(content, Args::from(vec![elem])))
}

/// `List(T)`.
pub fn list_type(ctx: &Ctx, elem: Value) -> Elab<Value> {
    let list = builtin(ctx.cx().signature().builtins().list)?;
    Ok(Value::TypeCon(list, Args::from(vec![elem])))
}

/// `.Init(v)`, the content of a full cell of `T`.
pub fn init(ctx: &Ctx, elem: Value, value: Value) -> Elab<Value> {
    let id = builtin(ctx.cx().signature().builtins().init)?;
    Ok(Value::Ctor(id, Rc::from(vec![elem, value])))
}

/// `.Uninit`, the content of an empty cell of `T`.
pub fn uninit(ctx: &Ctx, elem: Value) -> Elab<Value> {
    let id = builtin(ctx.cx().signature().builtins().uninit)?;
    Ok(Value::Ctor(id, Rc::from(vec![elem])))
}

/// `contents(T, items)`: a list of values as a list of full contents.
pub fn contents(ctx: &mut Ctx, elem: Value, items: Value) -> Elab<Value> {
    let id = builtin(ctx.cx().signature().builtins().contents)?;
    apply(ctx, id, &[elem, items])
}

/// `content_at(T, c, i)`: one cell of the content of an array.
pub fn content_at(ctx: &mut Ctx, elem: Value, twin: Value, index: Value) -> Elab<Value> {
    let id = builtin(ctx.cx().signature().builtins().content_at)?;
    apply(ctx, id, &[elem, twin, index])
}

/// `update(T, c, i, v)`: the content of an array with one cell written.
pub fn update(ctx: &mut Ctx, elem: Value, twin: Value, index: Value, value: Value) -> Elab<Value> {
    let id = builtin(ctx.cx().signature().builtins().update)?;
    apply(ctx, id, &[elem, twin, index, value])
}

/// `Eq(T, left, right)`.
fn eq(ctx: &Ctx, ty: Value, left: Value, right: Value) -> Elab<Value> {
    let id = builtin(ctx.cx().signature().builtins().eq)?;
    Ok(Value::TypeCon(id, Args::from(vec![ty, left, right])))
}

/// `T` when a type is `Content(T)`.
pub fn content_elem(ctx: &mut Ctx, ty: &Value) -> Elab<Option<Value>> {
    let content = ctx.cx().signature().builtins().content;
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, args) if Some(id) == content => args.first().cloned(),
        _ => None,
    })
}

/// `T` when a type is `List(T)`.
pub fn list_elem(ctx: &mut Ctx, ty: &Value) -> Elab<Option<Value>> {
    let list = ctx.cx().signature().builtins().list;
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, args) if Some(id) == list => args.first().cloned(),
        _ => None,
    })
}

/// How a value stands where another type is asked (`lang.md` 2.10): as
/// itself, as `.Init(v)` where a `Content(T)` is asked, or as
/// `contents(items)` where a `List(Content(T))` is asked.
#[derive(Clone, Debug)]
pub enum Coercion {
    /// The value as it is.
    Itself,
    /// A `T` where a `Content(T)` is asked: its `.Init`, with `T`.
    Init(Value),
    /// A `List(T)` where a `List(Content(T))` is asked: `contents` of it,
    /// with `T`.
    Contents(Value),
}

/// True when a type is still an unknown, or is a `Content` already: no
/// coercion is made from it.
fn content_or_unknown(ctx: &mut Ctx, ty: &Value) -> Elab<bool> {
    let forced = ctx.force(ty)?;
    Ok(matches!(forced, Value::Flex(..)) || content_elem(ctx, &forced)?.is_some())
}

/// The coercion from a value of type `found` to the type `expected`. An
/// unknown on the side of the value is left to unification, so that a
/// `Content` value is never wrapped twice.
pub fn coercion(ctx: &mut Ctx, found: &Value, expected: &Value) -> Elab<Coercion> {
    if let Some(elem) = content_elem(ctx, expected)? {
        if content_or_unknown(ctx, found)? {
            return Ok(Coercion::Itself);
        }
        return Ok(Coercion::Init(elem));
    }
    if let Some(item) = list_elem(ctx, expected)?
        && let Some(elem) = content_elem(ctx, &item)?
        && let Some(found_item) = list_elem(ctx, found)?
        && !content_or_unknown(ctx, &found_item)?
    {
        return Ok(Coercion::Contents(elem));
    }
    Ok(Coercion::Itself)
}

/// The term `.Init(value)` of `Content(elem)`.
pub fn init_term(ctx: &mut Ctx, elem: &Value, value: TermId, origin: Origin) -> Elab<TermId> {
    let id = builtin(ctx.cx().signature().builtins().init)?;
    let head = ctx.add(Term::Ctor(id), origin);
    let elem = ctx.quote(elem)?;
    let range = ctx.cx_mut().store_mut().add_terms(&[elem, value]);
    Ok(ctx.add(Term::App(head, range), origin))
}

/// The term `contents(elem, items)` of `List(Content(elem))`.
pub fn contents_term(ctx: &mut Ctx, elem: &Value, items: TermId, origin: Origin) -> Elab<TermId> {
    let id = builtin(ctx.cx().signature().builtins().contents)?;
    let head = ctx.add(Term::Global(id), origin);
    let elem = ctx.quote(elem)?;
    let range = ctx.cx_mut().store_mut().add_terms(&[elem, items]);
    Ok(ctx.add(Term::App(head, range), origin))
}

/// What a cell whose content has a twin holds.
#[derive(Clone, Debug)]
pub enum Twinned {
    /// One value of `T`: its twin is a `Content(T)`.
    One(Value),
    /// An array of `T`: its twin is a `List(Content(T))`.
    Many(Value),
}

impl Twinned {
    /// The type of the twin.
    pub fn twin_type(&self, ctx: &Ctx) -> Elab<Value> {
        match self {
            Twinned::One(elem) => content_type(ctx, elem.clone()),
            Twinned::Many(elem) => {
                let cell = content_type(ctx, elem.clone())?;
                list_type(ctx, cell)
            }
        }
    }
}

/// What the cell of a type holds when that cell has a twin: an array.
pub fn twinned_content(ctx: &mut Ctx, ty: &Value) -> Elab<Option<Twinned>> {
    Ok(match ctx.force(ty)? {
        Value::Array(parts) => Some(Twinned::Many(parts.0.clone())),
        _ => None,
    })
}

/// The content of an array type, `List(Content(T))` for `Array(T, n)`, or
/// `None` for any other type or a library with no `Content`.
pub fn array_content(ctx: &mut Ctx, ty: &Value) -> Elab<Option<Value>> {
    let builtins = ctx.cx().signature().builtins();
    if builtins.content.is_none() || builtins.list.is_none() {
        return Ok(None);
    }
    match twinned_content(ctx, ty)? {
        Some(twinned) => twinned.twin_type(ctx).map(Some),
        None => Ok(None),
    }
}

/// What the pointee of a `Ptr` type holds, when it has a twin: every
/// pointee but the one of `Ptr(T, static)`, whose content is never known
/// (`lang.md` 2.10).
pub fn pointee_twin(ctx: &mut Ctx, ty: &Value) -> Elab<Option<Twinned>> {
    if let Value::Lent(_, parts) = ctx.force(ty)? {
        return crate::lends::lent_twin(ctx, &parts.0, &parts.1);
    }
    let Some(args) = crate::places::ptr_args(ctx, ty)? else {
        return Ok(None);
    };
    let Some(pointee) = args.first().cloned() else {
        return Ok(None);
    };
    if let Some(region) = args.get(1) {
        let static_region = ctx.cx().signature().builtins().static_region;
        if matches!(ctx.force(region)?, Value::Rigid(Head::Global(id), _) if Some(id) == static_region)
        {
            return Ok(None);
        }
    }
    Ok(Some(match ctx.force(&pointee)? {
        Value::Array(parts) => Twinned::Many(parts.0.clone()),
        _ => Twinned::One(pointee),
    }))
}

/// What a cell of a type holds, as its twin sees it: an array is many
/// cells, anything else one.
pub fn twin_kind(ctx: &mut Ctx, ty: &Value) -> Elab<Twinned> {
    Ok(match twinned_content(ctx, ty)? {
        Some(many) => many,
        None => Twinned::One(ty.clone()),
    })
}

/// The twin of an array in the context now: the pointee of a `Ptr` is read
/// by `Val`, and a local array by the twin bound for it. An array with no
/// twin in scope has no content the checker knows.
pub fn array_twin(ctx: &mut Ctx, array: &PlacePath, origin: Origin) -> Elab<Value> {
    if let Some(pointer) = array.pointer() {
        let place = pointer.place(ctx)?;
        let term = ctx.add(Term::Val(place), origin);
        return ctx.eval(term);
    }
    match twin_now(ctx, array) {
        Some(twin) => Ok(twin),
        None => Err(ElabError::not_built_yet(
            ctx.loc(origin),
            "an array whose content has no twin",
        )),
    }
}

/// Notes that a runtime read moved the content of a cell out: its twin is
/// `.Uninit` after the statement, or the array's with that cell `.Uninit`
/// (`lang.md` 2.10). A field of a record in memory moved out is the
/// content discipline's.
pub fn note_emptied(ctx: &mut Ctx, path: &PlacePath, ty: &Value) -> Elab<()> {
    if path.pointer().is_some() {
        let Twinned::One(elem) = twin_kind(ctx, ty)? else {
            return Ok(());
        };
        let value = uninit(ctx, elem.clone())?;
        ctx.note_rebind(Rebind {
            name: HIDDEN,
            ty: content_type(ctx, elem)?,
            value,
            place: Some(path.clone()),
            branch: None,
            local: None,
            from: None,
        });
        return Ok(());
    }
    if let Some((array, number)) = path.array() {
        let twin = array_twin(ctx, &array, Origin::CHECKER)?;
        let empty = uninit(ctx, ty.clone())?;
        let value = update(ctx, ty.clone(), twin, number, empty)?;
        let twin_ty = Twinned::Many(ty.clone()).twin_type(ctx)?;
        ctx.note_rebind(Rebind {
            name: HIDDEN,
            ty: twin_ty,
            value,
            place: Some(array),
            branch: None,
            local: None,
            from: None,
        });
    }
    Ok(())
}

/// The twin a cell has in the context now, when one is bound.
pub fn twin_now(ctx: &Ctx, path: &PlacePath) -> Option<Value> {
    let place = place_value(path);
    ctx.env().twin(&place).cloned()
}

/// A place as the value the twin map compares.
pub fn place_value(path: &PlacePath) -> PlaceValue {
    let mut place = PlaceValue::Cell(path.head);
    for step in &path.steps {
        place = match step {
            Step::Val => PlaceValue::Val(Rc::new(place)),
            Step::Proj(field, name) => PlaceValue::Proj(Rc::new(place), *field, *name),
            Step::Index(index, _) => PlaceValue::Index(Rc::new(place), index.clone()),
        };
    }
    place
}

/// One hidden binder of a signature: the binder, its type as a value, and
/// its mark.
pub struct Hidden {
    /// The binder of the telescope.
    pub binder: Binder,
    /// Its type.
    pub ty: Value,
}

/// The hidden binders that follow a parameter of a cell type, pushed as
/// they are made: the twin of its pointee or of the array, then, when no
/// fact of the parameter list states the content, a value `v` and the
/// hypothesis that the twin is full of it, `Eq(twin, .Init(v))` or
/// `Eq(twin, contents(vs))` ("full on entry", `lang.md` 2.10). The parameter
/// is the last local of the context.
pub fn parameter_twins(ctx: &mut Ctx, ty: &Value, stated: &[u32]) -> Elab<Vec<Hidden>> {
    // A library with no `Content` has no twin to give: its cells are never
    // read in an erased position.
    let builtins = ctx.cx().signature().builtins();
    if builtins.content.is_none() || builtins.list.is_none() || builtins.init.is_none() {
        return Ok(Vec::new());
    }
    let (twinned, place) = match pointee_twin(ctx, ty)? {
        Some(twinned) => {
            let cell = ctx.cx_mut().store_mut().add_place(Place::Cell(Ix(0)));
            (twinned, Place::Val(cell))
        }
        None => match twinned_content(ctx, ty)? {
            Some(twinned) => (twinned, Place::Cell(Ix(0))),
            None => return Ok(Vec::new()),
        },
    };
    let mut made = Vec::new();
    let twin_ty = twinned.twin_type(ctx)?;
    let twin_term = ctx.quote(&twin_ty)?;
    let twin = ctx.push_twin(HIDDEN, twin_ty.clone(), None, place)?;
    made.push(Hidden {
        binder: hidden_binder(twin_term, Some(place)),
        ty: twin_ty.clone(),
    });
    if stated.contains(&1) || stated.contains(&EVERY_DEPTH) {
        deeper_twins(ctx, &twinned, place, stated, &mut made)?;
        return Ok(made);
    }
    made.extend(full_fields(ctx, &twinned, &twin_ty, twin)?);
    deeper_twins(ctx, &twinned, place, stated, &mut made)?;
    Ok(made)
}

/// The hidden binders that say a twin is full, pushed as they are made: a
/// value `v` and `Eq(twin, .Init(v))`, or values `vs` and
/// `Eq(twin, contents(vs))` for an array (`lang.md` 2.10). The twin is the
/// local at `twin`.
pub fn full_fields(
    ctx: &mut Ctx,
    twinned: &Twinned,
    twin_ty: &Value,
    twin: Lvl,
) -> Elab<Vec<Hidden>> {
    let mut made = Vec::with_capacity(2);
    let (vals_ty, full) = match twinned {
        Twinned::One(elem) => (elem.clone(), None),
        Twinned::Many(elem) => (list_type(ctx, elem.clone())?, Some(elem.clone())),
    };
    let vals_term = ctx.quote(&vals_ty)?;
    let vals = ctx.push_bound(None, HIDDEN, vals_ty.clone(), Some(Mark::Erased));
    made.push(Hidden {
        binder: hidden_binder(vals_term, None),
        ty: vals_ty,
    });
    let right = match (twinned, full) {
        (Twinned::Many(_), Some(elem)) => contents(ctx, elem, Value::var(vals))?,
        (Twinned::One(elem), _) | (Twinned::Many(elem), None) => {
            init(ctx, elem.clone(), Value::var(vals))?
        }
    };
    let fact = eq(ctx, twin_ty.clone(), Value::var(twin), right)?;
    let fact_term = ctx.quote(&fact)?;
    ctx.push_bound(None, HIDDEN, fact.clone(), Some(Mark::Erased));
    made.push(Hidden {
        binder: hidden_binder(fact_term, None),
        ty: fact,
    });
    Ok(made)
}

/// The hidden twin that follows a `Ptr` field of a tuple type or of a
/// constructor, pushed, when a later field states the content of its
/// pointee (`lang.md` 2.10). It has no value of its own: the value that
/// fills the field gives it, and a pattern binds it with the field. The
/// field is the last local of the context.
pub fn field_twin(ctx: &mut Ctx, ty: &Value, stated: &[u32]) -> Elab<Option<Hidden>> {
    let builtins = ctx.cx().signature().builtins();
    if builtins.content.is_none() || builtins.list.is_none() {
        return Ok(None);
    }
    if !stated.contains(&1) && !stated.contains(&EVERY_DEPTH) {
        return Ok(None);
    }
    let Some(twinned) = pointee_twin(ctx, ty)? else {
        return Ok(None);
    };
    let cell = ctx.cx_mut().store_mut().add_place(Place::Cell(Ix(0)));
    let place = Place::Val(cell);
    let twin_ty = twinned.twin_type(ctx)?;
    let twin_term = ctx.quote(&twin_ty)?;
    ctx.push_twin(HIDDEN, twin_ty.clone(), None, place)?;
    Ok(Some(Hidden {
        binder: hidden_binder(twin_term, Some(place)),
        ty: twin_ty,
    }))
}

/// The twins of the cells a pointee points to in turn, one per depth a fact
/// states (`lang.md` 2.10): `pp.deref.deref` stated makes the twin of that
/// cell, with no fact but the ones written. A cell at a depth no fact
/// states has no twin and is full on entry.
fn deeper_twins(
    ctx: &mut Ctx,
    twinned: &Twinned,
    place: Place,
    stated: &[u32],
    made: &mut Vec<Hidden>,
) -> Elab<()> {
    let (Twinned::One(mut pointee), Place::Val(_)) = (twinned.clone(), place) else {
        return Ok(());
    };
    // The place of the pointee at each depth, under the parameter, which
    // is `Ix(0)` just after it: the path is rebuilt as the binders grow.
    let mut depth = 1u32;
    while stated.iter().any(|at| *at > depth && *at != EVERY_DEPTH) {
        depth += 1;
        let Some(next) = pointee_twin(ctx, &pointee)? else {
            return Ok(());
        };
        let back = u32::try_from(made.len()).map_err(|_| ElabError::Core(CoreError::Malformed))?;
        let mut at = ctx.cx_mut().store_mut().add_place(Place::Cell(Ix(back)));
        for _ in 0..depth {
            at = ctx.cx_mut().store_mut().add_place(Place::Val(at));
        }
        let here = ctx
            .cx()
            .store()
            .place(at)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        if stated.contains(&depth) {
            let twin_ty = next.twin_type(ctx)?;
            let twin_term = ctx.quote(&twin_ty)?;
            ctx.push_twin(HIDDEN, twin_ty.clone(), None, here)?;
            made.push(Hidden {
                binder: hidden_binder(twin_term, Some(here)),
                ty: twin_ty,
            });
        }
        let Twinned::One(inner) = next else {
            return Ok(());
        };
        pointee = inner;
    }
    Ok(())
}

/// An erased binder a call leaves out.
pub(crate) fn hidden_binder(ty: TermId, twin_of: Option<Place>) -> Binder {
    Binder {
        name: HIDDEN,
        ty,
        written: Written::Ghost,
        implicit: true,
        role: Role::Implicit,
        key: false,
        default: None,
        twin_of,
    }
}

/// Binds the rebinds of a statement, in order, around what `body` makes
/// under them: each one an erased `Let`, a twin when it names a cell.
pub fn bind_rebinds(
    ctx: &mut Ctx,
    rebinds: Vec<Rebind>,
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let locals = ctx.locals_len();
    let mut made = Vec::with_capacity(rebinds.len());
    for rebind in rebinds {
        if let Some(path) = &rebind.place {
            for reset in arrays_to_rebind(ctx, path)? {
                let (name, ty, twin_of, value) = rebind_whole(ctx, &reset, origin)?;
                made.push((name, ty, twin_of, value, Written::Ghost));
            }
        }
        let ty = ctx.quote(&rebind.ty)?;
        let value = match rebind.from {
            Some((tuple, field)) => {
                let ix = tuple
                    .to_index(ctx.depth())
                    .ok_or(ElabError::Core(CoreError::BadId))?;
                let var = ctx.add(Term::Var(ix), origin);
                let name = ctx.no_name();
                ctx.add(Term::Proj(var, field, name), origin)
            }
            None => ctx.quote(&rebind.value)?,
        };
        let twin_of = match &rebind.place {
            Some(path) => {
                let id = path.place(ctx)?;
                let place = ctx
                    .cx()
                    .store()
                    .place(id)
                    .ok_or(ElabError::Core(CoreError::BadId))?;
                ctx.push_twin(
                    rebind.name,
                    rebind.ty.clone(),
                    Some(rebind.value.clone()),
                    place,
                )?;
                Some(place)
            }
            None => {
                ctx.push_defined(
                    rebind.local,
                    rebind.name,
                    rebind.ty.clone(),
                    rebind.value.clone(),
                );
                // A fact a call leaves in its tuple, as the fullness of
                // what a writer left, is a hypothesis with no name
                // (`lang.md` 3.1).
                if rebind.local.is_none()
                    && rebind.from.is_some()
                    && rebind.name == HIDDEN
                    && crate::holes::decides_a_hole(ctx.cx(), &rebind.ty, 0).is_some()
                {
                    let at = ctx.loc(origin);
                    ctx.set_anonymous(crate::hypotheses::Anonymous::Left(at));
                }
                None
            }
        };
        // A local keeps the value it was written in the block, which runs
        // where the program does; a twin and a proof are erased.
        let written = match rebind.local {
            Some(_) => Written::None,
            None => Written::Ghost,
        };
        made.push((rebind.name, ty, twin_of, value, written));
    }
    let result = body(ctx);
    ctx.truncate_locals(locals);
    let mut term = result?;
    for (name, ty, twin_of, value, written) in made.into_iter().rev() {
        let id = ctx.cx_mut().store_mut().add_let(LetData {
            name,
            ty,
            written,
            twin_of,
            value,
            body: term,
        });
        term = ctx.add(Term::Let(id), origin);
    }
    Ok(term)
}

/// The arrays whose twin is bound again, whole, before a twin keyed under
/// an index of theirs: a twin of `x[i]` stands beside a live twin of `x[j]`
/// only where `i` and `j` are decided apart, and otherwise the two may be
/// one cell (`lang.md` 2.10). A newer twin of the whole array ends every
/// twin under it, so the new one stands alone.
fn arrays_to_rebind(ctx: &mut Ctx, path: &PlacePath) -> Elab<Vec<PlacePath>> {
    let mut found = Vec::new();
    for (at, step) in path.steps.iter().enumerate() {
        let Step::Index(index, _) = step else {
            continue;
        };
        let array = PlacePath {
            head: path.head,
            steps: path.steps.get(..at).unwrap_or_default().to_vec(),
        };
        let key = place_value(&array);
        let key = ctx.env().resolved(&key).unwrap_or(key);
        let here = PlaceValue::Index(Rc::new(key.clone()), index.clone());
        let mut apart = true;
        for other in live_indices(ctx, &key) {
            // The same cell is one twin, which the new one replaces.
            let there = PlaceValue::Index(Rc::new(key.clone()), other.clone());
            if here.same_cell(&there) {
                continue;
            }
            if !decided_apart(ctx, index, &other)? {
                apart = false;
                break;
            }
        }
        if !apart {
            found.push(array);
        }
    }
    Ok(found)
}

/// The indices of the twins in scope keyed under an index of the array,
/// innermost first, up to a twin of the array itself, which ends them.
fn live_indices(ctx: &Ctx, array: &PlaceValue) -> Vec<Value> {
    let mut found = Vec::new();
    for local in ctx.locals().iter().rev() {
        let Some(of) = &local.twin_of else {
            continue;
        };
        if of.same_cell(array) || of.is_under(array) || of.is_unknown() {
            break;
        }
        let mut current = of;
        loop {
            current = match current {
                PlaceValue::Val(inner) | PlaceValue::Proj(inner, ..) => inner,
                PlaceValue::Index(inner, index) => {
                    if inner.same_cell(array) {
                        found.push(index.clone());
                    }
                    inner
                }
                PlaceValue::Cell(_)
                | PlaceValue::Abstract(_)
                | PlaceValue::Term(_)
                | PlaceValue::Static => break,
            };
        }
    }
    found
}

/// Whether two indices of one array are decided apart where the new twin
/// is made: two numbers that differ, or a proof in scope of
/// `Not(Eq(Nat, i, j))` either way round, each index as a `u64` or as its
/// `nat`.
pub(crate) fn decided_apart(ctx: &mut Ctx, one: &Value, other: &Value) -> Elab<bool> {
    if let (Some(a), Some(b)) = (closed(ctx, one)?, closed(ctx, other)?) {
        return Ok(a != b);
    }
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(not)) = (builtins.eq, builtins.not) else {
        return Ok(false);
    };
    let u64_ty = u64_type(ctx)?;
    let forms = |ctx: &mut Ctx, value: &Value| -> Elab<Vec<Value>> {
        Ok(vec![value.clone(), nat_of(ctx, value, &u64_ty)?])
    };
    let firsts = forms(ctx, one)?;
    let seconds = forms(ctx, other)?;
    let nat_ty = nat_type(ctx)?;
    let types: Vec<Value> = ctx.locals().iter().map(|local| local.ty.clone()).collect();
    for left in &firsts {
        for right in &seconds {
            for (a, b) in [(left, right), (right, left)] {
                let equal =
                    Value::TypeCon(eq, Args::from(vec![nat_ty.clone(), a.clone(), b.clone()]));
                let goal = apply(ctx, not, &[equal])?;
                for ty in &types {
                    if converts(ctx, ty, &goal)? {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(false)
}

/// Whether cell `index` of an array's twin is full by the shape of the
/// twin (`lang.md` 2.10): the cell was last written whole, `update(c, i,
/// .Init(v))`, or the twin is `contents(vs)`, full in every cell, as a
/// parameter's array is on entry. A write at an index decided apart is
/// passed through; any other write leaves the cell not decided. The index
/// was checked in bounds where the place was read.
pub fn element_full(ctx: &mut Ctx, twin: &Value, index: &Value) -> Elab<bool> {
    let builtins = *ctx.cx().signature().builtins();
    let mut twin = twin.clone();
    // One turn per write the twin records, and a hypothesis may name a
    // twin by another: the bound only keeps a cycle of them finite.
    for _ in 0..1024 {
        match &twin {
            Value::Unfold(lus_core::value::UnfoldHead::Global(id), spine, _) => {
                let args = match spine.as_slice() {
                    [lus_core::value::Elim::App(args)] => args.clone(),
                    _ => return Ok(false),
                };
                if Some(*id) == builtins.contents {
                    return Ok(true);
                }
                let (true, [_, inner, at, value]) = (Some(*id) == builtins.update, args.as_ref())
                else {
                    return Ok(false);
                };
                if converts(ctx, at, index)? {
                    let forced = ctx.force(value)?;
                    return Ok(
                        matches!(forced, Value::Ctor(ctor, _) if Some(ctor) == builtins.init),
                    );
                }
                if !decided_apart(ctx, at, index)? {
                    return Ok(false);
                }
                twin = inner.clone();
            }
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                match stated_as(ctx, *level)? {
                    Some(found) => twin = found,
                    None => return Ok(false),
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(false)
}

/// What a hypothesis in scope says a twin variable is: the right side of
/// an `Eq` whose left side is that variable.
fn stated_as(ctx: &mut Ctx, level: Lvl) -> Elab<Option<Value>> {
    let Some(eq) = ctx.cx().signature().builtins().eq else {
        return Ok(None);
    };
    let types: Vec<Value> = ctx.locals().iter().map(|local| local.ty.clone()).collect();
    for ty in types.iter().rev() {
        let Value::TypeCon(found, args) = ctx.force(ty)? else {
            continue;
        };
        if found != eq {
            continue;
        }
        if let [_, Value::Rigid(Head::Var(left), spine), right] = args.as_ref()
            && *left == level
            && spine.is_empty()
        {
            return Ok(Some(right.clone()));
        }
    }
    Ok(None)
}

/// The number an index is, when it is closed.
fn closed(ctx: &mut Ctx, value: &Value) -> Elab<Option<lus_core::nat::BigUint>> {
    Ok(match ctx.force(value)? {
        Value::U64(number) => Some(lus_core::nat::BigUint::from(number)),
        Value::Nat(number) => Some(number),
        _ => None,
    })
}

/// Whether two types convert, with nothing solved.
pub(crate) fn converts(ctx: &mut Ctx, one: &Value, other: &Value) -> Elab<bool> {
    use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
    let at = ConvAt {
        depth: ctx.depth(),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let (cx, levels) = ctx.core_mut();
    Ok(convert(cx, levels, at, one, other, &mut NoSolving)?.is_equal())
}

/// The twin of the whole array bound again to what it holds now, so that
/// no twin under it stays live; the name, the type, the place and the
/// value of the erased `Let` it is.
fn rebind_whole(
    ctx: &mut Ctx,
    array: &PlacePath,
    origin: Origin,
) -> Elab<(Name, TermId, Option<Place>, TermId)> {
    let key = place_value(array);
    let Some(value) = ctx.env().twin(&key).cloned() else {
        return Err(ElabError::not_built_yet(
            ctx.loc(origin),
            "a twin under an index that is not decided apart from another, of an array with no twin",
        ));
    };
    let ty = twin_type_at(ctx, &key)?.ok_or(ElabError::Core(CoreError::BadId))?;
    let ty_term = ctx.quote(&ty)?;
    let value_term = ctx.quote(&value)?;
    let id = array.place(ctx)?;
    let place = ctx
        .cx()
        .store()
        .place(id)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    ctx.push_twin(HIDDEN, ty, Some(value), place)?;
    Ok((HIDDEN, ty_term, Some(place), value_term))
}

/// True for a memory operation that evaluation leaves stuck, such as a
/// runtime read of a cell whose twin is not full.
pub fn is_memory(value: &Value) -> bool {
    matches!(value, Value::Rigid(Head::Memory(_), _))
}

/// The level of the variable a value is, when it is one with no
/// eliminations: an argument that names a local of the caller.
pub fn variable_of(ctx: &mut Ctx, value: &Value) -> Elab<Option<Lvl>> {
    Ok(match ctx.force(value)? {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(level),
        _ => None,
    })
}

/// Fills the twin binders of a callee from the caller: the twin of the cell
/// of an argument that is a variable of the caller is the caller's twin of
/// that cell, and when that twin is `.Init(v)` the hidden value that makes
/// it full on entry is `v` (`lang.md` 2.10). A twin the caller has none of
/// stays for the unifier.
pub fn fill_twins(ctx: &mut Ctx, list: &[Binder], metas: &[Value], origin: Origin) -> Elab<()> {
    let init_id = ctx.cx().signature().builtins().init;
    for (at, binder) in list.iter().enumerate() {
        let Some(place) = binder.twin_of else {
            continue;
        };
        let Some(meta) = metas.get(at) else {
            continue;
        };
        // A twin another argument fixed already is still the caller's: a
        // fact about another cell given by name first does not make it one
        // (`lang.md` 2.10).
        // The twin of a pointee at some depth under a parameter: `.deref`
        // taken that many times.
        let mut through = 0u32;
        let mut walked = place;
        let ix = loop {
            match walked {
                Place::Val(inner) if through < crate::path::MAX_PATH => {
                    through += 1;
                    match ctx.cx().store().place(inner) {
                        Some(next) => walked = next,
                        None => break None,
                    }
                }
                Place::Cell(ix) => break Some(ix),
                _ => break None,
            }
        };
        let Some(ix) = ix else {
            continue;
        };
        let Some(owner) = at.checked_sub((ix.0 as usize).saturating_add(1)) else {
            continue;
        };
        let Some(arg) = metas.get(owner).cloned() else {
            continue;
        };
        let Some(twin) = caller_content(ctx, &arg, through)? else {
            continue;
        };
        ctx.unify(origin, meta, &twin)?;
        let full_on_entry = list
            .get(at.saturating_add(1))
            .is_some_and(|next| next.twin_of.is_none() && next.name == HIDDEN);
        if !full_on_entry {
            continue;
        }
        let Some(vals) = metas.get(at.saturating_add(1)).cloned() else {
            continue;
        };
        let Some((inside, hypothesis)) = full_of(ctx, &twin, init_id)? else {
            continue;
        };
        if matches!(ctx.force(&vals)?, Value::Flex(..)) {
            ctx.unify(origin, &vals, &inside)?;
        }
        // The caller's own hypothesis that the twin is full proves the
        // callee's, unless another argument gave that proof already.
        if let (Some(level), Some(proof)) = (hypothesis, metas.get(at.saturating_add(2)))
            && matches!(ctx.force(proof)?, Value::Flex(..))
        {
            ctx.unify(origin, proof, &Value::var(level))?;
        }
    }
    Ok(())
}

/// What the cell an argument hands over holds in the caller, `through`
/// steps of `.deref` under it: the twin the caller has of that cell. An
/// argument that is a variable is its own cell; one that is a lend is the
/// cell it lends, and a local lent that has no twin holds its own value,
/// full (`lang.md` 2.10 and 4.6).
fn caller_content(ctx: &mut Ctx, arg: &Value, through: u32) -> Elab<Option<Value>> {
    use lus_core::value::MemoryHead;
    let (mut place, lent) = match ctx.force(arg)? {
        // A string literal is a reader of static data, whose content is
        // never known: its twin is full of what a read of it gives
        // (`lang.md` 2.10 and 2.11).
        Value::Str(_) if through == 1 => {
            let Some(str_type) = ctx.cx().signature().builtins().str_type else {
                return Ok(None);
            };
            let ty = Value::Rigid(Head::Global(str_type), Vec::new());
            let read = MemoryHead::Read(PlaceValue::Static);
            let value = Value::Rigid(Head::Memory(Rc::new(read)), Vec::new());
            return Ok(Some(init(ctx, ty, value)?));
        }
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
            (PlaceValue::Cell(level), false)
        }
        Value::Rigid(Head::Memory(operation), spine) if spine.is_empty() => match &*operation {
            MemoryHead::Lend(_, place) => (place.clone(), true),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    // A lend is the cell it lends already: the first `.deref` is that cell.
    let steps = if lent {
        through.saturating_sub(1)
    } else {
        through
    };
    for _ in 0..steps {
        place = PlaceValue::Val(Rc::new(place));
    }
    if let Some(twin) = ctx.env().twin(&place) {
        return Ok(Some(twin.clone()));
    }
    // A variable that holds a lend is read through to the cell it lends,
    // the one its type names (`lang.md` 4.6).
    let place = crate::lends::through_lends(ctx, &place)?;
    if let Some(twin) = ctx.env().twin(&place) {
        return Ok(Some(twin.clone()));
    }
    if let PlaceValue::Cell(level) = place
        && let Some(local) = ctx.locals().iter().find(|local| local.level == level)
        && local.kind.binds()
    {
        let ty = local.ty.clone();
        // A binding holds its value: the environment reads the name as it.
        let value = match &local.kind {
            crate::ctx::LocalKind::Defined(value) => value.clone(),
            _ => Value::var(level),
        };
        return Ok(Some(init(ctx, ty, value)?));
    }
    Ok(None)
}

/// The value a twin is full of: `v` of `.Init(v)`, or, for a twin that is a
/// variable, `v` of a hypothesis in scope that says `Eq(twin, .Init(v))`,
/// the one a parameter full on entry has, with the level of that hypothesis.
fn full_of(
    ctx: &mut Ctx,
    twin: &Value,
    init_id: Option<lus_core::ids::CtorId>,
) -> Elab<Option<(Value, Option<Lvl>)>> {
    let inside = |value: &Value| match value {
        Value::Ctor(id, args) if Some(*id) == init_id => match &args[..] {
            [_, inside] => Some(inside.clone()),
            _ => None,
        },
        _ => None,
    };
    let forced = ctx.force(twin)?;
    if let Some(found) = inside(&forced) {
        return Ok(Some((found, None)));
    }
    // Any other twin, as the out twin a writer left, is full by the facts
    // in scope or not known full; the proof is then a hole of 3.2.
    let level = match &forced {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => *level,
        _ => {
            return Ok(crate::places::held_value(ctx, &forced)?.map(|value| (value, None)));
        }
    };
    let level = &level;
    let eq_id = ctx.cx().signature().builtins().eq;
    let types: Vec<(Lvl, Value)> = ctx
        .locals()
        .iter()
        .rev()
        // A binding of a hypothesis is a name for another one, which a
        // solution cannot name: the hypothesis itself is taken.
        .filter(|local| matches!(local.kind, crate::ctx::LocalKind::Bound))
        .map(|local| (local.level, local.ty.clone()))
        .collect();
    for (at, ty) in types {
        let Value::TypeCon(id, args) = ctx.force(&ty)? else {
            continue;
        };
        if Some(id) != eq_id {
            continue;
        }
        let (Some(left), Some(right)) = (args.get(1), args.get(2)) else {
            continue;
        };
        if matches!(ctx.force(left)?, Value::Rigid(Head::Var(found), ref spine) if found == *level && spine.is_empty())
        {
            let right = ctx.force(right)?;
            if let Some(found) = inside(&right) {
                return Ok(Some((found, Some(at))));
            }
        }
    }
    Ok(None)
}

/// A depth of [`stated_depths`] that stands for every depth: a statement
/// that goes through a field, whose depth in cells the text does not show.
pub const EVERY_DEPTH: u32 = u32::MAX;

/// The depths of `.deref` under the parameter `sym` whose content a binder
/// type of the list states: `sym.deref` or `sym[i]` is depth 1,
/// `sym.deref.deref` depth 2 (`lang.md` 2.10). A statement through a field
/// gives [`EVERY_DEPTH`].
pub fn stated_depths(
    ctx: &Ctx,
    sym: lus_syntax::intern::Symbol,
    list: &[lus_syntax::ast::Binder],
) -> Vec<u32> {
    let types: Vec<lus_syntax::ast::ExprId> = list.iter().map(|binder| binder.ty).collect();
    stated_depths_in(ctx, sym, &types)
}

/// The same, over written types: a result states the content a writer
/// leaves (`lang.md` 2.3).
pub fn stated_depths_in(
    ctx: &Ctx,
    sym: lus_syntax::intern::Symbol,
    types: &[lus_syntax::ast::ExprId],
) -> Vec<u32> {
    use lus_syntax::ast::{Expr, NodeId};
    let mut found = Vec::new();
    let Some(ast) = ctx.ast() else {
        return found;
    };
    let mut todo: Vec<NodeId> = types.iter().map(|ty| NodeId::Expr(*ty)).collect();
    // The walk is bounded by the size of the tree the parser made.
    let mut left = 1usize << 20;
    while let Some(node) = todo.pop() {
        left = left.saturating_sub(1);
        if left == 0 {
            found.push(EVERY_DEPTH);
            return found;
        }
        todo.extend(ast.children(node));
        let NodeId::Expr(expr) = node else {
            continue;
        };
        if !matches!(ast.expr(expr), Expr::Deref(_) | Expr::Index { .. }) {
            continue;
        }
        let mut depth = 0u32;
        let mut field = false;
        let mut at = expr;
        for _ in 0..crate::path::MAX_PATH {
            match ast.expr(at) {
                Expr::Deref(base) | Expr::Index { base, .. } => {
                    depth = depth.saturating_add(1);
                    at = *base;
                }
                Expr::Path { base, .. } => {
                    field = true;
                    at = *base;
                }
                Expr::Name(name) => {
                    if name.sym == sym {
                        found.push(if field { EVERY_DEPTH } else { depth });
                    }
                    break;
                }
                _ => break,
            }
        }
    }
    found.sort_unstable();
    found.dedup();
    found
}

/// The type of the innermost twin of the cell at a place: the type of its
/// binder, or `Content(T)` when the binder holds the value `T` inside the
/// full cell, as a state a loop carries a full cell by (`lang.md` 2.14).
pub fn twin_type_at(ctx: &Ctx, key: &PlaceValue) -> Elab<Option<Value>> {
    let Some((level, _, holds)) = ctx.env().twin_entry(key) else {
        return Ok(None);
    };
    let Some(ty) = ctx
        .locals()
        .iter()
        .find(|local| local.level == level)
        .map(|local| local.ty.clone())
    else {
        return Ok(None);
    };
    match holds {
        true => Ok(Some(content_type(ctx, ty)?)),
        false => Ok(Some(ty)),
    }
}
