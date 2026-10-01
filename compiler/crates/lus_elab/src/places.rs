//! Places from paths (`lang.md` 2.10, "Paths").
//!
//! A path is a variable followed by field, index and `.deref` steps. A path
//! that goes through a `Ptr`, or that indexes an array, names a cell in
//! memory: the steps become a core `Place`, and the path is read as a `Read`
//! of it where the program runs and as the twin of the cell in an erased
//! position. A field or an index step goes through a `Ptr` at any depth,
//! since a `Ptr` has no field of its own, so `.deref` is written only where
//! the whole cell is meant.
//!
//! A path that never leaves the variable's own value is a record path, which
//! `path.rs` and `opened.rs` read.

use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::ids::{Lvl, Name, Origin, PlaceId, TermId};
use lus_core::term::{LendKind, Place, Term};
use lus_core::value::{Args, Elim, Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Span;
use lus_syntax::ast::{Ast, Expr, ExprId};

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::path::MAX_PATH;
use lus_decide::cells::{ContentNames, Scope, full, full_cell};

/// One step of a place, read from the outside in.
#[derive(Clone, Debug)]
pub enum Step {
    /// The cell a `Ptr` in the place points to.
    Val,
    /// A field of the record the place holds, by its number and its name.
    Proj(u32, Name),
    /// A cell of the array the place holds, at the index: a `u64` or a
    /// `Nat`, as a value so that the place can be written at any depth; then
    /// the index as a `Nat`, which the content of the array is read at.
    Index(Value, Value),
}

/// A place by the level of its variable and its steps, so that it can be
/// written as a core `Place` at any depth under that variable.
#[derive(Clone, Debug)]
pub struct PlacePath {
    /// The variable the path starts at.
    pub head: Lvl,
    /// The steps, from the variable out.
    pub steps: Vec<Step>,
}

impl PlacePath {
    /// The place of the variable itself.
    pub fn of(head: Lvl) -> PlacePath {
        PlacePath {
            head,
            steps: Vec::new(),
        }
    }

    /// The same place with one more step.
    pub fn with(&self, step: Step) -> PlacePath {
        let mut steps = self.steps.clone();
        steps.push(step);
        PlacePath {
            head: self.head,
            steps,
        }
    }

    /// True when a step goes through a `Ptr` or into an array: the cell is in
    /// memory and has a twin, and is no part of the variable's own value.
    pub fn in_memory(&self) -> bool {
        self.steps
            .iter()
            .any(|step| matches!(step, Step::Val | Step::Index(..)))
    }

    /// The place as a core `Place` at the depth of the context.
    pub fn place(&self, ctx: &mut Ctx) -> Elab<PlaceId> {
        let depth = ctx.depth().0;
        let ix = depth
            .checked_sub(self.head.0.saturating_add(1))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let mut id = ctx
            .cx_mut()
            .store_mut()
            .add_place(Place::Cell(lus_core::ids::Ix(ix)));
        for step in &self.steps {
            let place = match step {
                Step::Val => Place::Val(id),
                Step::Proj(field, name) => Place::Proj(id, *field, *name),
                Step::Index(index, _) => Place::Index(id, ctx.quote(index)?),
            };
            id = ctx.cx_mut().store_mut().add_place(place);
        }
        Ok(id)
    }

    /// The place of the pointer this place is the pointee of, when its last
    /// step is a `Val`.
    pub fn pointer(&self) -> Option<PlacePath> {
        match self.steps.last() {
            Some(Step::Val) => {
                let mut steps = self.steps.clone();
                steps.pop();
                Some(PlacePath {
                    head: self.head,
                    steps,
                })
            }
            _ => None,
        }
    }

    /// The array this place is a cell of, and the index as a `Nat`, when
    /// its last step is an index.
    pub fn array(&self) -> Option<(PlacePath, Value)> {
        match self.steps.last() {
            Some(Step::Index(_, index)) => {
                let mut steps = self.steps.clone();
                steps.pop();
                Some((
                    PlacePath {
                        head: self.head,
                        steps,
                    },
                    index.clone(),
                ))
            }
            _ => None,
        }
    }
}

/// A path the program wrote, read as the cell it names.
#[derive(Clone, Debug)]
pub struct CellPath {
    /// The place.
    pub path: PlacePath,
    /// The type the cell holds.
    pub ty: Value,
    /// Where the path is written.
    pub origin: Origin,
    /// The name of the reader the path goes through, when it goes through
    /// one: its cell is read and never written (`lang.md` 4.6).
    pub reader: Option<String>,
}

/// What a type is to a step of a path.
enum Holder {
    /// `Ptr(T, ..)`, pointing to a `T`.
    Pointer(Value),
    /// `Array(T, n)`, `n` cells of `T`.
    Array(Value, Value),
    /// A lend, `Ref` or `Mut`, of a cell that holds a `T`.
    Lend(LendKind, Value),
    /// Anything else.
    Other,
}

/// What a type holds, forced.
fn holder(ctx: &mut Ctx, ty: &Value) -> Elab<Holder> {
    let ptr = ctx.cx().signature().builtins().ptr;
    Ok(match ctx.force(ty)? {
        Value::Array(parts) => Holder::Array(parts.0.clone(), parts.1.clone()),
        Value::Lent(kind, parts) => Holder::Lend(kind, parts.0.clone()),
        Value::Rigid(Head::Global(id), spine) if Some(id) == ptr => match spine.as_slice() {
            [Elim::App(args)] => match args.first() {
                Some(pointee) => Holder::Pointer(pointee.clone()),
                None => Holder::Other,
            },
            _ => Holder::Other,
        },
        _ => Holder::Other,
    })
}

/// The cell a pointer or a lend written as `expr` points to, and the type
/// it holds, when `expr` is a path to one (`lang.md` 2.10).
pub(crate) fn pointee_of(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<CellPath>> {
    let Some(found) = resolve(ctx, expr)? else {
        return Ok(None);
    };
    Ok(match holder(ctx, &found.ty)? {
        Holder::Pointer(pointee) | Holder::Lend(_, pointee) => Some(CellPath {
            path: found.path.with(Step::Val),
            ty: pointee,
            origin: found.origin,
            reader: found.reader,
        }),
        _ => None,
    })
}

/// The element type and the length of an array type, when it is one.
pub(crate) fn array_parts(ctx: &mut Ctx, ty: &Value) -> Elab<Option<(Value, Value)>> {
    Ok(match holder(ctx, ty)? {
        Holder::Array(elem, len) => Some((elem, len)),
        _ => None,
    })
}

/// The args of `Ptr` when a type is one: the pointee, the region and the
/// rest.
pub fn ptr_args(ctx: &mut Ctx, ty: &Value) -> Elab<Option<Args>> {
    let ptr = ctx.cx().signature().builtins().ptr;
    Ok(match ctx.force(ty)? {
        Value::Rigid(Head::Global(id), spine) if Some(id) == ptr => match spine.as_slice() {
            [Elim::App(args)] => Some(args.clone()),
            _ => None,
        },
        _ => None,
    })
}

/// True when an expression is a path whose steps name a cell in memory: it
/// goes through a `Ptr`, indexes an array, or writes `.deref`. The steps
/// are only looked at, not checked.
pub fn is_memory_form(ctx: &Ctx, expr: ExprId) -> bool {
    let mut at = expr;
    for _ in 0..MAX_PATH {
        match ctx.expr(at) {
            Expr::Deref(_) | Expr::Index { .. } => return true,
            Expr::Path { base, .. } => at = base,
            _ => return false,
        }
    }
    false
}

/// Reads a path as the cell it names, or `None` when the path is not a
/// variable of the context followed by steps: a module path, a global, a
/// call. A path that stays in the variable's own value is given too, with
/// no step that goes into memory.
pub fn resolve(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<CellPath>> {
    // Where an address is a value, a path is read by `memory.rs`.
    if crate::memory::addresses_are_values(ctx) {
        return Ok(None);
    }
    resolve_at(ctx, expr, 0)
}

fn resolve_at(ctx: &mut Ctx, expr: ExprId, depth: u32) -> Elab<Option<CellPath>> {
    if depth >= MAX_PATH {
        return Ok(None);
    }
    let next = depth.saturating_add(1);
    let origin = ctx.origin_of_expr(expr);
    match ctx.expr(expr) {
        Expr::Name(name) => {
            let Some(local) = ctx.lookup_local(name.sym).and_then(|at| ctx.local(at)) else {
                return Ok(None);
            };
            if !matches!(
                local.kind,
                crate::ctx::LocalKind::Bound | crate::ctx::LocalKind::Defined(_)
            ) {
                return Ok(None);
            }
            Ok(Some(CellPath {
                path: PlacePath::of(local.level),
                ty: local.ty.clone(),
                origin,
                reader: None,
            }))
        }
        Expr::Path { base, field } => {
            // `p.deref.f` names the cell `p.f` names: the step goes through
            // the pointer by itself (`lang.md` 2.10).
            if let Expr::Deref(inner) = ctx.expr(base)
                && let Some(found) = resolve_at(ctx, inner, next)?
                && let Holder::Pointer(_) | Holder::Lend(..) = holder(ctx, &found.ty)?
            {
                return Err(deref_before_a_step(ctx, inner, base, field.sym));
            }
            let Some(found) = resolve_at(ctx, base, next)? else {
                return Ok(None);
            };
            let found = through(ctx, found, expr)?;
            let content = content_value(ctx, &found.path)?;
            let chosen = crate::path::field_by_name(ctx, &found.ty, &content, field)?;
            Ok(Some(CellPath {
                path: found.path.with(Step::Proj(chosen.number, chosen.name)),
                ty: chosen.ty,
                origin,
                reader: found.reader,
            }))
        }
        Expr::Index { base, index } => {
            let Some(found) = resolve_at(ctx, base, next)? else {
                return Ok(None);
            };
            let found = through(ctx, found, expr)?;
            let Holder::Array(elem, len) = holder(ctx, &found.ty)? else {
                return Err(not_an_array(ctx, expr, &found.ty));
            };
            let (index_term, index_ty) = index_of(ctx, index)?;
            let index_value = ctx.eval(index_term)?;
            let number = crate::twins::nat_of(ctx, &index_value, &index_ty)?;
            owe_in_bounds(ctx, &number, &len, origin)?;
            Ok(Some(CellPath {
                path: found.path.with(Step::Index(index_value, number)),
                ty: elem,
                origin,
                reader: found.reader,
            }))
        }
        Expr::Deref(base) => {
            let Some(found) = resolve_at(ctx, base, next)? else {
                return Ok(None);
            };
            match holder(ctx, &found.ty)? {
                Holder::Pointer(pointee) => Ok(Some(CellPath {
                    path: found.path.with(Step::Val),
                    ty: pointee,
                    origin,
                    reader: found.reader,
                })),
                // The cell a lend points to is the place its type names; the
                // step is written as `Val` of the lend's own cell, and the
                // core reads it through the lend (`lang.md` 4.6).
                Holder::Lend(kind, content) => Ok(Some(CellPath {
                    reader: reader_of(ctx, kind, base, found.reader),
                    path: found.path.with(Step::Val),
                    ty: content,
                    origin,
                })),
                _ => Err(points_to_nothing(ctx, base, expr, &found.ty)),
            }
        }
        _ => Ok(None),
    }
}

/// A field or an index step goes through every `Ptr` first, at any depth,
/// since a `Ptr` has no field and no cell of its own (`lang.md` 2.10).
fn through(ctx: &mut Ctx, mut found: CellPath, at: ExprId) -> Elab<CellPath> {
    for _ in 0..MAX_PATH {
        match holder(ctx, &found.ty)? {
            Holder::Pointer(pointee) => {
                found = CellPath {
                    path: found.path.with(Step::Val),
                    ty: pointee,
                    origin: found.origin,
                    reader: found.reader,
                };
            }
            Holder::Lend(kind, content) => {
                found = CellPath {
                    reader: reader_of(ctx, kind, at, found.reader),
                    path: found.path.with(Step::Val),
                    ty: content,
                    origin: found.origin,
                };
            }
            _ => return Ok(found),
        }
    }
    Ok(found)
}

/// What the cell at a place holds, as an erased position reads it: the
/// variable's own value for a record path, and the read of the cell
/// otherwise, which is the value inside a full twin and stuck on any other.
/// The type of a later field of a record may depend on it.
pub fn content_value(ctx: &mut Ctx, path: &PlacePath) -> Elab<Value> {
    let term = erased_read(ctx, path, Origin::CHECKER)?;
    ctx.eval(term)
}

/// A read of the cell at a place in an erased position: the value it holds
/// (`lang.md` 2.10). A record path is the projection of the variable, and a
/// cell in memory is the `Read` of it, which the checker sees through a
/// full twin.
pub fn erased_read(ctx: &mut Ctx, path: &PlacePath, origin: Origin) -> Elab<TermId> {
    if !path.in_memory() {
        let depth = ctx.depth().0;
        let ix = depth
            .checked_sub(path.head.0.saturating_add(1))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let mut term = ctx.add(Term::Var(lus_core::ids::Ix(ix)), origin);
        for step in &path.steps {
            if let Step::Proj(field, name) = step {
                term = ctx.add(Term::Proj(term, *field, *name), origin);
            }
        }
        return Ok(term);
    }
    let place = path.place(ctx)?;
    Ok(ctx.add(Term::Read(place), origin))
}

/// The index of `x[i]` and its type: a `u64` where the program runs, and a
/// `u64` or a `Nat` in an erased position (`lang.md` 2.10).
fn index_of(ctx: &mut Ctx, index: ExprId) -> Elab<(TermId, Value)> {
    let u64_ty = crate::twins::u64_type(ctx)?;
    if let Some(found) = hidden_index(ctx, index)? {
        return Ok((found, u64_ty));
    }
    if ctx.position() == Position::Runtime || matches!(ctx.expr(index), Expr::Number(_)) {
        let term = crate::expr::check(ctx, index, &u64_ty)?;
        return Ok((term, u64_ty));
    }
    crate::expr::infer(ctx, index)
}

/// `x[i]` owes `Lt(nat(i), n)`, which the checker decides as a hole
/// (`lang.md` 2.10). A proof already in scope pays it: the statement the
/// index runs in bound one in front of it, or the program wrote one. What
/// no statement bound is bound after the statement.
fn owe_in_bounds(ctx: &mut Ctx, number: &Value, len: &Value, origin: Origin) -> Elab<()> {
    if has_bound(ctx, number, len)? {
        return Ok(());
    }
    let goal = crate::twins::lt(ctx, number, len)?;
    let was = ctx.set_position(Position::Erased);
    let made = ctx.hole(&goal, origin);
    ctx.set_position(was);
    let (proof, _) = made?;
    let proof = ctx.eval(proof)?;
    ctx.note_rebind(crate::twins::Rebind {
        name: Name(0),
        ty: goal,
        value: proof,
        place: None,
        branch: None,
        local: None,
        from: None,
    });
    Ok(())
}

/// True when a local in scope proves `Lt(number, len)`.
fn has_bound(ctx: &mut Ctx, number: &Value, len: &Value) -> Elab<bool> {
    let goal = crate::twins::lt(ctx, number, len)?;
    let at = ConvAt {
        depth: ctx.depth(),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let types: Vec<Value> = ctx.locals().iter().map(|local| local.ty.clone()).collect();
    for ty in types {
        let (cx, levels) = ctx.core_mut();
        if convert(cx, levels, at, &ty, &goal, &mut NoSolving)?.is_equal() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Binds, in front of what `body` makes, the proof `Lt(nat(i), n)` of each
/// index `x[i]` under `roots` that no proof in scope pays yet: an index runs
/// only where its bound is in scope (`lang.md` 2.10), so a statement that
/// reads, writes or lends `x[i]` stands under it. Each proof is a hole the
/// checker decides, and an erased `Let`.
///
/// An index that is a name, a number or an operator bound in front of the
/// statement is read the same before the statement and inside it. Any
/// other index runs first, bound to a hidden local in front of the
/// statement, and the index is that local (`lang.md` 2.10 and 2.12).
pub fn bounds_before(
    ctx: &mut Ctx,
    roots: &[ExprId],
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    // Where an address is a value, an index owes its bound to the call of
    // `memory.lus` it stands for.
    if crate::memory::addresses_are_values(ctx) {
        return body(ctx);
    }
    let Some(ast) = ctx.ast() else {
        return body(ctx);
    };
    let mut found = Vec::new();
    for root in roots {
        indices(ast, *root, &mut found);
    }
    bind_bounds(ctx, &found, origin, body)
}

/// The bounds of `found`, in order, each in scope for the ones after it.
fn bind_bounds(
    ctx: &mut Ctx,
    found: &[ExprId],
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some((&first, rest)) = found.split_first() else {
        return body(ctx);
    };
    if let Some(index) = index_to_hide(ctx, first)
        && let Some(hidden) = hide_index(ctx, index)?
    {
        return hidden.bind(ctx, index, origin, &mut |ctx| {
            bind_bounds(ctx, found, origin, body)
        });
    }
    // Whatever cannot be resolved here is reported by the statement itself,
    // where it is elaborated for good.
    let before = ctx.rebinds_len();
    let bound = bound_of(ctx, first).unwrap_or(None);
    ctx.take_rebinds(before);
    match bound {
        Some(rebind) => crate::twins::bind_rebinds(ctx, vec![rebind], origin, &mut |ctx| {
            bind_bounds(ctx, rest, origin, body)
        }),
        None => bind_bounds(ctx, rest, origin, body),
    }
}

/// The proof one index owes, as the erased binding that holds it, or `None`
/// when a proof is in scope already or the index is not one read the same
/// before its statement.
fn bound_of(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<crate::twins::Rebind>> {
    let Expr::Index { base, index } = ctx.expr(expr) else {
        return Ok(None);
    };
    if !is_plain(ctx, index) {
        return Ok(None);
    }
    let Some(found) = resolve(ctx, base)? else {
        return Ok(None);
    };
    let found = through(ctx, found, expr)?;
    let Holder::Array(_, len) = holder(ctx, &found.ty)? else {
        return Ok(None);
    };
    let (index_term, index_ty) = index_of(ctx, index)?;
    let index_value = ctx.eval(index_term)?;
    let number = crate::twins::nat_of(ctx, &index_value, &index_ty)?;
    if has_bound(ctx, &number, &len)? {
        return Ok(None);
    }
    let goal = crate::twins::lt(ctx, &number, &len)?;
    let origin = ctx.origin_of_expr(expr);
    let was = ctx.set_position(Position::Erased);
    let made = ctx.hole(&goal, origin);
    ctx.set_position(was);
    let (proof, _) = made?;
    let proof = ctx.eval(proof)?;
    Ok(Some(crate::twins::Rebind {
        name: crate::twins::HIDDEN,
        ty: goal,
        value: proof,
        place: None,
        branch: None,
        local: None,
        from: None,
    }))
}

/// Whether an index is read the same before its statement and inside it: a
/// name, a number, or an expression bound in front of the statement.
fn is_plain(ctx: &Ctx, index: ExprId) -> bool {
    matches!(ctx.expr(index), Expr::Name(_) | Expr::Number(_)) || ctx.operator(index).is_some()
}

/// The index of `x[i]` that is not plain and so is bound to a hidden `let`
/// in front of its statement, so that its bound can stand there too
/// (`lang.md` 2.10). An operator is bound by its hoist point, and a type
/// has no statement to bind in front of.
fn index_to_hide(ctx: &Ctx, expr: ExprId) -> Option<ExprId> {
    let Expr::Index { index, .. } = ctx.expr(expr) else {
        return None;
    };
    if is_plain(ctx, index)
        || matches!(ctx.expr(index), Expr::Binary { .. })
        || ctx.position() != Position::Runtime
    {
        return None;
    }
    Some(index)
}

/// The value of an index bound in front of its statement, as the local
/// that holds it.
fn hidden_index(ctx: &mut Ctx, index: ExprId) -> Elab<Option<TermId>> {
    if matches!(ctx.expr(index), Expr::Binary { .. }) {
        return Ok(None);
    }
    let Some(level) = ctx.operator(index) else {
        return Ok(None);
    };
    let at = ctx
        .locals()
        .iter()
        .position(|local| local.kind.binds() && local.level == level)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let origin = ctx.origin_of_expr(index);
    let (term, _) = ctx.local_use(at, origin)?;
    Ok(Some(term))
}

/// An index elaborated in front of its statement: its term and its value.
struct HiddenIndex {
    term: TermId,
    value: Value,
    ty: Value,
}

impl HiddenIndex {
    /// Binds the index to a hidden `let` that runs, around what `body`
    /// makes, where every use of the index is that `let`'s variable.
    fn bind(
        self,
        ctx: &mut Ctx,
        index: ExprId,
        origin: Origin,
        body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
    ) -> Elab<TermId> {
        let ty = ctx.quote(&self.ty)?;
        let table = ctx.swap_operators(std::collections::BTreeMap::new());
        ctx.swap_operators(table.clone());
        let here = ctx.locals_len();
        let level = ctx.push_defined(None, crate::twins::HIDDEN, self.ty, self.value);
        ctx.set_operator(index, level);
        let made = body(ctx);
        ctx.truncate_locals(here);
        ctx.swap_operators(table);
        let rest = made?;
        let id = ctx.cx_mut().store_mut().add_let(lus_core::term::LetData {
            name: crate::twins::HIDDEN,
            ty,
            written: lus_core::term::Written::None,
            twin_of: None,
            value: self.term,
            body: rest,
        });
        Ok(ctx.add(Term::Let(id), origin))
    }
}

/// Elaborates an index in front of its statement, or `None` when it cannot
/// stand there: it fails, or it changes a cell, which has to happen in the
/// order the statement runs. The statement then elaborates it where it is
/// written and reports what is wrong.
fn hide_index(ctx: &mut Ctx, index: ExprId) -> Elab<Option<HiddenIndex>> {
    let ty = crate::twins::u64_type(ctx)?;
    let start = ctx.checkpoint();
    let before = ctx.rebinds_len();
    let made = crate::expr::check(ctx, index, &ty);
    let changed = ctx.take_rebinds(before);
    let term = match made {
        Ok(term) if changed.is_empty() => term,
        _ => {
            ctx.rewind(start);
            return Ok(None);
        }
    };
    let value = ctx.eval(term)?;
    Ok(Some(HiddenIndex { term, value, ty }))
}

/// The index expressions a statement runs, inner ones before the ones
/// around them. The walk stops where `hoist.rs` stops: at a nested block
/// with statements, a branch body, a function and a type, which stand in
/// scopes of their own.
fn indices(ast: &Ast, expr: ExprId, found: &mut Vec<ExprId>) {
    match *ast.expr(expr) {
        Expr::Index { base, index } => {
            indices(ast, base, found);
            indices(ast, index, found);
            found.push(expr);
        }
        Expr::Path { base, .. } | Expr::Deref(base) | Expr::Ref(base) => {
            indices(ast, base, found);
        }
        Expr::Mut { inner } => indices(ast, inner, found),
        Expr::Binary { lhs, rhs, .. } => {
            indices(ast, lhs, found);
            indices(ast, rhs, found);
        }
        Expr::Call { head, args } => {
            indices(ast, head, found);
            for arg in ast.args(args) {
                indices(ast, arg.value, found);
            }
        }
        Expr::Tuple(elems) => {
            for elem in ast.args(elems) {
                indices(ast, elem.value, found);
            }
        }
        Expr::List(items) => {
            for item in ast.expr_list(items) {
                indices(ast, *item, found);
            }
        }
        Expr::Repeat { value, .. } => indices(ast, value, found),
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if stmts.is_empty() => indices(ast, tail, found),
        Expr::Match { scrutinee, .. } => indices(ast, scrutinee, found),
        Expr::Loop(id) => {
            if let Some(data) = ast.loop_data(id) {
                for state in ast.loop_states(data.states) {
                    if let Some(start) = state.start {
                        indices(ast, start, found);
                    }
                }
            }
        }
        _ => {}
    }
}

/// The reader a step goes through, when it goes through one: the first
/// one met stays, so that the error of a write names it.
fn reader_of(ctx: &Ctx, kind: LendKind, at: ExprId, before: Option<String>) -> Option<String> {
    match (before, kind) {
        (Some(found), _) => Some(found),
        (None, LendKind::Ref) => Some(root_text(ctx, at)),
        (None, LendKind::Mut) => None,
    }
}

/// The text of the variable a path starts at.
fn root_text(ctx: &Ctx, expr: ExprId) -> String {
    let mut at = expr;
    for _ in 0..MAX_PATH {
        match ctx.expr(at) {
            Expr::Name(name) => return ctx.text(name.sym).to_string(),
            Expr::Path { base, .. } | Expr::Deref(base) | Expr::Index { base, .. } => at = base,
            _ => break,
        }
    }
    text_of(ctx, expr)
}

/// The span of the word `deref` of `base.deref`.
fn deref_word(ctx: &Ctx, deref: ExprId) -> Span {
    crate::path::deref_span(ctx.ast().map_or(Span::empty(0), |ast| ast.expr_span(deref)))
}

/// The text of the path an expression is, for a message.
pub(crate) fn text_of(ctx: &Ctx, expr: ExprId) -> String {
    let mut parts = Vec::new();
    let mut at = expr;
    for _ in 0..MAX_PATH {
        match ctx.expr(at) {
            Expr::Name(name) => {
                parts.push(ctx.text(name.sym).to_string());
                break;
            }
            Expr::Path { base, field } => {
                parts.push(format!(".{}", ctx.text(field.sym)));
                at = base;
            }
            Expr::Deref(base) => {
                parts.push(".deref".to_string());
                at = base;
            }
            Expr::Index { base, .. } => {
                parts.push("[..]".to_string());
                at = base;
            }
            _ => {
                parts.push("this".to_string());
                break;
            }
        }
    }
    parts.reverse();
    parts.concat()
}

/// LUS2011: `p.deref.f` where `p.f` names the cell.
fn deref_before_a_step(
    ctx: &mut Ctx,
    pointer: ExprId,
    deref: ExprId,
    field: lus_syntax::intern::Symbol,
) -> ElabError {
    let loc = ctx.loc_of_span(deref_word(ctx, deref));
    let path = text_of(ctx, pointer);
    let field = ctx.text(field).to_string();
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            format!("write `{path}.{field}`: the step goes through the pointer"),
        )
        .with_data("name", Data::str("deref".to_string())),
    )
}

/// LUS2011: `.deref` on what is neither a `Ptr` nor a lend.
fn points_to_nothing(ctx: &mut Ctx, base: ExprId, deref: ExprId, ty: &Value) -> ElabError {
    let loc = ctx.loc_of_span(deref_word(ctx, deref));
    let path = text_of(ctx, base);
    let names = ctx.names();
    let shown = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            format!("`{path}` points to nothing: its type is `{shown}`"),
        )
        .with_data("name", Data::str("deref".to_string()))
        .with_data("type", Data::str(shown)),
    )
}

/// LUS2011 for an index step on what is no array.
fn not_an_array(ctx: &mut Ctx, at: ExprId, ty: &Value) -> ElabError {
    let loc = ctx.expr_loc(at);
    let names = ctx.names();
    let shown = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            format!("this value has no cells to index: its type is `{shown}`"),
        )
        .with_data("type", Data::str(shown)),
    )
}

/// A path that names a cell in memory, read: a `Read` of the cell where the
/// program runs, and its twin in an erased position (`lang.md` 2.10). A path
/// that stays in its variable's own value is `None`, for `path.rs`.
pub fn read_path(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<(TermId, Value)>> {
    let Some(found) = resolve(ctx, expr)? else {
        return Ok(None);
    };
    if !found.path.in_memory() {
        return Ok(None);
    }
    let key = crate::twins::place_value(&found.path);
    ctx.read_of_cell(&key, found.origin, false)?;
    if ctx.position() == Position::Runtime {
        return runtime_read(ctx, &found).map(Some);
    }
    erased_content(ctx, &found).map(Some)
}

/// A runtime read of a cell. A content of class `1` moves out, and the twin
/// is `.Uninit` after it (`lang.md` 2.10).
pub(crate) fn runtime_read(ctx: &mut Ctx, found: &CellPath) -> Elab<(TermId, Value)> {
    if let Some(text) = crate::cells::empty_here(ctx, &found.path)? {
        return Err(ElabError::of(
            Diagnostic::new(
                codes::CELL_NOT_FULL,
                ctx.loc(found.origin),
                format!("`{text}` is uninit here: it was moved out, or never written"),
            )
            .with_data("cell", Data::str(text)),
        ));
    }
    let place = found.path.place(ctx)?;
    let term = ctx.add(Term::Read(place), found.origin);
    let class = crate::roles::class_here(ctx, &found.ty)?;
    if class == lus_core::class::Class4::One
        && matches!(found.path.steps.last(), Some(Step::Proj(..)))
    {
        // A `1` field moved out of a record in memory leaves that field
        // alone `.Uninit`: a twin of the field's own cell, newer than the
        // record's (`lang.md` 2.10, "A record in memory").
        let value = crate::twins::uninit(ctx, found.ty.clone())?;
        let ty = crate::twins::content_type(ctx, found.ty.clone())?;
        ctx.note_rebind(crate::twins::Rebind {
            name: crate::twins::HIDDEN,
            ty,
            value,
            place: Some(found.path.clone()),
            branch: None,
            local: None,
            from: None,
        });
        return Ok((term, found.ty.clone()));
    }
    if class == lus_core::class::Class4::One {
        crate::twins::note_emptied(ctx, &found.path, &found.ty)?;
    }
    Ok((term, found.ty.clone()))
}

/// What a path to a cell in memory is in an erased position: `p.deref` is
/// the twin of the pointee, a `Content(T)`; `x[i]` is `content_at(twin,
/// nat(i))`; a field of a pointee is the field of the value in its full
/// twin (`lang.md` 2.10).
fn erased_content(ctx: &mut Ctx, found: &CellPath) -> Elab<(TermId, Value)> {
    let origin = found.origin;
    if let Some(pointer) = found.path.pointer() {
        let twinned = crate::twins::twin_kind(ctx, &found.ty)?;
        let place = pointer.place(ctx)?;
        let term = ctx.add(Term::Val(place), origin);
        return Ok((term, twinned.twin_type(ctx)?));
    }
    if let Some((array, number)) = found.path.array() {
        let twin = crate::twins::array_twin(ctx, &array, origin)?;
        let content = crate::twins::content_at(ctx, found.ty.clone(), twin, number)?;
        let term = ctx.quote(&content)?;
        let ty = crate::twins::content_type(ctx, found.ty.clone())?;
        return Ok((term, ty));
    }
    let term = erased_field(ctx, &found.path, origin)?;
    Ok((term, found.ty.clone()))
}

/// `mut path = e;` on a cell in memory: the `Write` of the value, of type
/// `Unit`, with the twin rebound after the statement (`lang.md` 2.10): the
/// pointee to `.Init(e)`, an array to `update(twin, nat(i), .Init(e))`, a
/// record in memory to the record with the field replaced.
pub fn write_cell(ctx: &mut Ctx, target: &CellPath, value: ExprId) -> Elab<TermId> {
    under_a_field(ctx, &target.path, target.origin)?;
    // The cell of a writer takes the type it promised too: the type of a
    // cell follows its writes, and the promise is what it ends with
    // (`lang.md` 4.6).
    let promised = crate::writers::promised(ctx, &target.path)?;
    let checkpoint = ctx.checkpoint();
    let marks = ctx.changes_mark();
    let (first, second) = match promised {
        Some(promised) => (promised, Some(target.ty.clone())),
        None => (target.ty.clone(), None),
    };
    let (written, ty) = match crate::expr::check(ctx, value, &first) {
        Ok(written) => (written, first),
        Err(ElabError::Mismatch(mismatch)) => {
            let Some(second) = second else {
                return Err(ElabError::Mismatch(mismatch));
            };
            ctx.rewind(checkpoint);
            ctx.changes_back(marks);
            (crate::expr::check(ctx, value, &second)?, second)
        }
        Err(error) => return Err(error),
    };
    let written_value = ctx.eval(written)?;
    let place = target.path.place(ctx)?;
    let term = ctx.add(Term::Write(place, written), target.origin);
    rebind_written(ctx, &target.path, &ty, written_value, target.origin)?;
    Ok(term)
}

/// A write under a field of a record in memory, `mut x.f[i] = e` or `mut
/// x.f.deref = e`, is a write to `f` for the fields after it: one whose type
/// mentions `f` is LUS4007 (`lang.md` 2.10).
fn under_a_field(ctx: &mut Ctx, path: &PlacePath, origin: Origin) -> Elab<()> {
    for (at, step) in path.steps.iter().enumerate() {
        let Step::Proj(field, _) = step else {
            continue;
        };
        // Only a cell under the field, through a pointer or an index, is
        // written without the field itself.
        let deeper = path.steps.get(at + 1..).unwrap_or_default();
        if !deeper
            .iter()
            .any(|step| matches!(step, Step::Val | Step::Index(..)))
        {
            continue;
        }
        let parent = PlacePath {
            head: path.head,
            steps: path.steps.get(..at).unwrap_or_default().to_vec(),
        };
        if !parent.in_memory() {
            continue;
        }
        let record_ty = parent_type(ctx, &parent)?;
        let old = content_value(ctx, &parent)?;
        // The field stands for a value nothing else is, so a later field
        // that mentions it reads another type.
        let fresh = Value::var(Lvl(ctx.depth().0.saturating_add(1 << 20)));
        let Ok(mut new) = replaced(ctx, &record_ty, &old, *field, fresh, origin) else {
            continue;
        };
        // What the field points to is the hidden twin field after it, when
        // a later field states it (`lang.md` 2.10).
        if twin_field_after(ctx, &record_ty, *field)
            && let Value::Ctor(ctor, args) = &new
        {
            let content = Value::var(Lvl(ctx.depth().0.saturating_add((1 << 20) + 1)));
            let mut args = args.to_vec();
            let at = args
                .len()
                .saturating_sub(field_count(ctx, *ctor))
                .saturating_add(*field as usize + 1);
            if let Some(slot) = args.get_mut(at) {
                *slot = content;
            }
            new = Value::Ctor(*ctor, std::rc::Rc::from(args));
        }
        if let Some(later) =
            crate::cells::breaks_a_later_field(ctx, &record_ty, &old, &new, *field)?
        {
            let at_field = PlacePath {
                head: path.head,
                steps: path.steps.get(..=at).unwrap_or_default().to_vec(),
            };
            return Err(breaks(ctx, &parent, &at_field, later, origin));
        }
    }
    Ok(())
}

/// How many fields a constructor has.
fn field_count(ctx: &Ctx, ctor: lus_core::ids::CtorId) -> usize {
    ctx.cx().signature().ctor(ctor).map_or(0, |decl| {
        ctx.cx().store().telescope_len(decl.fields) as usize
    })
}

/// Whether the field after `field` of a record type is the hidden twin of
/// what `field` points to.
fn twin_field_after(ctx: &mut Ctx, record_ty: &Value, field: u32) -> bool {
    let Ok(Value::TypeCon(type_con, _)) = ctx.force(record_ty) else {
        return false;
    };
    let Some(ctor) = crate::path::the_one_constructor(ctx, type_con) else {
        return false;
    };
    let Some(fields) = ctx.cx().signature().ctor(ctor).map(|decl| decl.fields) else {
        return false;
    };
    ctx.cx()
        .store()
        .telescope(fields)
        .and_then(|binders| binders.get(field as usize + 1).copied())
        .is_some_and(|binder| binder.twin_of.is_some())
}

/// LUS4007: "`buf_ok` depends on `buf`: take `vector` apart".
fn breaks(
    ctx: &mut Ctx,
    parent: &PlacePath,
    field: &PlacePath,
    later: lus_core::ids::Name,
    origin: Origin,
) -> ElabError {
    let written = ctx.text_of_place(&crate::twins::place_value(field));
    let whole = ctx.text_of_place(&crate::twins::place_value(parent));
    let later = ctx.text_of(later);
    let field_text = written
        .as_deref()
        .and_then(|text| text.rsplit('.').next())
        .unwrap_or("the field")
        .to_string();
    let whole = whole.unwrap_or_else(|| "the record".to_string());
    let whole = whole.strip_suffix(".deref").unwrap_or(&whole).to_string();
    ElabError::of(
        Diagnostic::new(
            codes::WRITE_BREAKS_A_LATER_FIELD,
            ctx.loc(origin),
            format!("`{later}` depends on `{field_text}`: take `{whole}` apart"),
        )
        .with_data("field", Data::str(later)),
    )
}

/// Notes the twin a write of `value` into the cell at `path` leaves.
fn rebind_written(
    ctx: &mut Ctx,
    path: &PlacePath,
    ty: &Value,
    value: Value,
    origin: Origin,
) -> Elab<()> {
    use crate::twins::{HIDDEN, Rebind, Twinned};
    if path.pointer().is_some() {
        let twinned = crate::twins::twin_kind(ctx, ty)?;
        let (twin_ty, content) = match &twinned {
            Twinned::One(elem) => (
                twinned.twin_type(ctx)?,
                crate::twins::init(ctx, elem.clone(), value)?,
            ),
            Twinned::Many(elem) => (
                twinned.twin_type(ctx)?,
                crate::twins::contents(ctx, elem.clone(), value)?,
            ),
        };
        ctx.note_rebind(Rebind {
            name: HIDDEN,
            ty: twin_ty,
            value: content,
            place: Some(path.clone()),
            branch: None,
            local: None,
            from: None,
        });
        return Ok(());
    }
    if let Some((array, number)) = path.array() {
        let twin = crate::twins::array_twin(ctx, &array, origin)?;
        let full = crate::twins::init(ctx, ty.clone(), value)?;
        let content = crate::twins::update(ctx, ty.clone(), twin, number, full)?;
        let twin_ty = Twinned::Many(ty.clone()).twin_type(ctx)?;
        ctx.note_rebind(Rebind {
            name: HIDDEN,
            ty: twin_ty,
            value: content,
            place: Some(array),
            branch: None,
            local: None,
            from: None,
        });
        return Ok(());
    }
    // A field of a record in memory: the record it is in holds the same
    // record with that field replaced. Whether the later fields are still
    // well typed is the content discipline's (`lang.md` 2.10).
    let mut steps = path.steps.clone();
    let Some(Step::Proj(field, _)) = steps.pop() else {
        return Err(ElabError::not_built_yet(
            ctx.loc(origin),
            "a write to this place",
        ));
    };
    let parent = PlacePath {
        head: path.head,
        steps,
    };
    // The other fields of the record are read as they are here.
    ctx.read_of_cell(&crate::twins::place_value(&parent), origin, true)?;
    let what = match record_is_full(ctx, &parent)? {
        Fullness::Full => None,
        Fullness::Empty => Some("a write to a field of a record cell that is `.Uninit`"),
        Fullness::Unknown => Some("a write to a field of a record cell not decided full"),
    };
    if let Some(what) = what {
        return Err(ElabError::of(Diagnostic::new(
            codes::CELL_NOT_FULL,
            ctx.loc(origin),
            format!("{what}: write the record whole"),
        )));
    }
    let record_ty = parent_type(ctx, &parent)?;
    let old = content_value(ctx, &parent)?;
    let record = replaced(ctx, &record_ty, &old, field, value, origin)?;
    // The fields after it stay well typed, or the record is taken apart
    // (`lang.md` 2.10, LUS4007).
    if let Some(later) = crate::cells::breaks_a_later_field(ctx, &record_ty, &old, &record, field)?
    {
        return Err(breaks(ctx, &parent, path, later, origin));
    }
    rebind_written(ctx, &parent, &record_ty, record, origin)
}

/// Whether the cell at a place, or the record cell whose field it is,
/// still has the twin a parameter gave it on entry: one of `hidden`.
fn as_on_entry(ctx: &Ctx, path: &PlacePath, hidden: &[Lvl]) -> bool {
    let mut holder = path.clone();
    loop {
        if let Some(twin) = crate::twins::twin_now(ctx, &holder) {
            return matches!(twin, Value::Rigid(Head::Var(level), spine)
                if spine.is_empty() && hidden.contains(&level));
        }
        match holder.steps.last() {
            Some(Step::Proj(..)) => {
                holder.steps.pop();
            }
            _ => return false,
        }
    }
}

/// What is known of a record cell a field write goes into.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fullness {
    /// Full: the other fields are there.
    Full,
    /// `.Uninit` for sure.
    Empty,
    /// Neither is decided.
    Unknown,
}

/// Whether the record cell at a place is full, as 3.2 decides it on its
/// twin with the facts in scope (`lang.md` 2.10): a write to one of its
/// fields keeps the others, which have to be there. A cell of an array is
/// read off the array's twin at its index. A cell with no twin is full only
/// as a parameter's pointee whose content no fact states. A place that is
/// itself a field is checked at the cell that holds it.
fn record_is_full(ctx: &mut Ctx, parent: &PlacePath) -> Elab<Fullness> {
    let (twin, index) = if parent.pointer().is_some() {
        match crate::twins::twin_now(ctx, parent) {
            Some(twin) => (twin, None),
            None => return full_on_entry(ctx, parent),
        }
    } else if let Some((array, index)) = parent.array() {
        match crate::twins::twin_now(ctx, &array) {
            Some(twin) => (twin, Some(index)),
            None => return full_on_entry(ctx, &array),
        }
    } else {
        return Ok(Fullness::Full);
    };
    if let Some(index) = &index
        && crate::twins::element_full(ctx, &twin, index)?
    {
        return Ok(Fullness::Full);
    }
    let Some(names) = ContentNames::from_builtins(ctx.cx().signature().builtins()) else {
        return Ok(Fullness::Unknown);
    };
    let facts = facts_in_scope(ctx)?;
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    let mut scope = Scope::new(cx, &names, levels, &mut locals, &facts)?;
    let found = match (&twin, &index) {
        (twin, None) => full_cell(cx, &mut scope, twin)?,
        (twin, Some(index)) => full(cx, &mut scope, twin, index)?,
    };
    if found.is_some() {
        return Ok(Fullness::Full);
    }
    let content = match (twin, index) {
        (twin, None) => twin,
        (twin, Some(index)) => {
            let elem = parent_type(ctx, parent)?;
            crate::twins::content_at(ctx, elem, twin, index)?
        }
    };
    let uninit = ctx.cx().signature().builtins().uninit;
    Ok(match ctx.force(&content)? {
        Value::Ctor(ctor, _) if Some(ctor) == uninit => Fullness::Empty,
        _ => Fullness::Unknown,
    })
}

/// The value a content of one cell holds when 3.2 decides it full with the
/// facts in scope: `v` of `.Init(v)` by its shape, or by the steps and the
/// closure of `lus_decide` (`lang.md` 2.10 and 3.2). `None` when it is not
/// decided full.
pub(crate) fn held_value(ctx: &mut Ctx, content: &Value) -> Elab<Option<Value>> {
    let init = ctx.cx().signature().builtins().init;
    if let Value::Ctor(ctor, args) = ctx.force(content)?
        && Some(ctor) == init
        && let [_, value] = args.as_ref()
    {
        return Ok(Some(value.clone()));
    }
    let Some(names) = ContentNames::from_builtins(ctx.cx().signature().builtins()) else {
        return Ok(None);
    };
    let facts = facts_in_scope(ctx)?;
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    let mut scope = Scope::new(cx, &names, levels, &mut locals, &facts)?;
    Ok(full_cell(cx, &mut scope, content)?.map(|(value, _)| value))
}

/// A cell with no twin in scope (`lang.md` 2.10): full when it is the
/// pointee, at any depth, of a parameter, no fact states the content at
/// that depth, and every pointer on the way still holds what it held on
/// entry.
fn full_on_entry(ctx: &mut Ctx, path: &PlacePath) -> Elab<Fullness> {
    let Some(param) = ctx.locals().iter().find(|local| local.level == path.head) else {
        return Ok(Fullness::Unknown);
    };
    let Some(stated) = param.stated.clone() else {
        return Ok(Fullness::Unknown);
    };
    // The hidden binders the signature put after the parameter.
    let hidden: Vec<Lvl> = ctx
        .locals()
        .iter()
        .skip_while(|local| local.level != path.head)
        .skip(1)
        .take_while(|local| local.sym.is_none() && local.stated.is_none())
        .filter(|local| local.twin_of.is_some())
        .map(|local| local.level)
        .collect();
    let mut depth = 0u32;
    let mut walked = PlacePath::of(path.head);
    for step in &path.steps {
        if let Step::Val = step {
            depth += 1;
            // The pointer this step goes through is the cell walked so
            // far, or a field of it: the twin that holds it has to be the
            // one it had on entry.
            if depth > 1 && !as_on_entry(ctx, &walked, &hidden) {
                return Ok(Fullness::Unknown);
            }
        }
        walked = walked.with(step.clone());
    }
    if stated.contains(&depth) || stated.contains(&crate::twins::EVERY_DEPTH) {
        return Ok(Fullness::Unknown);
    }
    Ok(Fullness::Full)
}

/// Every local whose type is an `Eq`, as its variable and that type: the
/// hypotheses 3.2 reads.
pub(crate) fn facts_in_scope(ctx: &mut Ctx) -> Elab<Vec<(TermId, Value)>> {
    let Some(eq) = ctx.cx().signature().builtins().eq else {
        return Ok(Vec::new());
    };
    let depth = ctx.depth();
    let locals: Vec<(Lvl, Value)> = ctx
        .locals()
        .iter()
        .filter(|local| {
            matches!(
                local.kind,
                crate::ctx::LocalKind::Bound | crate::ctx::LocalKind::Defined(_)
            )
        })
        .map(|local| (local.level, local.ty.clone()))
        .collect();
    let mut facts = Vec::new();
    for (level, ty) in locals {
        let forced = ctx.force(&ty)?;
        if !matches!(&forced, Value::TypeCon(found, _) if *found == eq) {
            continue;
        }
        let Some(ix) = level.to_index(depth) else {
            continue;
        };
        let term = ctx.add(Term::Var(ix), Origin::CHECKER);
        facts.push((term, forced));
    }
    Ok(facts)
}

/// The type the cell at a place holds, read off its variable and its steps.
fn parent_type(ctx: &mut Ctx, path: &PlacePath) -> Elab<Value> {
    let Some(local) = ctx.locals().iter().find(|local| local.level == path.head) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut ty = local.ty.clone();
    let mut walked = PlacePath::of(path.head);
    for step in &path.steps {
        ty = match step {
            Step::Val => match holder(ctx, &ty)? {
                Holder::Pointer(pointee) | Holder::Lend(_, pointee) => pointee,
                _ => return Err(ElabError::Core(CoreError::Malformed)),
            },
            Step::Index(..) => match holder(ctx, &ty)? {
                Holder::Array(elem, _) => elem,
                _ => return Err(ElabError::Core(CoreError::Malformed)),
            },
            Step::Proj(field, _) => {
                let content = content_value(ctx, &walked)?;
                let forced = ctx.force(&ty)?;
                let fields = crate::path::fields_of(ctx, &forced, &content)?
                    .ok_or(ElabError::Core(CoreError::Malformed))?;
                fields
                    .into_iter()
                    .find(|found| found.number == *field)
                    .map(|found| found.ty)
                    .ok_or(ElabError::Core(CoreError::Malformed))?
            }
        };
        walked = walked.with(step.clone());
    }
    Ok(ty)
}

/// The record of a type with one constructor, with one field replaced and
/// every other one read off the old record.
fn replaced(
    ctx: &mut Ctx,
    ty: &Value,
    old: &Value,
    field: u32,
    value: Value,
    origin: Origin,
) -> Elab<Value> {
    let Value::TypeCon(type_con, params) = ctx.force(ty)? else {
        return Err(ElabError::not_built_yet(
            ctx.loc(origin),
            "a write to a field of a tuple in memory",
        ));
    };
    let ctor = crate::path::the_one_constructor(ctx, type_con)
        .ok_or(ElabError::Core(CoreError::Malformed))?;
    let fields = ctx
        .cx()
        .signature()
        .ctor(ctor)
        .map(|decl| decl.fields)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let binders = ctx
        .cx()
        .store()
        .telescope(fields)
        .ok_or(ElabError::Core(CoreError::BadId))?
        .to_vec();
    let mut args: Vec<Value> = params.iter().cloned().collect();
    let old_term = ctx.quote(old)?;
    for (at, binder) in binders.iter().enumerate() {
        let number = u32::try_from(at).map_err(|_| ElabError::Core(CoreError::Malformed))?;
        if number == field {
            args.push(value.clone());
            continue;
        }
        let proj = ctx.add(Term::Proj(old_term, number, binder.name), origin);
        args.push(ctx.eval(proj)?);
    }
    Ok(Value::Ctor(ctor, std::rc::Rc::from(args)))
}

/// A field of a cell in memory in an erased position: the projection of the
/// value its record holds.
fn erased_field(ctx: &mut Ctx, path: &PlacePath, origin: Origin) -> Elab<TermId> {
    let mut steps = path.steps.clone();
    let Some(Step::Proj(field, name)) = steps.pop() else {
        return erased_read(ctx, path, origin);
    };
    let parent = PlacePath {
        head: path.head,
        steps,
    };
    let base = match parent.steps.last() {
        Some(Step::Proj(..)) => erased_field(ctx, &parent, origin)?,
        _ => erased_read(ctx, &parent, origin)?,
    };
    Ok(ctx.add(Term::Proj(base, field, name), origin))
}
