//! What a writer leaves in its cell (`lang.md` 2.3 and 4.6).
//!
//! A `mut` parameter `m: Mut e -> U` leaves a `U` in the cell it lends. That
//! content is its out twin, `m_out: Content(U)`, a hidden erased field at the
//! head of the result: the result of a function with writers is the tuple of
//! the out twins and of the value the source writes, the value last. In the
//! result type `m.deref` is `m_out`, so a fact there says what the call
//! leaves; when no fact of the result states it, the cell is full on exit,
//! as it is on entry: a hidden `v: 0 U` and `Eq(m_out, .Init(v))` follow the
//! out twin.
//!
//! The body gives that tuple at each of its exits, from the twin of the cell
//! as the exit leaves it. A call is bound in front of its statement, as a
//! block that changes a cell outside it is: its tuple goes to a hidden local,
//! the caller's twin of each cell it lent is bound again from its out twin,
//! and the use of the call is the value field. A local given as `mut x` is
//! bound again to what its cell holds after the call (`lang.md` 2.7).

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::error::CoreError;
use lus_core::ids::{Ix, LevelId, Lvl, Name, Origin, TermId};
use lus_core::term::{Binder, LendKind, LetData, Place, SortClass, Term, Written};
use lus_core::value::{Closure, Head, PlaceValue, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Binder as AstBinder, Expr, ExprId};
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::places::{PlacePath, Step};
use crate::twins::{HIDDEN, Rebind, Twinned};

/// What a call that writes a cell says when it stands where it cannot be
/// bound in front of its statement.
pub const WRITER_IN_PLACE: &str =
    "a call that writes a cell, where it cannot be bound in front of its statement";

// ---- the signature ----------------------------------------------------------

/// A `mut` parameter of a signature, whose cell the call changes.
#[derive(Clone, Debug)]
pub struct Writer {
    /// Its name as the source wrote it.
    pub sym: Symbol,
    /// Its level where the signature is elaborated.
    pub level: Lvl,
    /// The type its cell holds on entry.
    pub content: Value,
    /// The cell its type names.
    pub place: PlaceValue,
    /// The `U` of `Mut e -> U`, when it is written.
    pub to: Option<ExprId>,
}

/// How a body with writers leaves each of them: the parameter by its level
/// and whether the result states its content, so that no fact of fullness
/// follows its out twin.
#[derive(Clone, Debug)]
pub struct ExitWriter {
    /// The parameter, by its place among the binders of the telescope.
    pub position: usize,
    /// True when a fact of the result states the content it leaves.
    pub stated: bool,
    /// Whether its cell holds an array: its content is then a list.
    pub many: bool,
    /// Its name as the source wrote it, for the messages.
    pub sym: Symbol,
}

/// The writers of a parameter list whose cell has a twin, in order.
pub fn writers_of(ctx: &mut Ctx, list: &[AstBinder], params: &[Lvl]) -> Elab<Vec<Writer>> {
    let mut found = Vec::new();
    for (written, level) in list.iter().zip(params) {
        let Some(ty) = ctx
            .locals()
            .iter()
            .find(|local| local.level == *level)
            .map(|local| local.ty.clone())
        else {
            continue;
        };
        let Value::Lent(LendKind::Mut, parts) = ctx.force(&ty)? else {
            continue;
        };
        if crate::lends::lent_twin(ctx, &parts.0, &parts.1)?.is_none() {
            continue;
        }
        let to = ctx.ast().and_then(|ast| {
            let prefix = crate::function::read_prefix(ast, written.ty);
            match prefix.lend.map(|(_, lend)| ast.expr(lend)) {
                Some(Expr::MutType { to, .. }) => *to,
                _ => None,
            }
        });
        found.push(Writer {
            sym: written.name.sym,
            level: *level,
            content: parts.0.clone(),
            place: parts.1.clone(),
            to,
        });
    }
    Ok(found)
}

/// How a writer leaves its cell, as the result gives it: the parameter's
/// level, whether the result states the content, whether the cell holds an
/// array, and the parameter's name.
pub type OutExit = (Lvl, bool, bool, Symbol);

/// The result of a signature with writers: the tuple of their out twins,
/// each with what makes it full when the result does not state it, and of
/// the value the source writes, `Unit` when it writes none. The parameters
/// are the last locals of the context. `U` is elaborated under every
/// parameter, and the written result under the out twins, so that
/// `m.deref` there is the content `m` leaves (`lang.md` 2.3).
pub fn result_with_out_twins(
    ctx: &mut Ctx,
    expr: ExprId,
    writers: &[Writer],
    written_result: Option<ExprId>,
    of_result: LevelId,
) -> Elab<(TermId, Vec<OutExit>)> {
    let origin = ctx.origin_of_expr(expr);
    let sort = Value::Sort(of_result, SortClass::Any);
    let mut lefts = Vec::with_capacity(writers.len());
    for writer in writers {
        let left = match writer.to {
            Some(to) => {
                let term = crate::expr::check(ctx, to, &sort)?;
                let left = ctx.eval(term)?;
                // The cell keeps its layout: the `U` it is left with fits
                // the cell of `T` (`lang.md` 4.6).
                if !crate::cells::fits(ctx, &writer.content, &left)? {
                    return Err(crate::cells::does_not_fit(
                        ctx,
                        ctx.expr_loc(to),
                        &writer.content,
                        &left,
                    ));
                }
                left
            }
            None => writer.content.clone(),
        };
        lefts.push(left);
    }
    let locals = ctx.locals_len();
    let mut exits = Vec::with_capacity(writers.len());
    let made = (|| -> Elab<TermId> {
        let mut binders = Vec::new();
        for (writer, left) in writers.iter().zip(&lefts) {
            let Some(twinned) = crate::lends::lent_twin(ctx, left, &writer.place)? else {
                continue;
            };
            let twin_ty = twinned.twin_type(ctx)?;
            let back = ctx
                .depth()
                .0
                .checked_sub(writer.level.0.saturating_add(1))
                .ok_or(ElabError::Core(CoreError::BadId))?;
            let cell = ctx.cx_mut().store_mut().add_place(Place::Cell(Ix(back)));
            let place = Place::Val(cell);
            let twin_term = ctx.quote(&twin_ty)?;
            let twin = ctx.push_twin(HIDDEN, twin_ty.clone(), None, place)?;
            binders.push(crate::twins::hidden_binder(twin_term, Some(place)));
            let stated = match written_result {
                Some(result) => {
                    let depths = crate::twins::stated_depths_in(ctx, writer.sym, &[result]);
                    depths.contains(&1) || depths.contains(&crate::twins::EVERY_DEPTH)
                }
                None => false,
            };
            let many = matches!(twinned, Twinned::Many(_));
            exits.push((writer.level, stated, many, writer.sym));
            if stated {
                continue;
            }
            for hidden in crate::twins::full_fields(ctx, &twinned, &twin_ty, twin)? {
                binders.push(hidden.binder);
            }
        }
        let value = match written_result {
            // `const U` at the head of a result says the function runs in
            // the checker (`lang.md` 2.15).
            Some(written) => {
                let written = match ctx.ast() {
                    Some(ast) => crate::function::under_const(ast, written).unwrap_or(written),
                    None => written,
                };
                crate::expr::check(ctx, written, &sort)?
            }
            None => crate::function::unit_type(ctx, expr)?,
        };
        binders.push(Binder::new(HIDDEN, value, Written::None, false));
        let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
        Ok(ctx.add(Term::TupleTy(telescope, None), origin))
    })();
    ctx.truncate_locals(locals);
    Ok((made?, exits))
}

// ---- the shape of a result with out twins -------------------------------------

/// One field of a result with out twins, in order: the value is last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutField {
    /// The out twin of the parameter at that position.
    Twin(usize),
    /// A value or a fact that makes the out twin before it full.
    Full,
    /// The value the source writes.
    Value,
}

/// The fields of the result of a function type with writers, or `None` for
/// any other: its result is a tuple whose first field is a twin.
pub fn out_shape(ctx: &Ctx, closure: &Closure) -> Option<Vec<OutField>> {
    let store = ctx.cx().store();
    let Some(Term::TupleTy(fields, _)) = store.term(closure.body) else {
        return None;
    };
    let fields = store.telescope(fields)?;
    fields.first()?.twin_of?;
    let params = store.telescope(closure.telescope)?.len();
    let mut shape = Vec::with_capacity(fields.len());
    let last = fields.len().saturating_sub(1);
    for (at, field) in fields.iter().enumerate() {
        if at == last {
            shape.push(OutField::Value);
            continue;
        }
        let Some(place) = field.twin_of else {
            shape.push(OutField::Full);
            continue;
        };
        let Place::Val(cell) = place else {
            return None;
        };
        let Some(Place::Cell(ix)) = store.place(cell) else {
            return None;
        };
        let back = (ix.0 as usize).checked_sub(at)?;
        let param = params.checked_sub(back.saturating_add(1))?;
        shape.push(OutField::Twin(param));
    }
    Some(shape)
}

// ---- the exits of a body ------------------------------------------------------

/// A body with writers being elaborated: its exits give the tuple of its
/// result.
#[derive(Clone)]
pub struct ExitFrame {
    /// The expressions in tail position of the body, which leave it.
    leaves: Vec<ExprId>,
    /// The first level of the body's own binders: a loop named from here on
    /// is inside the body.
    base: Lvl,
    /// The result type, the tuple, under the parameters.
    result: Value,
    /// Each writer, by the place of the cell it lends.
    writers: Vec<(PlacePath, ExitWriter)>,
}

/// What the elaborator knows of calls that write cells and of bodies with
/// writers.
#[derive(Clone, Default)]
pub struct State {
    /// The bodies being elaborated, innermost last.
    frames: Vec<ExitFrame>,
    /// The calls known to write a cell, which a statement binds in front of
    /// itself. A call is one expression of the program, so what is found of
    /// it stays true.
    known: BTreeSet<ExprId>,
    /// The call being elaborated in front of its statement.
    front: Option<ExprId>,
    /// What that call made.
    made: Option<Made>,
    /// The calls bound in front of their statement: the local that holds the
    /// tuple, the field of the value, and its type.
    uses: BTreeMap<ExprId, (Lvl, u32, Value)>,
}

impl State {
    /// Whether a call is known to write a cell.
    pub fn is_known(&self, expr: ExprId) -> bool {
        self.known.contains(&expr)
    }
}

/// A call elaborated in front of its statement.
#[derive(Clone)]
struct Made {
    /// Its fields.
    shape: Vec<OutField>,
    /// The cell each writer parameter was given, by its position, with the
    /// local that names it when it is a local with no twin.
    cells: Vec<(usize, PlacePath)>,
}

/// Pushes the frame of a body with writers, whose parameters start at
/// `base`. Nothing for a body with none.
pub fn enter(
    ctx: &mut Ctx,
    base: Lvl,
    writers: &[ExitWriter],
    result: &Value,
    body: ExprId,
) -> bool {
    if writers.is_empty() {
        return false;
    }
    let leaves = crate::loops::exit_leaves(ctx, body);
    let writers = writers
        .iter()
        .map(|writer| {
            let level = Lvl(base.0.saturating_add(writer.position as u32));
            (PlacePath::of(level).with(Step::Val), writer.clone())
        })
        .collect();
    ctx.writers().frames.push(ExitFrame {
        leaves,
        base,
        result: result.clone(),
        writers,
    });
    true
}

/// Pops the frame [`enter`] pushed.
pub fn leave(ctx: &mut Ctx, entered: bool) {
    if entered {
        ctx.writers().frames.pop();
    }
}

/// The type a writer of the body being elaborated promised to leave in the
/// cell at `path`, when that cell is a writer's (`lang.md` 4.6).
pub fn promised(ctx: &mut Ctx, path: &PlacePath) -> Elab<Option<Value>> {
    let Some(frame) = ctx.writers().frames.last().cloned() else {
        return Ok(None);
    };
    let key = ctx.resolved_place(crate::twins::place_value(path));
    let Value::TupleTy(closure, _) = ctx.force(&frame.result)? else {
        return Ok(None);
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(ElabError::Core(CoreError::BadId))?
        .to_vec();
    let mut field = 0usize;
    for (writer_path, writer) in &frame.writers {
        let other = ctx.resolved_place(crate::twins::place_value(writer_path));
        if other.same_cell(&key) && key.same_cell(&other) {
            let Some(binder) = binders.get(field) else {
                return Ok(None);
            };
            // `U` stands under the parameters only, so the fields before
            // this one are read as variables that nothing names.
            let mut env = closure.env.clone();
            for _ in 0..field {
                env = env.push(Value::var(Lvl(u32::MAX / 2)));
            }
            let ty = ctx.eval_in(&env, binder.ty)?;
            return match (writer.many, crate::twins::content_elem(ctx, &ty)?) {
                (false, Some(elem)) => Ok(Some(elem)),
                _ => Ok(None),
            };
        }
        field += if writer.stated { 1 } else { 3 };
    }
    Ok(None)
}

/// An expression in tail position of a body with writers leaves it: the
/// tuple of the out twins as they stand there and of its value. A block is
/// left to its own statements, and a turn of a loop inside the body is none.
pub fn exit_leaf(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<TermId>> {
    if matches!(ctx.expr(expr), Expr::Block { .. }) {
        return Ok(None);
    }
    let Some(frame) = ctx
        .writers()
        .frames
        .last()
        .filter(|frame| frame.leaves.contains(&expr))
        .cloned()
    else {
        return Ok(None);
    };
    if crate::loops::called_loop(ctx, expr).is_some_and(|level| level >= frame.base) {
        return Ok(None);
    }
    let origin = ctx.origin_of_expr(expr);
    let popped = ctx.writers().frames.pop();
    let made = exit_tuple(ctx, &frame, origin, &mut |ctx, ty| {
        crate::expr::check(ctx, expr, ty)
    });
    ctx.writers().frames.extend(popped);
    made.map(Some)
}

/// A block with no value in tail position of a body with writers: its
/// `Unit` leaves the body beside the out twins as its statements leave them.
pub fn exit_no_value(
    ctx: &mut Ctx,
    block: ExprId,
    no_value: &mut dyn FnMut(&mut Ctx, &Value) -> Elab<TermId>,
) -> Elab<Option<TermId>> {
    let Some(frame) = ctx
        .writers()
        .frames
        .last()
        .filter(|frame| frame.leaves.contains(&block))
        .cloned()
    else {
        return Ok(None);
    };
    let origin = ctx.origin_of_expr(block);
    let popped = ctx.writers().frames.pop();
    let made = exit_tuple(ctx, &frame, origin, no_value);
    ctx.writers().frames.extend(popped);
    made.map(Some)
}

/// The tuple an exit leaves the body with: each out twin is the twin of the
/// cell there, with what makes it full, and the value is checked against the
/// result the source wrote under them.
fn exit_tuple(
    ctx: &mut Ctx,
    frame: &ExitFrame,
    origin: Origin,
    value: &mut dyn FnMut(&mut Ctx, &Value) -> Elab<TermId>,
) -> Elab<TermId> {
    let Value::TupleTy(closure, _) = ctx.force(&frame.result)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let before = out_values(ctx, frame, &closure, origin)?;
    let value_ty = value_type(ctx, &closure, &before)?;
    let term = value(ctx, &value_ty)?;
    // The value itself may change a writer's cell, as a read that moves its
    // content out does: the tuple holds the content the value left.
    let after = out_values(ctx, frame, &closure, origin)?;
    if after.len() == before.len() {
        let depth = ctx.depth();
        let at = lus_core::conv::ConvAt {
            depth,
            mode: lus_core::conv::ConvMode::Full,
            origin,
        };
        let mut same = true;
        for (one, other) in before.iter().zip(&after) {
            let (cx, levels) = ctx.core_mut();
            let equal = lus_core::conv::convert(
                cx,
                levels,
                at,
                one,
                other,
                &mut lus_core::conv::NoSolving,
            )?;
            same = same && equal.is_equal();
        }
        if !same {
            let again = value_type(ctx, &closure, &after)?;
            ctx.unify(origin, &value_ty, &again)?;
        }
    }
    if matches!(ctx.cx().store().term(term), Some(Term::Var(_))) {
        let mut terms = Vec::with_capacity(after.len().saturating_add(1));
        for one in &after {
            terms.push(ctx.quote(one)?);
        }
        terms.push(term);
        let ty = ctx.quote(&frame.result)?;
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        return Ok(ctx.add(Term::Tuple(ty, range), origin));
    }
    // A value that runs is bound first to a hidden local, and the tuple
    // holds that local: the value field may be of class `*`, and the value,
    // which may use a `1` local, runs once (`lang.md` 1.2).
    let value_ty = value_type(ctx, &closure, &after)?;
    let value_ty_term = ctx.quote(&value_ty)?;
    let locals = ctx.locals_len();
    ctx.push_bound(None, HIDDEN, value_ty, None);
    let made = (|| -> Elab<TermId> {
        let mut terms = Vec::with_capacity(after.len().saturating_add(1));
        for one in &after {
            terms.push(ctx.quote(one)?);
        }
        terms.push(ctx.add(Term::Var(Ix(0)), origin));
        let ty = ctx.quote(&frame.result)?;
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        Ok(ctx.add(Term::Tuple(ty, range), origin))
    })();
    ctx.truncate_locals(locals);
    let body = made?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: HIDDEN,
        ty: value_ty_term,
        written: Written::None,
        twin_of: None,
        value: term,
        body,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// The type of the value field of a result, under the fields before it.
fn value_type(ctx: &mut Ctx, closure: &Closure, fields: &[Value]) -> Elab<Value> {
    let env = lus_core::eval::bind_telescope(ctx.cx(), &closure.env, closure.telescope, fields, 0)?;
    let last = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .and_then(|binders| binders.last().map(|binder| binder.ty))
        .ok_or(ElabError::Core(CoreError::BadId))?;
    ctx.eval_in(&env, last)
}

/// The fields before the value of an exit's tuple: each writer's twin as it
/// stands, and, when the result does not state it, the value it is full of
/// and the proof of that.
fn out_values(
    ctx: &mut Ctx,
    frame: &ExitFrame,
    closure: &Closure,
    origin: Origin,
) -> Elab<Vec<Value>> {
    let mut values = Vec::new();
    for (path, writer) in &frame.writers {
        let (now, ty) = newest_twin(ctx, path, origin)?;
        // The type the out twin asks for, under the fields before it.
        let env =
            lus_core::eval::bind_telescope(ctx.cx(), &closure.env, closure.telescope, &values, 0)?;
        let asked_term = ctx
            .cx()
            .store()
            .telescope(closure.telescope)
            .and_then(|binders| binders.get(values.len()).map(|binder| binder.ty))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let asked = ctx.eval_in(&env, asked_term)?;
        if let Some(ty) = ty
            && let Err(error) = ctx.unify(origin, &ty, &asked)
        {
            return Err(match error {
                ElabError::Mismatch(_) => broken_promise(ctx, writer, &ty, &asked, origin)?,
                other => other,
            });
        }
        values.push(now.clone());
        if writer.stated {
            continue;
        }
        let Some((inside, proof)) = full_of_now(ctx, &now, &asked, writer.many)? else {
            return Err(not_known(ctx, writer, origin));
        };
        values.push(inside);
        values.push(proof);
    }
    Ok(values)
}

/// The twin of a cell as it stands where the checker is, with its type: a
/// twin the statement being elaborated rebinds is newer than the one in
/// scope. The type is not known of a twin whose binder is not a local.
fn newest_twin(ctx: &mut Ctx, path: &PlacePath, origin: Origin) -> Elab<(Value, Option<Value>)> {
    let pending = ctx.take_rebinds(0);
    let key = ctx.resolved_place(crate::twins::place_value(path));
    let newer = pending
        .iter()
        .rev()
        .find(|rebind| {
            rebind.branch.is_none()
                && rebind.place.as_ref().is_some_and(|other| {
                    let other = ctx.resolved_place(crate::twins::place_value(other));
                    key.same_cell(&other)
                })
        })
        .map(|rebind| (rebind.value.clone(), Some(rebind.ty.clone())));
    for rebind in pending {
        ctx.note_rebind(rebind);
    }
    if let Some(found) = newer {
        return Ok(found);
    }
    let Some(now) = crate::twins::twin_now(ctx, path) else {
        return Err(ElabError::not_built_yet(
            ctx.loc(origin),
            "an exit where the cell of a writer has no twin",
        ));
    };
    let ty = crate::twins::twin_type_at(ctx, &key)?;
    Ok((now, ty))
}

/// The value a twin is full of and the proof of it, as the fact after an
/// out twin states it: `Eq(m_out, .Init(v))`, or `Eq(m_out, contents(vs))`
/// for an array. A twin that is `.Init(v)` is full by `.Refl`; one that a
/// hypothesis in scope says full is full by that hypothesis.
fn full_of_now(
    ctx: &mut Ctx,
    now: &Value,
    twin_ty: &Value,
    many: bool,
) -> Elab<Option<(Value, Value)>> {
    let builtins = *ctx.cx().signature().builtins();
    let forced = ctx.force(now)?;
    if !many
        && let Value::Ctor(id, args) = &forced
        && Some(*id) == builtins.init
        && let [_, inside] = args.as_ref()
    {
        let proof = refl(ctx, twin_ty, now)?;
        return Ok(Some((inside.clone(), proof)));
    }
    let Some(eq) = builtins.eq else {
        return Ok(None);
    };
    let hypotheses: Vec<(Lvl, Value, Option<Value>)> = ctx
        .locals()
        .iter()
        .rev()
        .filter(|local| local.kind.binds())
        .map(|local| {
            let value = match &local.kind {
                crate::ctx::LocalKind::Defined(value) => Some(value.clone()),
                _ => None,
            };
            (local.level, local.ty.clone(), value)
        })
        .collect();
    let depth = ctx.depth();
    let at = lus_core::conv::ConvAt {
        depth,
        mode: lus_core::conv::ConvMode::Full,
        origin: Origin::CHECKER,
    };
    for (level, ty, value) in hypotheses {
        let Value::TypeCon(id, args) = ctx.force(&ty)? else {
            continue;
        };
        if id != eq {
            continue;
        }
        let (Some(left), Some(right)) = (args.get(1), args.get(2)) else {
            continue;
        };
        let (cx, levels) = ctx.core_mut();
        let equal = lus_core::conv::convert(
            cx,
            levels,
            at,
            left,
            &forced,
            &mut lus_core::conv::NoSolving,
        )?;
        if !equal.is_equal() {
            continue;
        }
        let Some(inside) = full_inside(ctx, right, many)? else {
            continue;
        };
        let proof = value.unwrap_or_else(|| Value::var(level));
        return Ok(Some((inside, proof)));
    }
    Ok(None)
}

/// `v` of `.Init(v)`, or `vs` of `contents(vs)` for an array.
fn full_inside(ctx: &mut Ctx, content: &Value, many: bool) -> Elab<Option<Value>> {
    let builtins = *ctx.cx().signature().builtins();
    if !many {
        return Ok(match ctx.force(content)? {
            Value::Ctor(id, args) if Some(id) == builtins.init => match args.as_ref() {
                [_, inside] => Some(inside.clone()),
                _ => None,
            },
            _ => None,
        });
    }
    let folded =
        lus_core::eval::force_at_with(ctx.cx(), content.clone(), 0, lus_core::eval::Unfolding::No)?;
    Ok(match folded {
        Value::Rigid(Head::Global(id), spine)
        | Value::Unfold(lus_core::value::UnfoldHead::Global(id), spine, _)
            if Some(id) == builtins.contents =>
        {
            match spine.as_slice() {
                [lus_core::value::Elim::App(args)] => args.get(1).cloned(),
                _ => None,
            }
        }
        _ => None,
    })
}

/// `.Refl` of `Eq(T, left, left)`.
pub(crate) fn refl(ctx: &mut Ctx, ty: &Value, left: &Value) -> Elab<Value> {
    let builtins = *ctx.cx().signature().builtins();
    let eq = builtins.eq.ok_or(ElabError::Core(CoreError::BadId))?;
    let decl = ctx
        .cx()
        .signature()
        .type_con(eq)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let refl = *decl
        .ctors
        .first()
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let count = ctx.cx().store().telescope_len(decl.params) as usize;
    let args: Vec<Value> = [ty.clone(), left.clone(), left.clone()]
        .into_iter()
        .take(count)
        .collect();
    Ok(Value::Ctor(refl, Rc::from(args)))
}

/// LUS4011: the cell of a writer holds another type than the one it
/// promised where the body leaves it.
fn broken_promise(
    ctx: &mut Ctx,
    writer: &ExitWriter,
    found: &Value,
    asked: &Value,
    origin: Origin,
) -> Elab<ElabError> {
    let name = ctx.text(writer.sym).to_string();
    let names = ctx.names();
    let found = crate::twins::content_elem(ctx, found)?.unwrap_or_else(|| found.clone());
    let asked = crate::twins::content_elem(ctx, asked)?.unwrap_or_else(|| asked.clone());
    let found = ctx.show(&found, &names);
    let asked = ctx.show(&asked, &names);
    let message = format!("`{name}` leaves with a `{found}`: it promised a `{asked}`");
    Ok(ElabError::of(
        Diagnostic::new(
            codes::MUT_LEAVES_WHAT_IT_DID_NOT_PROMISE,
            ctx.loc(origin),
            message.clone(),
        )
        .with_data("reason", Data::str(message)),
    ))
}

/// LUS4011: the content a writer leaves in its cell is not known full where
/// the body leaves it, and the result does not state it.
fn not_known(ctx: &mut Ctx, writer: &ExitWriter, origin: Origin) -> ElabError {
    let name = ctx.text(writer.sym).to_string();
    let message =
        format!("the content of `{name}`'s cell is not known here: state it in the result");
    ElabError::of(
        Diagnostic::new(
            codes::MUT_LEAVES_WHAT_IT_DID_NOT_PROMISE,
            ctx.loc(origin),
            message.clone(),
        )
        .with_data("reason", Data::str(message)),
    )
}

// ---- a call bound in front of its statement ------------------------------------

/// Whether a call is known to write a cell, so that its statement binds it
/// in front of itself.
pub fn is_known(ctx: &mut Ctx, expr: ExprId) -> bool {
    ctx.writers().known.contains(&expr)
}

/// The use of a call bound in front of its statement: the value field of
/// its tuple, and its type.
pub fn in_front_use(ctx: &mut Ctx, expr: ExprId) -> Elab<Option<(TermId, Value)>> {
    let Some((level, field, ty)) = ctx.writers().uses.get(&expr).cloned() else {
        return Ok(None);
    };
    let origin = ctx.origin_of_expr(expr);
    let ix = level
        .to_index(ctx.depth())
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let var = ctx.add(Term::Var(ix), origin);
    let name = ctx.no_name();
    Ok(Some((ctx.add(Term::Proj(var, field, name), origin), ty)))
}

/// What a call whose callee has writers gives where it stands, once its
/// arguments are matched: in front of its statement the whole tuple, noted
/// for [`call_in_front`]; in an erased position, which runs nothing, the
/// value field; anywhere else the refusal that makes its statement bind it in
/// front (`lang.md` 2.7).
pub fn at_call(
    ctx: &mut Ctx,
    expr: ExprId,
    shape: Vec<OutField>,
    app: TermId,
    tuple: Value,
    given: &[Option<ExprId>],
) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    if ctx.position() == Position::Erased {
        let last = u32::try_from(shape.len().saturating_sub(1)).unwrap_or(u32::MAX);
        let Value::TupleTy(closure, _) = ctx.force(&tuple)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let value = ctx.eval(app)?;
        let mut fields = Vec::with_capacity(shape.len());
        for at in 0..last {
            let name = ctx.no_name();
            fields.push(lus_core::eval::project(ctx.cx(), value.clone(), at, name)?);
        }
        let ty = value_type(ctx, &closure, &fields)?;
        let name = ctx.no_name();
        return Ok((ctx.add(Term::Proj(app, last, name), origin), ty));
    }
    if ctx.writers().front != Some(expr) {
        ctx.writers().known.insert(expr);
        return Err(ElabError::not_built_yet(
            ctx.expr_loc(expr),
            WRITER_IN_PLACE,
        ));
    }
    let mut cells = Vec::new();
    for field in &shape {
        let OutField::Twin(position) = *field else {
            continue;
        };
        let Some(Some(arg)) = given.get(position).copied() else {
            return Err(ElabError::not_built_yet(
                ctx.expr_loc(expr),
                "a writer left out of a call",
            ));
        };
        let Some(path) = lent_path(ctx, arg)? else {
            return Err(ElabError::not_built_yet(
                ctx.expr_loc(arg),
                "a writer given here whose cell is no path",
            ));
        };
        cells.push((position, path));
    }
    ctx.writers().made = Some(Made { shape, cells });
    Ok((app, tuple))
}

/// The cell a writer argument lends: `mut place`, or a writer the caller
/// holds passed on bare, whose cell is the one it lends (`lang.md` 4.6).
fn lent_path(ctx: &mut Ctx, arg: ExprId) -> Elab<Option<PlacePath>> {
    if let Expr::Mut { inner } = ctx.expr(arg) {
        return Ok(crate::places::resolve(ctx, inner)?.map(|found| found.path));
    }
    Ok(crate::places::resolve(ctx, arg)?.map(|found| found.path.with(Step::Val)))
}

/// Elaborates a call that writes a cell in front of what `body` makes: its
/// tuple is bound to a hidden local, the caller's twin of each cell it lent
/// is bound again from its out twin, with the fact that makes it full, a
/// local lent that has no twin is bound again to what its cell holds, and
/// the use of the call is the value field (`lang.md` 2.7 and 2.10).
pub fn call_in_front(
    ctx: &mut Ctx,
    call: ExprId,
    expected: Option<&Value>,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let origin = ctx.origin_of_expr(call);
    let was_front = ctx.writers().front.replace(call);
    let was_made = ctx.writers().made.take();
    let elaborated = crate::expr::infer(ctx, call);
    ctx.writers().front = was_front;
    let made = std::mem::replace(&mut ctx.writers().made, was_made);
    let (term, tuple) = elaborated?;
    let Some(made) = made else {
        // The callee writes nothing: the call stands where it is written.
        return body(ctx);
    };
    let Value::TupleTy(closure, _) = ctx.force(&tuple)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let ty_term = ctx.quote(&tuple)?;
    let locals = ctx.locals_len();
    // What a call leaves is known by what its type says: the tuple is a
    // variable here, as a runtime read is, and a lend in its arguments is
    // named by no type after it.
    let level = ctx.push_bound(None, HIDDEN, tuple.clone(), None);
    let made_rest = (|| -> Elab<TermId> {
        let last = made.shape.len().saturating_sub(1);
        let mut fields = Vec::with_capacity(last);
        for at in 0..last {
            let field = u32::try_from(at).unwrap_or(u32::MAX);
            let var = ctx.add(Term::Var(Ix(0)), origin);
            let name = ctx.no_name();
            let proj = ctx.add(Term::Proj(var, field, name), origin);
            fields.push(ctx.eval(proj)?);
        }
        let value_ty = value_type(ctx, &closure, &fields)?;
        let value_field = u32::try_from(last).unwrap_or(u32::MAX);
        if let Some(expected) = expected {
            ctx.unify(origin, &value_ty, expected)?;
        }
        let rebinds = rebinds_after(ctx, &made, &closure, &fields, level)?;
        let locals_after = locals_lent(ctx, &made)?;
        ctx.writers()
            .uses
            .insert(call, (level, value_field, value_ty));
        let bound = crate::twins::bind_rebinds(ctx, rebinds, origin, &mut |ctx| {
            rebind_locals(ctx, &locals_after, origin, body)
        });
        ctx.writers().uses.remove(&call);
        bound
    })();
    ctx.truncate_locals(locals);
    let rest = made_rest?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: HIDDEN,
        ty: ty_term,
        written: Written::None,
        twin_of: None,
        value: term,
        body: rest,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// The twins bound after a call, from the fields of its tuple: the out twin
/// of each writer on the cell it was given, then the value and the fact
/// that make it full.
fn rebinds_after(
    ctx: &mut Ctx,
    made: &Made,
    closure: &Closure,
    fields: &[Value],
    tuple: Lvl,
) -> Elab<Vec<Rebind>> {
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(ElabError::Core(CoreError::BadId))?
        .to_vec();
    let mut rebinds = Vec::new();
    let mut env_values: Vec<Value> = Vec::new();
    for (at, field) in made.shape.iter().enumerate() {
        let Some(value) = fields.get(at) else {
            break;
        };
        let env = lus_core::eval::bind_telescope(
            ctx.cx(),
            &closure.env,
            closure.telescope,
            &env_values,
            0,
        )?;
        let ty_term = binders
            .get(at)
            .map(|binder| binder.ty)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let ty = ctx.eval_in(&env, ty_term)?;
        env_values.push(value.clone());
        let from = Some((tuple, u32::try_from(at).unwrap_or(u32::MAX)));
        let place = match field {
            OutField::Twin(position) => made
                .cells
                .iter()
                .find(|(given, _)| given == position)
                .map(|(_, path)| path.clone()),
            OutField::Full => None,
            OutField::Value => break,
        };
        if matches!(field, OutField::Twin(_)) && place.is_none() {
            continue;
        }
        rebinds.push(Rebind {
            name: HIDDEN,
            ty,
            value: value.clone(),
            place,
            branch: None,
            local: None,
            from,
        });
    }
    Ok(rebinds)
}

/// A local lent to a writer that has no twin: its name, level, and the type
/// its cell holds after the call.
struct LentLocal {
    sym: Option<Symbol>,
    name: Name,
    level: Lvl,
}

/// The locals the call lent whole that hold their value themselves, with
/// no twin: each is bound again after the call.
fn locals_lent(ctx: &mut Ctx, made: &Made) -> Elab<Vec<LentLocal>> {
    let mut found = Vec::new();
    for (_, path) in &made.cells {
        if !path.steps.is_empty() {
            continue;
        }
        let Some(local) = ctx
            .locals()
            .iter()
            .find(|local| local.level == path.head && local.kind.binds())
        else {
            continue;
        };
        let (sym, name) = (local.sym, local.name);
        // A local with a twin, an array, is a cell whose content is the twin.
        if crate::twins::twin_now(ctx, path).is_some() {
            continue;
        }
        found.push(LentLocal {
            sym,
            name,
            level: path.head,
        });
    }
    Ok(found)
}

/// Binds each local the call lent again to what its cell holds now, a read
/// of the cell, and then what `body` makes. A read of a `1` content moves it
/// out, and the cell is empty after it (`lang.md` 2.10).
fn rebind_locals(
    ctx: &mut Ctx,
    lent: &[LentLocal],
    origin: Origin,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let Some((first, rest)) = lent.split_first() else {
        return body(ctx);
    };
    let path = PlacePath::of(first.level);
    let twin_ty = {
        let key = ctx.resolved_place(crate::twins::place_value(&path));
        crate::twins::twin_type_at(ctx, &key)?
    };
    let Some(twin_ty) = twin_ty else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(ty) = crate::twins::content_elem(ctx, &twin_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let place = path.place(ctx)?;
    let read = ctx.add(Term::Read(place), origin);
    let ty_term = ctx.quote(&ty)?;
    let locals = ctx.locals_len();
    let level = ctx.push_bound(first.sym, first.name, ty.clone(), None);
    // What the cell held is read out of it, so the cell is empty after a
    // read of a `1` content.
    let emptied = crate::roles::class_here(ctx, &ty)? == lus_core::class::Class4::One;
    let made = (|| -> Elab<TermId> {
        if !emptied {
            return rebind_locals(ctx, rest, origin, body);
        }
        let uninit = crate::twins::uninit(ctx, ty.clone())?;
        let rebind = Rebind {
            name: HIDDEN,
            ty: twin_ty.clone(),
            value: uninit,
            place: Some(path.clone()),
            branch: None,
            local: None,
            from: None,
        };
        crate::twins::bind_rebinds(ctx, vec![rebind], origin, &mut |ctx| {
            rebind_locals(ctx, rest, origin, body)
        })
    })();
    let _ = level;
    ctx.truncate_locals(locals);
    let rest = made?;
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name: first.name,
        ty: ty_term,
        written: Written::None,
        twin_of: None,
        value: read,
        body: rest,
    });
    Ok(ctx.add(Term::Let(id), origin))
}
