//! Typing: one rule for each variant of the core's `Term`, and the check of
//! each global, type former and constructor of the signature. Every subterm
//! is checked before the term that holds it, and "is a type" means its type
//! is a `Sort`. Typing counts no marks; the marks are checked apart.
//!
//! Typing does say what each position is, erased or runtime, and the context
//! carries it down the walk: a type, the argument of an erased binder, the
//! motive of a `match`, the goal of a hole and the parts of a `Join` that
//! name the cell are erased (`lang.md` 1.3).

use std::collections::BTreeMap;
use std::rc::Rc;

use lus_core::ids::{CtorId, DecidedId, FixId, GlobalId, Ix, JoinId, LetId, Lvl, Mark, MatchId};
use lus_core::ids::{Origin, TelescopeId, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, FixKind, Range, Term, Unfold};

use crate::eval::{self, binder_type, binders, enter, eval, leave, open, whnf, whnf_term};
use crate::level::Level;
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, arith, matching, size};

/// One local in scope: its type, its mark, and its value when it is defined,
/// as a `let` is or as a `match` defines the variables its unification bound
/// (`lang.md` 2.6).
#[derive(Clone, Debug)]
pub struct Local {
    /// The type of the local.
    pub ty: Value,
    /// Its mark (`lang.md` 1.1).
    pub mark: Mark,
    /// Its value, when it is defined.
    pub definition: Option<Value>,
}

/// Whether a position is erased or runtime (`lang.md` 1.3). A type, the
/// argument of an erased binder, the motive of a `match`, the goal of a hole
/// and the parts of a `Join` that name the cell are erased; the rest is as
/// the position around it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Position {
    /// What runs.
    #[default]
    Runtime,
    /// What only the checker sees.
    Erased,
}

/// The locals in scope, the first bound first, and the kind of position the
/// walk stands in. A local's de Bruijn level is its place in the list.
#[derive(Clone, Debug, Default)]
pub struct Context {
    locals: Vec<Rc<Local>>,
    /// The value of each local, the last bound first: its definition, or the
    /// variable of its level. Terms under this context evaluate in it.
    env: Env,
    position: Position,
}

impl Context {
    /// The context with no local, where every global's type is checked.
    pub fn new() -> Self {
        Context::default()
    }

    /// This context with one more local, bound last.
    pub fn push(&self, local: Local) -> Self {
        let value = match &local.definition {
            Some(value) => value.clone(),
            None => Value::var(self.depth()),
        };
        let mut locals = self.locals.clone();
        locals.push(Rc::new(local));
        Context {
            locals,
            env: self.env.push(value),
            position: self.position,
        }
    }

    /// How many locals are in scope: the level the next one gets.
    pub fn depth(&self) -> Lvl {
        Lvl(u32::try_from(self.locals.len()).unwrap_or(u32::MAX))
    }

    /// The local at the level `lvl`, or `None` when it is not in scope.
    pub fn at_level(&self, lvl: Lvl) -> Option<&Local> {
        self.locals.get(lvl.0 as usize).map(|local| &**local)
    }

    /// The local that the index `ix` means, or `None` when it reaches past
    /// the context.
    pub fn at_index(&self, ix: Ix) -> Option<&Local> {
        self.at_level(Lvl::of_index(self.depth(), ix)?)
    }

    /// The value of every local, which is the environment a term of this
    /// context evaluates in.
    pub fn env(&self) -> &Env {
        &self.env
    }

    /// The kind of position the walk stands in.
    pub fn position(&self) -> Position {
        self.position
    }

    /// The same locals, in a position of that kind.
    pub fn with_position(&self, position: Position) -> Self {
        Context {
            position,
            ..self.clone()
        }
    }

    /// The same locals, in an erased position.
    pub fn erased(&self) -> Self {
        self.with_position(Position::Erased)
    }

    /// The position of an argument given to a binder of mark `mark`: erased
    /// when the binder is, and as this one is otherwise.
    pub fn under(&self, mark: Mark) -> Self {
        match mark {
            Mark::Erased => self.erased(),
            Mark::One | Mark::Many => self.clone(),
        }
    }
}

/// The place of a term, for a refusal or a level constraint.
fn place(kernel: &Kernel, term: TermId) -> Origin {
    kernel.store.origin(term).unwrap_or(Origin::CHECKER)
}

/// True when a refusal only says that the rule it comes from is not checked
/// yet. The functions of `matching.rs`, `arith.rs` and `size.rs` answer so
/// until they are built, and typing goes on without what they would check.
fn not_built(refusal: &Refusal) -> bool {
    refusal.why == Why::NotBuilt
}

/// The type of `term` in `cx`, after its subterms are checked.
pub fn type_of(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<Value, Refusal> {
    let at = place(kernel, term);
    enter(kernel, at)?;
    let found = type_of_term(kernel, cx, term, at);
    leave(kernel);
    found
}

fn type_of_term(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(node) = store.term(term) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    match node {
        Term::Var(ix) => match cx.at_index(ix) {
            Some(local) => Ok(local.ty.clone()),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Global(id) => global_type(kernel, id, at),
        Term::TypeCon(id) => type_con_type(kernel, id, at),
        Term::Ctor(id) => ctor_type(kernel, id, at),
        Term::Meta(_) => Err(kernel.refuse(at, Why::Meta)),
        Term::Sort(level) => {
            // `Type` at `l` is a value of `Type` at a level above it
            // (`lang.md` 1.4).
            let lower = kernel.levels.of_core(level);
            let upper = kernel.levels.fresh();
            kernel.levels.less(lower, upper, kernel.global, at);
            Ok(Value::new(ValueKind::Sort(upper)))
        }
        Term::Pi(telescope, body) => {
            let (inner, mut levels) = open_telescope(kernel, cx, telescope, at)?;
            levels.push((is_type(kernel, &inner.erased(), body)?, place(kernel, body)));
            Ok(sort_above(kernel, &levels, at))
        }
        Term::Lam(telescope, body) => lam_type(kernel, cx, telescope, body, at),
        Term::App(fun, args) => app_type(kernel, cx, fun, args, at),
        Term::Let(id) => let_type(kernel, cx, id, at),
        Term::TupleTy(telescope, _) => {
            // The self name binds nothing in the core: a field that names an
            // earlier one through it is that field's variable (`lang.md`
            // 2.13), so the telescope is an ordinary one.
            let (_, levels) = open_telescope(kernel, cx, telescope, at)?;
            Ok(sort_above(kernel, &levels, at))
        }
        Term::Tuple(ty, fields) => tuple_type(kernel, cx, ty, fields, at),
        Term::Proj(base, field, _) => proj_type(kernel, cx, base, field, at),
        Term::Match(id) => match_type(kernel, cx, id, at),
        Term::Fix(id) => fix_type(kernel, cx, id, at),
        Term::Nat(_) => match kernel.signature.builtins().nat {
            Some(nat) => Ok(Value::new(ValueKind::TypeCon(nat, Vec::new()))),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::U64(_) => match kernel.signature.builtins().u64_type {
            Some(machine) => Ok(Value::new(ValueKind::Global(machine, Vec::new()))),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Str(_) => match kernel.signature.builtins().str_type {
            Some(text) => Ok(Value::new(ValueKind::Global(text, Vec::new()))),
            None => Err(kernel.refuse(at, Why::Malformed)),
        },
        Term::Decided(id) => decided_type(kernel, id, at),
        Term::Join(id) => join_type(kernel, cx, id, at),
    }
}

/// Checks that `term` has the type `expected` in `cx`: its type, as
/// `type_of` finds it, converts with `expected` (`Why::Mismatch` else). A
/// type at one level is also a type at every level above it (`lang.md` 1.4),
/// so a `Sort` found where a `Sort` is expected only asks for `<=`.
pub fn check(
    kernel: &mut Kernel,
    cx: &Context,
    term: TermId,
    expected: &Value,
) -> Result<(), Refusal> {
    let found = type_of(kernel, cx, term)?;
    let at = place(kernel, term);
    match fits(kernel, cx.depth(), &found, expected, at)? {
        true => Ok(()),
        false => Err(kernel.refuse(at, Why::Mismatch)),
    }
}

/// True when a value of type `found` may stand where `expected` is asked for.
fn fits(
    kernel: &mut Kernel,
    depth: Lvl,
    found: &Value,
    expected: &Value,
    at: Origin,
) -> Result<bool, Refusal> {
    let found = whnf(kernel, found)?;
    let expected = whnf(kernel, expected)?;
    if let (ValueKind::Sort(lower), ValueKind::Sort(upper)) = (found.kind(), expected.kind()) {
        if lower != upper {
            kernel.levels.at_most(*lower, *upper, kernel.global, at);
        }
        return Ok(true);
    }
    kernel.cache.place = at;
    crate::conv::conv(kernel, depth, &found, &expected)
}

/// The level of `term` as a type: its type is a `Sort` (`Why::Mismatch`
/// else).
fn is_type(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<Level, Refusal> {
    let ty = type_of(kernel, cx, term)?;
    match whnf(kernel, &ty)?.kind() {
        ValueKind::Sort(level) => Ok(*level),
        _ => Err(kernel.refuse_at(term, Why::Mismatch)),
    }
}

/// `Type` at a level of its own, at least each of `levels`: the least upper
/// bound, as the level graph states it (`lang.md` 1.4).
fn sort_above(kernel: &mut Kernel, levels: &[(Level, Origin)], at: Origin) -> Value {
    let upper = kernel.levels.fresh();
    for &(level, from) in levels {
        let from = if from.is_checker() { at } else { from };
        kernel.levels.at_most(level, upper, kernel.global, from);
    }
    Value::new(ValueKind::Sort(upper))
}

/// Goes under the binders of a telescope: each binder's type is a type under
/// the ones before it, in an erased position. It gives the context with the
/// binders in scope, in the position of `cx`, and the level of each type.
fn open_telescope(
    kernel: &mut Kernel,
    cx: &Context,
    telescope: TelescopeId,
    at: Origin,
) -> Result<(Context, Vec<(Level, Origin)>), Refusal> {
    let Some(list) = kernel.store.telescope(telescope) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let list = list.to_vec();
    let mut inner = cx.clone();
    let mut levels = Vec::with_capacity(list.len());
    for binder in list {
        let level = is_type(kernel, &inner.erased(), binder.ty)?;
        levels.push((level, place(kernel, binder.ty)));
        let ty = eval(kernel, inner.env(), binder.ty)?;
        inner = inner.push(Local {
            ty,
            mark: binder.mark,
            definition: None,
        });
    }
    Ok((inner, levels))
}

// ---- the rules ------------------------------------------------------------------

/// A global's declared type, evaluated closed. A definition with no body yet
/// is `Why::NoBody`; an `extern` and an `axiom` have none by nature.
fn global_type(kernel: &mut Kernel, id: GlobalId, at: Origin) -> Result<Value, Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if decl.kind == GlobalKind::Def && decl.body.is_none() {
        return Err(kernel.refuse(at, Why::NoBody));
    }
    eval(kernel, &Env::new(), decl.ty)
}

/// The `Pi` of a type former's parameters and indices to `Type` at its level,
/// or that `Type` itself when it takes nothing.
fn type_con_type(kernel: &mut Kernel, id: TypeConId, at: Origin) -> Result<Value, Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let (params, indices, level) = (decl.params, decl.indices, decl.level);
    let count = kernel.store.telescope_len(params) + kernel.store.telescope_len(indices);
    let sort = Value::new(ValueKind::Sort(kernel.levels.of_core(level)));
    if count == 0 {
        return Ok(sort);
    }
    let first = kernel.cache.placeholders(count);
    Ok(Value::new(ValueKind::Pi(
        Telescope {
            env: Env::new(),
            id: params,
            rest: Some(indices),
        },
        Closure::Value {
            first,
            count,
            value: sort,
        },
    )))
}

/// The `Pi` of the parameters of a constructor's type and of its fields, to
/// the type applied to the parameters and the constructor's result indices;
/// or that type itself when there is nothing to take.
fn ctor_type(kernel: &mut Kernel, id: CtorId, at: Origin) -> Result<Value, Refusal> {
    let store = kernel.store;
    let Some(decl) = kernel.signature.ctor(id).copied() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let Some(owner) = kernel.signature.type_con(decl.type_con) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let params = store.telescope_len(owner.params);
    let owner_params = owner.params;
    let count = params + store.telescope_len(decl.fields);
    let first = kernel.cache.placeholders(count);
    let vars: Vec<Value> = (0..count)
        .map(|at| Value::var(Lvl(first.0.saturating_add(at))))
        .collect();
    let env = Env::new().extend(&vars);
    let mut args: Vec<Value> = vars.iter().take(params as usize).cloned().collect();
    for &index in store.terms(decl.result_indices) {
        args.push(eval(kernel, &env, index)?);
    }
    let result = Value::new(ValueKind::TypeCon(decl.type_con, args));
    if count == 0 {
        return Ok(result);
    }
    Ok(Value::new(ValueKind::Pi(
        Telescope {
            env: Env::new(),
            id: owner_params,
            rest: Some(decl.fields),
        },
        Closure::Value {
            first,
            count,
            value: result,
        },
    )))
}

/// A function: its binders are types, its body is typed under them, and its
/// type is the `Pi` of the binders to the type of the body.
///
/// The type of the body is a value under the binders, and the kernel makes no
/// term, so the `Pi` holds that value with each binder's variable renamed to
/// one of the closure's own.
fn lam_type(
    kernel: &mut Kernel,
    cx: &Context,
    telescope: TelescopeId,
    body: TermId,
    at: Origin,
) -> Result<Value, Refusal> {
    let (inner, _) = open_telescope(kernel, cx, telescope, at)?;
    let body_ty = type_of(kernel, &inner, body)?;
    let base = cx.depth().0;
    let count = inner.depth().0.saturating_sub(base);
    let first = kernel.cache.placeholders(count);
    let map: BTreeMap<Lvl, Value> = (0..count)
        .map(|at| {
            (
                Lvl(base.saturating_add(at)),
                Value::var(Lvl(first.0.saturating_add(at))),
            )
        })
        .collect();
    let value = eval::substitute(kernel, &body_ty, &map)?;
    Ok(Value::new(ValueKind::Pi(
        Telescope::of_term(cx.env().clone(), telescope),
        Closure::Value {
            first,
            count,
            value,
        },
    )))
}

/// A call: the type of the head is a `Pi` of exactly as many binders as there
/// are arguments (`Why::Arity` else), each argument checks against its
/// binder's type with the earlier arguments in it, and the type is the result
/// at the arguments.
fn app_type(
    kernel: &mut Kernel,
    cx: &Context,
    fun: TermId,
    args: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    let fun_ty = type_of(kernel, cx, fun)?;
    let fun_ty = whnf(kernel, &fun_ty)?;
    let ValueKind::Pi(telescope, closure) = fun_ty.kind() else {
        return Err(kernel.refuse(at, Why::Arity));
    };
    let list = binders(kernel, telescope, at)?;
    let args = store.terms(args);
    if list.len() != args.len() {
        return Err(kernel.refuse(at, Why::Arity));
    }
    let mut values = Vec::with_capacity(args.len());
    for (binder, &arg) in list.iter().zip(args) {
        let expected = binder_type(kernel, telescope, binder, &values)?;
        check(kernel, &cx.under(binder.mark), arg, &expected)?;
        values.push(eval(kernel, cx.env(), arg)?);
    }
    open(kernel, closure, &values, at)
}

/// A `let`: its type is a type, its value checks against it, and the body is
/// typed with the binder defined to the value. The type of the body cannot
/// mention the binder, since the binder always stands for its value.
fn let_type(kernel: &mut Kernel, cx: &Context, id: LetId, at: Origin) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.let_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    is_type(kernel, &cx.erased(), data.ty)?;
    let ty = eval(kernel, cx.env(), data.ty)?;
    // Typing reads no mark, but the position of the value is erased when the
    // binding is; the table gives the mark of every `let`, and a binding it
    // does not list is taken to run.
    let mark = kernel
        .info
        .let_marks
        .get(id.index() as usize)
        .copied()
        .unwrap_or(Mark::Many);
    check(kernel, &cx.under(mark), data.value, &ty)?;
    let value = eval(kernel, cx.env(), data.value)?;
    let inner = cx.push(Local {
        ty,
        mark,
        definition: Some(value),
    });
    type_of(kernel, &inner, data.body)
}

/// A tuple: its type term is a type whose normal form is a tuple type of as
/// many binders as there are fields, and each field checks against its
/// binder's type with the earlier fields in it.
fn tuple_type(
    kernel: &mut Kernel,
    cx: &Context,
    ty: TermId,
    fields: Range<TermId>,
    at: Origin,
) -> Result<Value, Refusal> {
    let store = kernel.store;
    is_type(kernel, &cx.erased(), ty)?;
    let tuple_ty = whnf_term(kernel, cx.env(), ty)?;
    let ValueKind::TupleTy(telescope, _) = tuple_ty.kind() else {
        return Err(kernel.refuse_at(ty, Why::Mismatch));
    };
    let list = binders(kernel, telescope, at)?;
    let fields = store.terms(fields);
    if list.len() != fields.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let mut values = Vec::with_capacity(fields.len());
    for (binder, &field) in list.iter().zip(fields) {
        let expected = binder_type(kernel, telescope, binder, &values)?;
        check(kernel, &cx.under(binder.mark), field, &expected)?;
        values.push(eval(kernel, cx.env(), field)?);
    }
    Ok(tuple_ty)
}

/// A projection: the field of a tuple or of a record, at the projections of
/// the earlier fields; or the field in memory of an address or a permission
/// (`lang.md` 2.10). A field past the end, or a base that has no fields, is
/// `Why::Malformed`.
fn proj_type(
    kernel: &mut Kernel,
    cx: &Context,
    base: TermId,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    let base_ty = type_of(kernel, cx, base)?;
    let base_ty = whnf(kernel, &base_ty)?;
    let base_value = eval(kernel, cx.env(), base)?;
    let builtins = *kernel.signature.builtins();
    let earlier = |kernel: &mut Kernel| -> Result<Vec<Value>, Refusal> {
        (0..field)
            .map(|number| eval::project(kernel, &base_value, number, at))
            .collect()
    };
    match base_ty.kind() {
        ValueKind::TupleTy(telescope, _) => {
            let list = binders(kernel, telescope, at)?;
            let Some(binder) = list.get(field as usize) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let earlier = earlier(kernel)?;
            binder_type(kernel, telescope, binder, &earlier)
        }
        ValueKind::TypeCon(id, args) => {
            let (fields, env) = record_fields(kernel, *id, args, at)?;
            let Some(binder) = fields.get(field as usize) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let earlier = earlier(kernel)?;
            eval(kernel, &env.extend(&earlier), binder.ty)
        }
        ValueKind::Global(id, spine) if Some(*id) == builtins.ptr => {
            let [Elim::App(args)] = spine.as_slice() else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let [record] = args.as_slice() else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let field_ty = memory_field(kernel, cx.depth(), record, field, at)?;
            Ok(Value::new(ValueKind::Global(
                *id,
                vec![Elim::App(vec![field_ty])],
            )))
        }
        ValueKind::Global(id, spine) if Some(*id) == builtins.cell_perm => {
            let [Elim::App(args)] = spine.as_slice() else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let [record, ptr, state, part] = args.as_slice() else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let field_ty = memory_field(kernel, cx.depth(), record, field, at)?;
            let field_ptr = eval::project(kernel, ptr, field, at)?;
            let field_state = field_state(kernel, state, &field_ty, field, at)?;
            Ok(Value::new(ValueKind::Global(
                *id,
                vec![Elim::App(vec![
                    field_ty,
                    field_ptr,
                    field_state,
                    part.clone(),
                ])],
            )))
        }
        _ => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// The fields of a record type at its parameters, and the environment the
/// field types stand in (the parameters). A record is a type with exactly one
/// constructor that refines no index (`lang.md` 2.10); anything else is
/// `Why::Malformed`.
fn record_fields(
    kernel: &mut Kernel,
    id: TypeConId,
    args: &[Value],
    at: Origin,
) -> Result<(Vec<Binder>, Env), Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let found = signature.type_con(id).and_then(|decl| {
        let [only] = decl.ctors.as_slice() else {
            return None;
        };
        let ctor = signature.ctor(*only)?;
        let params = store.telescope_len(decl.params) as usize;
        let fields = store.telescope(ctor.fields)?;
        let plain = ctor.result_indices.is_empty() && args.len() == params;
        plain.then(|| fields.to_vec())
    });
    match found {
        Some(fields) => Ok((fields, Env::new().extend(args))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// The type of field `field` of the record `record` in memory, when that
/// field has a path (`lang.md` 2.10): it is not erased, its type mentions no
/// earlier field, and its type has a size. Anything else is
/// `Why::Malformed`.
fn memory_field(
    kernel: &mut Kernel,
    depth: Lvl,
    record: &Value,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    let record = whnf(kernel, record)?;
    let (fields, env) = match record.kind() {
        ValueKind::TupleTy(telescope, _) => {
            (binders(kernel, telescope, at)?, telescope.env.clone())
        }
        ValueKind::TypeCon(id, args) => record_fields(kernel, *id, args, at)?,
        _ => return Err(kernel.refuse(at, Why::Malformed)),
    };
    let Some(binder) = fields.get(field as usize) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if binder.mark == Mark::Erased || mentions(kernel, binder.ty, field, 0)? {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    // The type mentions no earlier field, so what stands for them is never
    // read; the closure variables keep that true of any value it could meet.
    let first = kernel.cache.placeholders(field);
    let unread: Vec<Value> = (0..field)
        .map(|at| Value::var(Lvl(first.0.saturating_add(at))))
        .collect();
    let ty = eval(kernel, &env.extend(&unread), binder.ty)?;
    match size::no_size(kernel, depth, &ty, &[]) {
        Ok(true) => Err(kernel.refuse(at, Why::Malformed)),
        Ok(false) => Ok(ty),
        // Whether the type has a size is not checked here yet.
        Err(refusal) if not_built(&refusal) => Ok(ty),
        Err(refusal) => Err(refusal),
    }
}

/// The state of one field of a cell whose state is `state`: `uninit` when the
/// cell is, and `init` of what the field holds when the cell holds a record
/// taken apart (`lang.md` 2.10). A state in no such form is `Why::Malformed`.
fn field_state(
    kernel: &mut Kernel,
    state: &Value,
    field_ty: &Value,
    field: u32,
    at: Origin,
) -> Result<Value, Refusal> {
    let builtins = *kernel.signature.builtins();
    let state = whnf(kernel, state)?;
    let ValueKind::Ctor(id, args) = state.kind() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if Some(*id) == builtins.uninit {
        return Ok(Value::new(ValueKind::Ctor(*id, vec![field_ty.clone()])));
    }
    if Some(*id) != builtins.init {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let [_, stored] = args.as_slice() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let stored = whnf(kernel, stored)?;
    let held = match stored.kind() {
        ValueKind::Tuple(values) => values.get(field as usize).cloned(),
        ValueKind::Ctor(ctor, values) => match eval::ctor_shape(kernel, *ctor) {
            Some((params, fields)) if values.len() == params + fields => {
                values.get(params + field as usize).cloned()
            }
            _ => None,
        },
        _ => None,
    };
    match held {
        Some(held) => Ok(Value::new(ValueKind::Ctor(
            *id,
            vec![field_ty.clone(), held],
        ))),
        None => Err(kernel.refuse(at, Why::Malformed)),
    }
}

/// True when `term`, read under `depth` binders of its own, mentions one of
/// the `count` variables just outside them. A term the store does not hold
/// counts as mentioning them.
fn mentions(kernel: &mut Kernel, term: TermId, count: u32, depth: u32) -> Result<bool, Refusal> {
    if count == 0 {
        return Ok(false);
    }
    enter(kernel, Origin::CHECKER)?;
    let found = mentions_term(kernel, term, count, depth);
    leave(kernel);
    found
}

fn mentions_term(
    kernel: &mut Kernel,
    term: TermId,
    count: u32,
    depth: u32,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let Some(node) = store.term(term) else {
        return Ok(true);
    };
    let deeper = |by: u32| depth.saturating_add(by);
    let telescope = |kernel: &mut Kernel, id: TelescopeId| -> Result<Option<u32>, Refusal> {
        let Some(list) = store.telescope(id) else {
            return Ok(None);
        };
        for (at, binder) in list.iter().enumerate() {
            let at = u32::try_from(at).unwrap_or(u32::MAX);
            if mentions(kernel, binder.ty, count, deeper(at))? {
                return Ok(None);
            }
        }
        Ok(Some(u32::try_from(list.len()).unwrap_or(u32::MAX)))
    };
    let found = match node {
        Term::Var(ix) => ix.0 >= depth && ix.0 - depth < count,
        Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(_)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Str(_) => false,
        // The goal and the hypotheses of a decided hole are closed.
        Term::Decided(_) => false,
        Term::Pi(id, body) | Term::Lam(id, body) => match telescope(kernel, id)? {
            None => true,
            Some(len) => mentions(kernel, body, count, deeper(len))?,
        },
        Term::TupleTy(id, _) => telescope(kernel, id)?.is_none(),
        Term::App(fun, args) => {
            mentions(kernel, fun, count, depth)? || any(kernel, store.terms(args), count, depth)?
        }
        Term::Let(id) => match store.let_data(id) {
            None => true,
            Some(data) => {
                mentions(kernel, data.ty, count, depth)?
                    || mentions(kernel, data.value, count, depth)?
                    || mentions(kernel, data.body, count, deeper(1))?
            }
        },
        Term::Tuple(ty, fields) => {
            mentions(kernel, ty, count, depth)? || any(kernel, store.terms(fields), count, depth)?
        }
        Term::Proj(base, ..) => mentions(kernel, base, count, depth)?,
        Term::Match(id) => match store.match_data(id) {
            None => true,
            Some(data) => {
                let mut found = mentions(kernel, data.scrutinee, count, depth)?
                    || mentions(kernel, data.motive, count, deeper(1))?;
                for branch in store.branches(data.branches) {
                    if found {
                        break;
                    }
                    let bound = match branch.ctor {
                        Some(ctor) => signature
                            .ctor(ctor)
                            .and_then(|decl| store.telescope(decl.fields))
                            .map(|fields| u32::try_from(fields.len()).unwrap_or(u32::MAX)),
                        None => Some(branch.names.len()),
                    };
                    found = match bound {
                        None => true,
                        Some(bound) => mentions(kernel, branch.body, count, deeper(bound))?,
                    };
                }
                if let (false, Some(default)) = (found, data.default) {
                    found = mentions(kernel, default, count, depth)?;
                }
                found
            }
        },
        Term::Fix(id) => match store.fix_data(id) {
            None => true,
            Some(data) => match telescope(kernel, data.telescope)? {
                None => true,
                Some(len) => {
                    mentions(kernel, data.result, count, deeper(len))?
                        || mentions(kernel, data.body, count, deeper(len).saturating_add(1))?
                }
            },
        },
        Term::Join(id) => match store.join_data(id) {
            None => true,
            Some(data) => {
                mentions(kernel, data.record, count, depth)?
                    || mentions(kernel, data.ptr, count, depth)?
                    || mentions(kernel, data.state, count, depth)?
                    || any(kernel, store.terms(data.perms), count, depth)?
            }
        },
    };
    Ok(found)
}

fn any(kernel: &mut Kernel, terms: &[TermId], count: u32, depth: u32) -> Result<bool, Refusal> {
    for &term in terms {
        if mentions(kernel, term, count, depth)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// A `match`: the scrutinee is typed, and the motive is a type under one
/// binder of the scrutinee's type. The type is the motive at the scrutinee.
/// Which branches there must be and the check of each are in `matching.rs`.
fn match_type(
    kernel: &mut Kernel,
    cx: &Context,
    id: MatchId,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.match_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let scrutinee_ty = type_of(kernel, cx, data.scrutinee)?;
    let motive_cx = cx.erased().push(Local {
        ty: scrutinee_ty,
        mark: Mark::Erased,
        definition: None,
    });
    is_type(kernel, &motive_cx, data.motive)?;
    match matching::type_of_match(kernel, cx, id) {
        Ok(ty) => Ok(ty),
        // The branches are not checked here yet; the type is still the
        // motive at the scrutinee.
        Err(refusal) if not_built(&refusal) => {
            let scrutinee = eval(kernel, cx.env(), data.scrutinee)?;
            eval(kernel, &cx.env().push(scrutinee), data.motive)
        }
        Err(refusal) => Err(refusal),
    }
}

/// A local function or loop: its binders and result are types, and its body
/// checks against the result under the binders and the self name, which has
/// the `Pi`. The `Fix` has that `Pi`, except a loop with no binder, which is
/// its result where it is written (`lang.md` 2.14). An opaque `Fix` stands
/// only in a definition that may not end (`lang.md` 2.8).
fn fix_type(kernel: &mut Kernel, cx: &Context, id: FixId, at: Origin) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.fix_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let (inner, _) = open_telescope(kernel, cx, data.telescope, at)?;
    is_type(kernel, &inner.erased(), data.result)?;
    let pi = Value::new(ValueKind::Pi(
        Telescope::of_term(cx.env().clone(), data.telescope),
        Closure::Term {
            env: cx.env().clone(),
            term: data.result,
        },
    ));
    let result = eval(kernel, inner.env(), data.result)?;
    let body_cx = inner.push(Local {
        ty: pi.clone(),
        mark: Mark::Many,
        definition: None,
    });
    check(kernel, &body_cx, data.body, &result)?;
    if data.unfold == Unfold::Opaque {
        let global = kernel.global;
        let may_not_end = kernel.info.may_not_end.get(global.index() as usize) == Some(&true);
        if !may_not_end {
            return Err(kernel.refuse(at, Why::Ending(global)));
        }
    }
    let stateless = data.kind == FixKind::Loop && kernel.store.telescope_len(data.telescope) == 0;
    Ok(if stateless { result } else { pi })
}

/// A decided hole: its goal is a closed type, and its type is the goal. The
/// evidence is checked by `arith.rs`.
fn decided_type(kernel: &mut Kernel, id: DecidedId, at: Origin) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.decided(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    is_type(kernel, &Context::new().erased(), data.goal)?;
    match arith::check_evidence(kernel, id) {
        Ok(()) => {}
        // The evidence is not checked here yet.
        Err(refusal) if not_built(&refusal) => {}
        Err(refusal) => return Err(refusal),
    }
    eval(kernel, &Env::new(), data.goal)
}

/// A `Join`: the record is a type of a record, the address a `Ptr` of it, the
/// state a `CellState` of it, and each permission one over its field, of one
/// part for all. Its type is the permission over the record. Whether the
/// cells are the right ones is checked by `size.rs`.
fn join_type(kernel: &mut Kernel, cx: &Context, id: JoinId, at: Origin) -> Result<Value, Refusal> {
    let store = kernel.store;
    let builtins = *kernel.signature.builtins();
    let Some(data) = store.join_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let (Some(ptr), Some(cell_perm), Some(cell_state)) =
        (builtins.ptr, builtins.cell_perm, builtins.cell_state)
    else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let named = cx.erased();
    is_type(kernel, &named, data.record)?;
    let record = eval(kernel, cx.env(), data.record)?;
    let ptr_ty = Value::new(ValueKind::Global(
        ptr,
        vec![Elim::App(vec![record.clone()])],
    ));
    check(kernel, &named, data.ptr, &ptr_ty)?;
    let address = eval(kernel, cx.env(), data.ptr)?;
    let state_ty = Value::new(ValueKind::TypeCon(cell_state, vec![record.clone()]));
    check(kernel, &named, data.state, &state_ty)?;
    let state = eval(kernel, cx.env(), data.state)?;

    let perms = store.terms(data.perms);
    let cells = store.numbers(data.cells);
    if perms.len() != cells.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let mut part: Option<Value> = None;
    for (&perm, &cell) in perms.iter().zip(cells) {
        let perm_ty = type_of(kernel, cx, perm)?;
        let perm_ty = whnf(kernel, &perm_ty)?;
        let parts = match perm_ty.kind() {
            ValueKind::Global(head, spine) if *head == cell_perm => match spine.as_slice() {
                [Elim::App(args)] => match args.as_slice() {
                    [ty, place, _, part] => Some((ty.clone(), place.clone(), part.clone())),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        let Some((field_ty, field_ptr, field_part)) = parts else {
            return Err(kernel.refuse_at(perm, Why::Mismatch));
        };
        let wanted_ty = memory_field(kernel, cx.depth(), &record, cell, at)?;
        let wanted_ptr = eval::project(kernel, &address, cell, at)?;
        let depth = cx.depth();
        kernel.cache.place = place(kernel, perm);
        let mut fits = crate::conv::conv(kernel, depth, &field_ty, &wanted_ty)?
            && crate::conv::conv(kernel, depth, &field_ptr, &wanted_ptr)?;
        if let Some(part) = &part {
            fits = fits && crate::conv::conv(kernel, depth, &field_part, part)?;
        }
        if !fits {
            return Err(kernel.refuse_at(perm, Why::Mismatch));
        }
        part.get_or_insert(field_part);
    }
    match size::type_of_join(kernel, cx, id) {
        Ok(ty) => Ok(ty),
        // The cells, and the state each permission is in, are not checked
        // here yet; the type is the permission over the record.
        Err(refusal) if not_built(&refusal) => {
            let Some(part) = part else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            Ok(Value::new(ValueKind::Global(
                cell_perm,
                vec![Elim::App(vec![record, address, state, part])],
            )))
        }
        Err(refusal) => Err(refusal),
    }
}

// ---- the signature ----------------------------------------------------------

/// Checks one global: its type is a type in the empty context, and its body,
/// when it has one, checks against its type. A definition with no body is
/// `Why::NoBody`. The body stands in an erased position when the table of
/// erased definitions says the global is erased.
pub fn check_global(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    let checked = check_global_parts(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_global_parts(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.global(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let cx = Context::new();
    is_type(kernel, &cx.erased(), decl.ty)?;
    let Some(body) = decl.body else {
        return match decl.kind {
            GlobalKind::Def => Err(kernel.refuse_at(decl.ty, Why::NoBody)),
            GlobalKind::Extern | GlobalKind::Axiom => Ok(()),
        };
    };
    let ty = eval(kernel, &Env::new(), decl.ty)?;
    let erased = kernel.info.erased.get(id.index() as usize) == Some(&true);
    let body_cx = if erased { cx.erased() } else { cx };
    check(kernel, &body_cx, body, &ty)
}

/// Checks one type former: its parameters and indices are telescopes of
/// types, and its level is at least the level of every field of every
/// constructor (`lang.md` 1.4). The parameters do not count toward it.
pub fn check_type_con(kernel: &mut Kernel, id: TypeConId) -> Result<(), Refusal> {
    kernel.cache.clear();
    let checked = check_type_con_parts(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_type_con_parts(kernel: &mut Kernel, id: TypeConId) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (params, indices, level) = (decl.params, decl.indices, decl.level);
    let ctors = decl.ctors.clone();
    let cx = Context::new().erased();
    let (after_params, _) = open_telescope(kernel, &cx, params, Origin::CHECKER)?;
    open_telescope(kernel, &after_params, indices, Origin::CHECKER)?;
    let top = kernel.levels.of_core(level);
    for ctor in ctors {
        let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.fields) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let (_, levels) = open_telescope(kernel, &after_params, fields, Origin::CHECKER)?;
        for (field, from) in levels {
            kernel.levels.at_most(field, top, kernel.global, from);
        }
    }
    Ok(())
}

/// Checks one constructor: its fields are a telescope under the parameters of
/// its type, and its result indices check against the index telescope, each
/// with the earlier ones in it.
pub fn check_ctor(kernel: &mut Kernel, id: CtorId) -> Result<(), Refusal> {
    kernel.cache.clear();
    let checked = check_ctor_parts(kernel, id);
    kernel.cache.clear();
    checked
}

fn check_ctor_parts(kernel: &mut Kernel, id: CtorId) -> Result<(), Refusal> {
    let store = kernel.store;
    let Some(decl) = kernel.signature.ctor(id).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(owner) = kernel.signature.type_con(decl.type_con) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (params, indices) = (owner.params, owner.indices);
    let cx = Context::new().erased();
    let (after_params, _) = open_telescope(kernel, &cx, params, Origin::CHECKER)?;
    let (after_fields, _) = open_telescope(kernel, &after_params, decl.fields, Origin::CHECKER)?;
    let Some(index_binders) = store.telescope(indices) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let results = store.terms(decl.result_indices);
    if index_binders.len() != results.len() {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    }
    let index_telescope = Telescope::of_term(after_params.env().clone(), indices);
    let mut values = Vec::with_capacity(results.len());
    for (binder, &result) in index_binders.iter().zip(results) {
        let expected = binder_type(kernel, &index_telescope, binder, &values)?;
        check(kernel, &after_fields, result, &expected)?;
        values.push(eval(kernel, after_fields.env(), result)?);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;

    fn local(n: u64) -> Local {
        Local {
            ty: Value::new(ValueKind::U64(n)),
            mark: Mark::Many,
            definition: None,
        }
    }

    fn number(local: Option<&Local>) -> Option<u64> {
        match local?.ty.kind() {
            ValueKind::U64(n) => Some(*n),
            _ => None,
        }
    }

    #[test]
    fn a_local_is_found_by_its_level_and_by_its_index() {
        let cx = Context::new().push(local(0)).push(local(1));
        assert_eq!(cx.depth(), Lvl(2));
        assert_eq!(number(cx.at_level(Lvl(0))), Some(0));
        assert_eq!(number(cx.at_index(Ix(0))), Some(1));
        assert_eq!(number(cx.at_index(Ix(1))), Some(0));
        assert!(cx.at_index(Ix(2)).is_none());
        assert!(cx.at_level(Lvl(2)).is_none());
    }

    #[test]
    fn pushing_keeps_the_context_it_extends() {
        let outer = Context::new().push(local(7));
        let inner = outer.push(local(8));
        assert_eq!(outer.depth(), Lvl(1));
        assert_eq!(inner.depth(), Lvl(2));
    }

    #[test]
    fn a_bound_local_is_its_variable_and_a_defined_one_its_value() {
        let defined = Local {
            definition: Some(Value::new(ValueKind::U64(9))),
            ..local(0)
        };
        let cx = Context::new().push(local(0)).push(defined);
        let values: Vec<Option<u64>> = cx
            .env()
            .values()
            .iter()
            .map(|value| match value.kind() {
                ValueKind::U64(n) => Some(*n),
                ValueKind::Var(Lvl(level), _) => Some(100 + u64::from(*level)),
                _ => None,
            })
            .collect();
        assert_eq!(values, vec![Some(9), Some(100)]);
    }

    #[test]
    fn a_position_is_erased_under_an_erased_binder_only() {
        let cx = Context::new();
        assert_eq!(cx.position(), Position::Runtime);
        assert_eq!(cx.under(Mark::Erased).position(), Position::Erased);
        assert_eq!(cx.under(Mark::One).position(), Position::Runtime);
        assert_eq!(cx.erased().under(Mark::Many).position(), Position::Erased);
        // A local pushed keeps the position of the context.
        assert_eq!(cx.erased().push(local(0)).position(), Position::Erased);
    }

    #[test]
    fn a_literal_has_its_builtin_type_and_none_without_it() {
        let mut program = Program::new();
        let term = program.store.add(Term::U64(1), Origin(3));
        let kernel_refuses = {
            let mut kernel = program.kernel();
            type_of(&mut kernel, &Context::new(), term)
                .err()
                .map(|refusal| refusal.why)
        };
        assert_eq!(kernel_refuses, Some(Why::Malformed));
    }
}
