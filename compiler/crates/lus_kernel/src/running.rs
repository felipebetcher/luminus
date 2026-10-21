//! What a term mentions where it runs (rule 6 of `lang.md` 1.3). A
//! definition, or a loop, whose body mentions an action where it runs is an
//! action: a mention is enough, a call is not needed, as 2.8 reads what may
//! not end. A mention runs unless it stands in an erased position (1.1): a
//! type, an argument for a binder held at `0`, the value of a binding
//! written `0`. The name of a definition given as a field of a constructor
//! or a tuple is held there and runs nothing, as in an instance of a trait.
//!
//! A projection of a closed value is read through where it reduces: the
//! name it gives is mentioned where the projection stands. A name held in a
//! field that is not projected there runs nothing.
//!
//! The positions are read off the terms: the type of a global or of a
//! constructor called is in the signature, and the type of a function
//! written in place, of a loop or of a local is in the term that binds it.
//! A binder whose class rests on a variable of the scope is read as one
//! that runs, as a class not known counts in the program (rule 2 of 1.3).
//!
//! A call through a function value is a mention of an action by the type
//! of its callee, which only the types of the locals tell: see
//! [`calls_through_once`].

use std::collections::BTreeSet;
use std::rc::Rc;

use lus_core::check::Kind;
use lus_core::ids::{Class, GlobalId, Lvl, Origin, TelescopeId, TermId};
use lus_core::term::{FixKind, Form, Term, Written};

use crate::eval::{binder_type, binders, declared_type, eval, whnf};
use crate::typing::{self, Closedness, Context, Local};
use crate::value::{Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class, ending, forms, matching};

/// What a term mentions where it runs.
#[derive(Clone, Debug, Default)]
pub(crate) struct Mentions {
    /// The globals, but for those held as fields.
    pub(crate) globals: BTreeSet<GlobalId>,
    /// The locals of the scope around the term that it names, each by its
    /// index among them, the last bound first.
    pub(crate) outside: BTreeSet<u32>,
    /// True when it runs a loop that is an action by its type: a loop is a
    /// function called where it is written (2.14). What makes a loop one by
    /// its body is mentioned here too.
    pub(crate) acting_loop: bool,
}

/// The type a binder is declared with, as a term among the binders before
/// it, and how many binders those are.
pub(crate) type Declared = Option<(TermId, u32)>;

/// The binders in scope at a point of the walk, the last bound first: the
/// type each was declared with, as a term among the binders before it, and
/// how many binders those are. `None` for a binder whose type the term does
/// not write, as a field a pattern binds.
#[derive(Clone, Default)]
struct Scope(Option<Rc<(Declared, Scope)>>, u32);

impl Scope {
    fn push(&self, binder: Declared) -> Scope {
        Scope(
            Some(Rc::new((binder, self.clone()))),
            self.1.saturating_add(1),
        )
    }

    fn depth(&self) -> u32 {
        self.1
    }

    /// The binder at index `ix`, when it is in the scope.
    fn get(&self, ix: u32) -> Option<Declared> {
        let mut at = self;
        for _ in 0..ix {
            at = &at.0.as_ref()?.1;
        }
        at.0.as_ref().map(|node| node.0)
    }
}

/// What `body` mentions where it runs. It stands under `outer` locals of
/// the scope around it, whose types are not in reach, and then `own`
/// binders, the first bound first, each with its type as a term among the
/// binders before it and how many those are.
pub(crate) fn mentions(
    kernel: &mut Kernel,
    body: TermId,
    outer: u32,
    own: &[Declared],
) -> Result<Mentions, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let mut scope = Scope::default();
    for _ in 0..outer {
        scope = scope.push(None);
    }
    for binder in own {
        scope = scope.push(*binder);
    }
    let mut found = Mentions::default();
    let mut todo: Vec<(TermId, Scope)> = vec![(body, scope)];
    while let Some((at, scope)) = todo.pop() {
        let Some(node) = store.term(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        match node {
            Term::Var(ix) => {
                let Some(level) = scope.depth().checked_sub(ix.0.saturating_add(1)) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                if level < outer {
                    found.outside.insert(outer - 1 - level);
                }
            }
            Term::Global(id) => {
                found.globals.insert(id);
            }
            Term::App(head, args) => {
                let args = store.terms(args);
                let erased = erased_args(kernel, &scope, head, args.len())?;
                let builds = matches!(store.term(head), Some(Term::Ctor(_)));
                todo.push((head, scope.clone()));
                for (place, &arg) in args.iter().enumerate() {
                    if erased.get(place).copied().unwrap_or(false) {
                        continue;
                    }
                    if builds && matches!(store.term(arg), Some(Term::Global(_))) {
                        continue;
                    }
                    todo.push((arg, scope.clone()));
                }
            }
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                if !erased_binding(kernel, &scope, data.written, data.ty, data.value)? {
                    todo.push((data.value, scope.clone()));
                }
                let inner = scope.push(Some((data.ty, scope.depth())));
                todo.push((data.body, inner));
            }
            Term::Lam(telescope, body) => {
                let inner = bind_telescope(kernel, &scope, telescope)?;
                todo.push((body, inner));
            }
            Term::Fix(id) => {
                let Some(data) = store.fix_data(id) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                if crate::action::loop_acts_by_type(kernel, id, &variables(scope.depth()))? {
                    found.acting_loop = true;
                }
                // The body stands under the states and the name of the
                // function or loop itself.
                let inner = bind_telescope(kernel, &scope, data.telescope)?.push(None);
                todo.push((data.body, inner));
            }
            Term::Match(id) => {
                let Some(data) = store.match_data(id) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                todo.push((data.scrutinee, scope.clone()));
                for branch in store.branches(data.branches) {
                    let Some(fields) = ending::branch_fields(store, signature, branch) else {
                        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                    };
                    let bound = fields.saturating_add(store.telescope_len(branch.hypotheses));
                    let mut inner = scope.clone();
                    for _ in 0..bound {
                        inner = inner.push(None);
                    }
                    todo.push((branch.body, inner));
                }
                if let Some(default) = data.default {
                    todo.push((default, scope.clone()));
                }
            }
            Term::Tuple(_, fields) => {
                for &field in store.terms(fields) {
                    if !matches!(store.term(field), Some(Term::Global(_))) {
                        todo.push((field, scope.clone()));
                    }
                }
            }
            Term::Proj(base, _, _) => {
                // A projection of a closed value reduces to what the value
                // holds there, as 3.1 reads a closed call and rule 6 a
                // closed argument: `ops.run`, with `ops = .Ops(run =
                // boxed)`, is a mention of `boxed` where it stands.
                if closed_path(kernel, at) {
                    let value = eval(kernel, &Env::new(), at)?;
                    if let ValueKind::Global(id, spine) = whnf(kernel, &value)?.kind()
                        && spine.is_empty()
                    {
                        found.globals.insert(*id);
                    }
                }
                todo.push((base, scope));
            }
            // The checker runs the term of a `const`: the body holds its
            // value form only (2.15).
            Term::Const(_, form) => todo.push((form, scope)),
            Term::List(_, items) => {
                for &item in store.terms(items) {
                    todo.push((item, scope.clone()));
                }
            }
            Term::Repeat(_, item, _) => todo.push((item, scope)),
            Term::Form(_) => {
                let Some(parts) = ending::parts(store, signature, node) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                for part in parts {
                    let mut inner = scope.clone();
                    for _ in 0..part.under {
                        inner = inner.push(None);
                    }
                    todo.push((part.term, inner));
                }
            }
            // A type, a proof the checker decided, and what holds no term.
            Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Decided(_)
            | Term::Array(..) => {}
        }
    }
    Ok(found)
}

/// True when `term` is a projection, or a projection of one and so on, of
/// a global: a closed value, which evaluates in no scope.
fn closed_path(kernel: &Kernel, term: TermId) -> bool {
    let mut at = term;
    loop {
        match kernel.store.term(at) {
            Some(Term::Proj(base, _, _)) => at = base,
            Some(Term::Global(_)) => return true,
            _ => return false,
        }
    }
}

/// The scope with the binders of `telescope` bound after it, each with its
/// type.
fn bind_telescope(
    kernel: &Kernel,
    scope: &Scope,
    telescope: lus_core::ids::TelescopeId,
) -> Result<Scope, Refusal> {
    let Some(list) = kernel.store.telescope(telescope) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let mut inner = scope.clone();
    for binder in list {
        let depth = inner.depth();
        inner = inner.push(Some((binder.ty, depth)));
    }
    Ok(inner)
}

/// The environment of `depth` variables, each its own level.
fn variables(depth: u32) -> Env {
    let vars: Vec<Value> = (0..depth).map(|level| Value::var(Lvl(level))).collect();
    Env::new().extend(&vars)
}

/// True when the value `value` of a binding written `written`, of the type
/// `ty` among the binders of `scope`, stands in an erased position: it is
/// written `0`, or its type is of class `0`, and it is no call that stands
/// in code whatever it gives (rule 6 of `lang.md` 1.3). A value that may not
/// end runs where it is written whatever its class, written `0` too (2.8).
fn erased_binding(
    kernel: &mut Kernel,
    scope: &Scope,
    written: Written,
    ty: TermId,
    value: TermId,
) -> Result<bool, Refusal> {
    if typing::may_not_end(kernel, value) {
        return Ok(false);
    }
    if written == Written::Ghost {
        return Ok(true);
    }
    let ty = eval(kernel, &variables(scope.depth()), ty)?;
    if class::counting(kernel, &Context::new(), written, &ty)? != Class::Zero {
        return Ok(false);
    }
    Ok(!in_code(kernel, value))
}

/// True when `value` is a call that stands in code whatever the class of
/// what it gives: a call of an action or of what may not end, a call
/// through a function value, or a form that makes or takes a token (rule 6
/// of `lang.md` 1.3, 2.8, 2.10).
fn in_code(kernel: &Kernel, value: TermId) -> bool {
    let store = kernel.store;
    if forms::form_of(kernel, value).is_some_and(Form::acts) {
        return true;
    }
    let Some(Term::App(head, _)) = store.term(value) else {
        return false;
    };
    match store.term(head) {
        Some(Term::Global(id)) => {
            kernel.is_action(id) || kernel.info.may_not_end.get(id.index() as usize) == Some(&true)
        }
        Some(Term::Var(_) | Term::Proj(..) | Term::App(..)) => true,
        _ => false,
    }
}

/// For a call of `head` with `count` arguments among the binders of
/// `scope`, which arguments stand in an erased position: those for a
/// parameter of a constructor's type, of a type former, of a decided hole,
/// and for a binder held at `0` of the callee's type. A callee whose type is
/// not written in reach has none.
fn erased_args(
    kernel: &mut Kernel,
    scope: &Scope,
    head: TermId,
    count: usize,
) -> Result<Vec<bool>, Refusal> {
    let store = kernel.store;
    let telescope = match store.term(head) {
        Some(Term::TypeCon(_) | Term::Decided(_)) => return Ok(vec![true; count]),
        Some(Term::Global(id)) => {
            let Some(decl) = kernel.signature.global(id).copied() else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let ty = eval(kernel, &Env::new(), decl.ty)?;
            match whnf(kernel, &ty)?.kind() {
                ValueKind::Pi(telescope, _, _) => return closed_flags(kernel, telescope),
                _ => return Ok(Vec::new()),
            }
        }
        Some(Term::Ctor(id)) => match typing::ctor_telescope(kernel, id) {
            Some(telescope) => return closed_flags(kernel, &telescope),
            None => return Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
        },
        Some(Term::Lam(telescope, _)) => Telescope::of_term(variables(scope.depth()), telescope),
        Some(Term::Fix(id)) => {
            let Some(data) = store.fix_data(id) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            Telescope::of_term(variables(scope.depth()), data.telescope)
        }
        Some(Term::Var(ix)) => {
            let Some(Some((ty, depth))) = scope.get(ix.0) else {
                return Ok(Vec::new());
            };
            let ty = eval(kernel, &variables(depth), ty)?;
            match whnf(kernel, &ty)?.kind() {
                ValueKind::Pi(telescope, _, _) => telescope.clone(),
                _ => return Ok(Vec::new()),
            }
        }
        _ => return Ok(Vec::new()),
    };
    open_flags(kernel, &telescope, scope.depth())
}

/// Which binders of a closed telescope are held at `0`: written `0`, or of
/// a type of class `0`, each read among the binders before it.
fn closed_flags(kernel: &mut Kernel, telescope: &Telescope) -> Result<Vec<bool>, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut inner = Context::new();
    let mut vars = Vec::with_capacity(list.len());
    let mut flags = Vec::with_capacity(list.len());
    for binder in &list {
        let ty = binder_type(kernel, telescope, binder, &vars)?;
        let class = class::counting(kernel, &inner, binder.written, &ty)?;
        flags.push(class == Class::Zero);
        vars.push(Value::var(inner.depth()));
        inner = inner.push(Local {
            ty,
            definition: None,
        });
    }
    Ok(flags)
}

/// Which binders of a telescope among `depth` variables of the scope are
/// held at `0`. The variables of the scope have no type in reach, so a
/// binder whose class rests on one is read as one that runs.
fn open_flags(
    kernel: &mut Kernel,
    telescope: &Telescope,
    depth: u32,
) -> Result<Vec<bool>, Refusal> {
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut vars = Vec::with_capacity(list.len());
    let mut flags = Vec::with_capacity(list.len());
    for (place, binder) in list.iter().enumerate() {
        let ty = binder_type(kernel, telescope, binder, &vars)?;
        let class = class::counting(kernel, &Context::new(), binder.written, &ty)?;
        flags.push(class == Class::Zero);
        let level = depth.saturating_add(u32::try_from(place).unwrap_or(u32::MAX));
        vars.push(Value::var(Lvl(level)));
    }
    Ok(flags)
}

/// True when `body`, the body of a definition of the kind `kind`, calls
/// where it runs through a function value of a type that takes or gives a
/// value used once (rule 6 of `lang.md` 1.3): a parameter, a field of a key,
/// a local, a function written where it is called. Such a call is a mention
/// of an action, as a call of an action by its name is, so `ops.take(n)`
/// makes an action of the body it stands in as `take(n)` does. A call
/// through a function value held at `0` or `tracked` is none: nothing there
/// runs (1.2, 2.4). A call by a name is read by the table, and a loop by
/// [`mentions`].
///
/// The positions are those [`mentions`] reads, with the locals typed: what
/// the callee holds at `0` is read off its type, and an erased callee holds
/// every binder there (1.2).
pub(crate) fn calls_through_once(
    kernel: &mut Kernel,
    body: TermId,
    kind: Kind,
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let signature = kernel.signature;
    let mut todo: Vec<(TermId, Context)> = match store.term(body) {
        Some(Term::Lam(telescope, inner)) => {
            vec![(
                inner,
                open_function(kernel, &Context::new(), telescope, kind)?,
            )]
        }
        _ => vec![(body, Context::new())],
    };
    while let Some((at, cx)) = todo.pop() {
        let Some(node) = store.term(at) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let origin = store.origin(at).unwrap_or(Origin::CHECKER);
        match node {
            Term::App(head, args) => {
                if acts_through(kernel, &cx, head)? {
                    return Ok(true);
                }
                let args = store.terms(args);
                let erased = erased_at(kernel, &cx, head, args, origin)?;
                let builds = matches!(store.term(head), Some(Term::Ctor(_)));
                todo.push((head, cx.clone()));
                for (place, &arg) in args.iter().enumerate() {
                    if erased.get(place).copied().unwrap_or(false) {
                        continue;
                    }
                    if builds && matches!(store.term(arg), Some(Term::Global(_))) {
                        continue;
                    }
                    todo.push((arg, cx.clone()));
                }
            }
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(kernel.refuse(origin, Why::Malformed));
                };
                let ty = eval(kernel, cx.env(), data.ty)?;
                let class = class::counting(kernel, &cx, data.written, &ty)?;
                let unending = typing::may_not_end(kernel, data.value);
                let code = in_code(kernel, data.value);
                let erased = !unending
                    && (data.written == Written::Ghost || (class == Class::Zero && !code));
                if !erased {
                    todo.push((data.value, cx.clone()));
                }
                // A call that is no term gives a value no other is: it is
                // read as a variable, as what may not end is.
                let definition = match unending || code {
                    true => None,
                    false => Some(eval(kernel, cx.env(), data.value)?),
                };
                let local = Local { ty, definition };
                let mut inner = cx.push_as(local, Closedness::As(data.value, cx.depth()));
                match class {
                    Class::Zero => inner = inner.last_held_at_zero(),
                    Class::Tracked => inner = inner.last_held_tracked(),
                    Class::One | Class::Many => {}
                }
                todo.push((data.body, inner));
            }
            Term::Lam(telescope, inner) => {
                todo.push((inner, open_function(kernel, &cx, telescope, Kind::Runs)?));
            }
            Term::Fix(id) => {
                let Some(data) = store.fix_data(id) else {
                    return Err(kernel.refuse(origin, Why::Malformed));
                };
                // The body stands under the states and the name the function
                // or the loop calls itself by, a code address.
                let named = typing::self_type(kernel, &cx, id, origin)?;
                let closedness = match data.kind {
                    FixKind::Function => Closedness::Closed,
                    FixKind::Loop => Closedness::ByType,
                };
                let inner = open_function(kernel, &cx, data.telescope, Kind::Runs)?;
                let local = Local {
                    ty: named,
                    definition: None,
                };
                todo.push((data.body, inner.push_as(local, closedness)));
            }
            Term::Match(id) => {
                let Some(data) = store.match_data(id) else {
                    return Err(kernel.refuse(origin, Why::Malformed));
                };
                todo.push((data.scrutinee, cx.clone()));
                if let Some(default) = data.default {
                    todo.push((default, cx.clone()));
                }
                let branches = store.branches(data.branches);
                if branches.is_empty() {
                    continue;
                }
                let ty = typing::checked_type(kernel, &cx, data.scrutinee)?;
                let ty = whnf(kernel, &ty)?;
                // A value held at `0` or `tracked` holds its fields out of
                // the program (`lang.md` 2.4).
                let whole = held_at_zero(kernel, &cx, data.scrutinee)?
                    || matches!(
                        class::class_of(kernel, &cx, &ty)?,
                        class::Class4::Zero | class::Class4::Tracked
                    );
                let params: Option<Vec<Value>> = match ty.kind() {
                    ValueKind::TypeCon(type_con, args) => {
                        let Some(decl) = signature.type_con(*type_con) else {
                            return Err(kernel.refuse(origin, Why::Malformed));
                        };
                        let count = store.telescope_len(decl.params) as usize;
                        Some(args.iter().take(count).cloned().collect())
                    }
                    ValueKind::TupleTy(..) => None,
                    _ => return Err(kernel.refuse(origin, Why::Malformed)),
                };
                for branch in branches {
                    let taking = match (&params, branch.ctor) {
                        (Some(params), Some(ctor)) => Some((ctor, params.as_slice())),
                        (None, None) => None,
                        _ => return Err(kernel.refuse(origin, Why::Malformed)),
                    };
                    let scope = matching::branch_scope(kernel, &cx, &data, &ty, taking, origin)?;
                    let mut inner = scope.outer;
                    for field in scope.fields {
                        let zero = whole
                            || field.written == Written::Ghost
                            || class::class_of(kernel, &inner, &field.ty)? == class::Class4::Zero;
                        let lvl = inner.depth();
                        let defined = field.definition.is_some();
                        let local = Local {
                            ty: field.ty,
                            definition: field.definition,
                        };
                        inner = inner.push_as(local, Closedness::As(data.scrutinee, cx.depth()));
                        if zero {
                            inner = inner.last_held_at_zero();
                        }
                        if defined {
                            inner = inner.with_refined([lvl]);
                        }
                    }
                    let Some(hypotheses) = store.telescope(branch.hypotheses) else {
                        return Err(kernel.refuse(origin, Why::Malformed));
                    };
                    for hypothesis in hypotheses {
                        let ty = eval(kernel, inner.env(), hypothesis.ty)?;
                        let local = Local {
                            ty,
                            definition: None,
                        };
                        inner = inner.push_as(local, Closedness::Closed).last_held_at_zero();
                    }
                    todo.push((branch.body, inner));
                }
            }
            Term::Tuple(_, fields) => {
                for &field in store.terms(fields) {
                    if !matches!(store.term(field), Some(Term::Global(_))) {
                        todo.push((field, cx.clone()));
                    }
                }
            }
            Term::Proj(base, _, _) => todo.push((base, cx)),
            // The checker runs the term of a `const`: the body holds its
            // value form only (2.15).
            Term::Const(_, form) => todo.push((form, cx)),
            Term::List(_, items) => {
                for &item in store.terms(items) {
                    todo.push((item, cx.clone()));
                }
            }
            Term::Repeat(_, item, _) => todo.push((item, cx)),
            // A type a form names, and the content a mend names, are erased
            // (2.10).
            Term::Form(id) => {
                let Some(form) = store.form(id) else {
                    return Err(kernel.refuse(origin, Why::Malformed));
                };
                for part in store.form_code_parts(form) {
                    todo.push((part, cx.clone()));
                }
            }
            // A name, a literal, a type and a proof the checker decided.
            Term::Var(_)
            | Term::Global(_)
            | Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Decided(_)
            | Term::Array(..) => {}
        }
    }
    Ok(false)
}

/// `cx` with the binders of `telescope` after it, each held as a function
/// of the kind `kind` holds it (`lang.md` 1.2): every one at `0` in an
/// erased function; in a tracked one, one declared `*` at `0` and the
/// others `tracked`; in one that runs, as declared. A key is in the program
/// where the callee uses it (2.15).
fn open_function(
    kernel: &mut Kernel,
    cx: &Context,
    telescope: TelescopeId,
    kind: Kind,
) -> Result<Context, Refusal> {
    let Some(list) = kernel.store.telescope(telescope) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let mut inner = cx.clone();
    for binder in list {
        let ty = eval(kernel, inner.env(), binder.ty)?;
        let counted = class::counting(kernel, &inner, binder.written, &ty)?;
        let (zero, tracked) = match kind {
            Kind::Runs => (counted == Class::Zero, counted == Class::Tracked),
            Kind::Erased => (true, false),
            Kind::Tracked => (
                matches!(counted, Class::Zero | Class::Many),
                matches!(counted, Class::One | Class::Tracked),
            ),
        };
        let zero = zero && !binder.key;
        let closedness = match (binder.key, zero) {
            (true, _) => Closedness::Key,
            (false, true) => Closedness::Closed,
            (false, false) => Closedness::ByType,
        };
        let local = Local {
            ty,
            definition: None,
        };
        inner = inner.push_as(local, closedness);
        if zero {
            inner = inner.last_held_at_zero();
        }
        if tracked {
            inner = inner.last_held_tracked();
        }
    }
    Ok(inner)
}

/// True when a call of `head` in `cx` is a call through a function value
/// of a type that takes or gives a value used once, held in the program
/// (rule 6 of `lang.md` 1.3). A name, a constructor, a type former and a
/// decided hole are no function value, and a loop is called where it is
/// written (2.14).
fn acts_through(kernel: &mut Kernel, cx: &Context, head: TermId) -> Result<bool, Refusal> {
    let store = kernel.store;
    match store.term(head) {
        Some(Term::Global(_) | Term::Ctor(_) | Term::TypeCon(_) | Term::Decided(_)) => {
            return Ok(false);
        }
        Some(Term::Fix(id)) if store.fix_data(id).map(|data| data.kind) == Some(FixKind::Loop) => {
            return Ok(false);
        }
        _ => {}
    }
    if held_at_zero(kernel, cx, head)? {
        return Ok(false);
    }
    let ty = typing::checked_type(kernel, cx, head)?;
    let ty = whnf(kernel, &ty)?;
    if class::kind_of_function(kernel, cx, &ty)?.is_none_or(|kind| kind == Kind::Erased) {
        return Ok(false);
    }
    class::takes_or_gives_once_in(kernel, cx, &ty)
}

/// True when `term` in `cx` is a local, or a projection of a projection,
/// and so on, of one, that is held at `0` or `tracked`, or whose type is of
/// class `0`: it is out of the program (`lang.md` 1.2, 2.4).
fn held_at_zero(kernel: &mut Kernel, cx: &Context, term: TermId) -> Result<bool, Refusal> {
    let mut at = term;
    loop {
        match kernel.store.term(at) {
            Some(Term::Proj(base, _, _)) => at = base,
            Some(Term::Var(ix)) => {
                let Some(lvl) = Lvl::of_index(cx.depth(), ix) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                let Some(ty) = cx.at_level(lvl).map(|local| local.ty.clone()) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                return Ok(cx.zero_at(lvl)
                    || cx.tracked_at(lvl)
                    || class::class_of(kernel, cx, &ty)? == class::Class4::Zero);
            }
            _ => return Ok(false),
        }
    }
}

/// For a call of `head` with `args` in `cx`, which arguments stand in an
/// erased position (`lang.md` 1.1, 1.2): all of them for a type former, a
/// decided hole and an erased function; for a tracked function, those for a
/// binder declared `0` or `*`; for any other callee, those for a binder held
/// at `0`. A callee that is no function has none.
fn erased_at(
    kernel: &mut Kernel,
    cx: &Context,
    head: TermId,
    args: &[TermId],
    at: Origin,
) -> Result<Vec<bool>, Refusal> {
    let store = kernel.store;
    let (telescope, kind) = match store.term(head) {
        Some(Term::TypeCon(_) | Term::Decided(_)) => return Ok(vec![true; args.len()]),
        Some(Term::Ctor(id)) => match typing::ctor_telescope(kernel, id) {
            Some(telescope) => (telescope, Some(Kind::Runs)),
            None => return Err(kernel.refuse(at, Why::Malformed)),
        },
        Some(Term::Global(id)) => {
            let ty = declared_type(kernel, id, at)?;
            match whnf(kernel, &ty)?.kind() {
                ValueKind::Pi(telescope, _, _) => {
                    (telescope.clone(), class::kind_of_global(kernel, id, at)?)
                }
                _ => return Ok(Vec::new()),
            }
        }
        _ => {
            let ty = typing::checked_type(kernel, cx, head)?;
            let ty = whnf(kernel, &ty)?;
            match ty.kind() {
                ValueKind::Pi(telescope, _, _) => {
                    (telescope.clone(), class::kind_of_function(kernel, cx, &ty)?)
                }
                _ => return Ok(Vec::new()),
            }
        }
    };
    if kind == Some(Kind::Erased) {
        return Ok(vec![true; args.len()]);
    }
    let list = binders(kernel, &telescope, at)?;
    let mut values = Vec::with_capacity(args.len());
    let mut flags = Vec::with_capacity(args.len());
    for (binder, &arg) in list.iter().zip(args) {
        let ty = binder_type(kernel, &telescope, binder, &values)?;
        let class = class::counting(kernel, cx, binder.written, &ty)?;
        flags.push(match kind {
            Some(Kind::Tracked) => matches!(class, Class::Zero | Class::Many),
            _ => class == Class::Zero,
        });
        values.push(eval(kernel, cx.env(), arg)?);
    }
    Ok(flags)
}
