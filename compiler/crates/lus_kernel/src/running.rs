//! What a term mentions where it runs (rule 6 of `lang.md` 1.3). A
//! definition, or a loop, whose body mentions an action where it runs is an
//! action: a mention is enough, a call is not needed, as 2.8 reads what may
//! not end. A mention runs unless it stands in an erased position (1.1): a
//! type, an argument for a binder held at `ghost`, the value of a binding
//! written `ghost`. The name of a definition given as a field of a constructor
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

use lus_term::store::Terms;
use std::collections::BTreeSet;
use std::rc::Rc;

use lus_term::ids::{Class, GlobalId, Lvl, Origin, TermId};
use lus_term::term::{Form, Term, Written};

use crate::eval::{binder_type, binders, eval, whnf};
use crate::typing::{self, Context, Local};
use crate::value::{Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class, ending, forms};

/// What a term mentions where it runs.
///
/// # Invariants
///
/// `outside` holds indices counted from the last local of the scope around the
/// term, and only those the term names; `globals` leaves out the names held as
/// fields of a constructor or a tuple, which run nothing.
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
///
/// # Cost
///
/// Walks the body as a tree with a list of its own and no table of seen terms:
/// a subterm reached by two paths is walked twice, and one in a type or an erased
/// position is skipped. At each call it reads the callee's type once
/// ([`crate::eval::eval`], [`crate::eval::whnf`], then a class
/// [`crate::class::counting`] for every binder of the callee, each among the
/// binders before it), so a call costs the square of the arity of its callee, and
/// at each `Fix`, function or variable callee it builds `depth` variables for the
/// scope, so a body costs the square of the depth of its binders as well. A
/// projection of a closed value adds one evaluation and one reduction.
///
/// # Mirrors
///
/// `lus_core::check::action::runs_an_action`, what a term runs and so whether it is
/// an action, rule 6 of `lang.md` 1.3.
///
/// # Called by
///
/// `crate::action::called_by`, `crate::action::runs_loop_that_acts`,
/// `crate::action::read_loop_body`.
pub(crate) fn mentions<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
            Term::Global(id, ..) => {
                found.globals.insert(id);
            }
            Term::App(head, args) => {
                let args = store.terms(args);
                let erased = erased_args(kernel, &scope, head, args.len())?;
                let builds = matches!(store.term(head), Some(Term::Ctor(_, ..)));
                todo.push((head, scope.clone()));
                for (place, &arg) in args.iter().enumerate() {
                    if erased.get(place).copied().unwrap_or(false) {
                        continue;
                    }
                    if builds && matches!(store.term(arg), Some(Term::Global(..))) {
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
                // A `match` on an address runs its address, and the value
                // in the cell it takes apart is erased (`lang.md` 2.6).
                match data.place {
                    Some(place) => todo.push((place.at, scope.clone())),
                    None => todo.push((data.scrutinee, scope.clone())),
                }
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
                    if !matches!(store.term(field), Some(Term::Global(..))) {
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
                    if let ValueKind::Global(id, spine, ..) = whnf(kernel, &value)?.kind()
                        && spine.is_empty()
                    {
                        found.globals.insert(*id);
                    }
                }
                todo.push((base, scope));
            }
            // The checker runs the term of a `constant`: the body holds its
            // value form only (2.15).
            Term::Const(_, form) => todo.push((form, scope)),
            // A `cast` runs its value: its types and its proof are erased
            // (`lang.md` 1.5).
            Term::Cast(range) => match crate::eval::cast_parts(store, range) {
                Some(parts) => todo.push((parts.value, scope)),
                None => return Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
            },
            // A proof runs nothing: every part of it is erased.
            Term::Ap(_) => {}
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
            Term::TypeCon(_, ..)
            | Term::Ctor(_, ..)
            | Term::Meta(_)
            | Term::MetaIn(..)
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
fn closed_path<S: Terms>(kernel: &Kernel<'_, S>, term: TermId) -> bool {
    let mut at = term;
    loop {
        match kernel.store.term(at) {
            Some(Term::Proj(base, _, _)) => at = base,
            Some(Term::Global(..)) => return true,
            _ => return false,
        }
    }
}

/// The scope with the binders of `telescope` bound after it, each with its
/// type.
fn bind_telescope<S: Terms>(
    kernel: &Kernel<'_, S>,
    scope: &Scope,
    telescope: lus_term::ids::TelescopeId,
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
/// written `ghost`, or its type is of class `ghost`, and it is no call that stands
/// in code whatever it gives (rule 6 of `lang.md` 1.3). A value that may not
/// end runs where it is written whatever its class, written `ghost` too (2.8).
fn erased_binding<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
fn in_code<S: Terms>(kernel: &Kernel<'_, S>, value: TermId) -> bool {
    let store = kernel.store;
    if forms::form_of(kernel, value).is_some_and(Form::acts) {
        return true;
    }
    let Some(Term::App(head, _)) = store.term(value) else {
        return false;
    };
    match store.term(head) {
        Some(Term::Global(id, ..)) => {
            kernel.is_action(id) || crate::listed_endless(kernel.info, id)
        }
        Some(Term::Var(_) | Term::Proj(..) | Term::App(..)) => true,
        _ => false,
    }
}

/// For a call of `head` with `count` arguments among the binders of
/// `scope`, which arguments stand in an erased position: those for a
/// parameter of a constructor's type, of a type former, of a decided hole,
/// and for a binder held at `ghost` of the callee's type. A callee whose type is
/// not written in reach has none.
fn erased_args<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    scope: &Scope,
    head: TermId,
    count: usize,
) -> Result<Vec<bool>, Refusal> {
    let store = kernel.store;
    let telescope = match store.term(head) {
        Some(Term::TypeCon(_, ..) | Term::Decided(_)) => return Ok(vec![true; count]),
        Some(Term::Global(id, ..)) => {
            let Some(decl) = kernel.signature.global(id).copied() else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            let ty = eval(kernel, &Env::new(), decl.ty)?;
            match whnf(kernel, &ty)?.kind() {
                ValueKind::Pi(telescope, _, _) => return closed_flags(kernel, telescope),
                _ => return Ok(Vec::new()),
            }
        }
        Some(Term::Ctor(id, ..)) => match typing::ctor_telescope(kernel, id) {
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

/// Which binders of a closed telescope are held at `ghost`: written `ghost`, or of
/// a type of class `ghost`, each read among the binders before it.
fn closed_flags<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    telescope: &Telescope,
) -> Result<Vec<bool>, Refusal> {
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
/// held at `ghost`. The variables of the scope have no type in reach, so a
/// binder whose class rests on one is read as one that runs.
fn open_flags<S: Terms>(
    kernel: &mut Kernel<'_, S>,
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
