//! What the optimizer may be told of an address a function takes
//! (`lang.md` 5): whether every use of the cells behind it goes through it.
//!
//! A right follows the token, and an address is copied, so nothing is read
//! off a signature but which tokens start at the parameter. The body says
//! the rest. For one parameter `p` of type `Pointer(T)`, the walk gives each
//! term one of a few answers:
//!
//! - an **address** made from `p`: `p` itself, a binding of one, a field of
//!   one, `index` and `slice` of one;
//! - a **token** of `p`: a parameter whose type is an access or a shell at
//!   an address made from `p`, and what the moves of the checker and the
//!   reads and writes at an address made from `p` give back for one;
//! - **clean**: nothing of `p` is in it;
//! - a **mention**: a value that holds an address made from `p` and no
//!   token, which is harmless where nothing runs and refused where it does;
//! - **mixed**: anything else.
//!
//! `p` is *faithful* when every read and write takes an address made from
//! `p` with a token of `p`, or a clean address with a clean token; when a
//! token of `p` goes nowhere else than a move of the checker, with no clean
//! token beside it, or a callee that takes it at a faithful parameter given
//! an address made from `p`; and when no address made from `p` is stored,
//! given to a function value or to a declaration that is not of memory.
//! Then no cell is reached both through `p` and around it while one of the
//! two writes, which is what `noalias` says.
//!
//! The walk reads the terms as they are written and evaluates nothing. Where
//! it cannot tell, the answer is no: a function that calls itself, or one of
//! a cycle of calls, says nothing of the parameters the cycle goes through.

use lus_term::check::{Faithful, Shape};
use lus_term::error::MAX_DEPTH;
use lus_term::ids::{Class, FixId, GlobalId, Ix, LetId, MatchId, Origin, TermId};
use lus_term::library::Known;
use lus_term::signature::{Builtins, GlobalKind, Signature};
use lus_term::store::Terms;
use lus_term::term::{Binder, FixKind, Form, PiClass, Range, Term, Written};

use crate::ending::Cycles;
use crate::{Kernel, Refusal, Why};

/// A place in a list as a number, saturating.
fn count(place: usize) -> u32 {
    u32::try_from(place).unwrap_or(u32::MAX)
}

/// What the callers of the walk say of the binder of a callee that an
/// address reaches: its summary, or nothing when it says nothing.
pub type Callee<'c> = dyn FnMut(GlobalId, u32) -> Option<Faithful> + 'c;

/// The summary of the binder `binder` of the function `global` when every
/// use of the cells behind it goes through it (`lang.md` 5), with `callee`
/// for what is known of the binders of the functions it calls. Nothing when
/// the binder is no `Pointer`, when `global` is no function with a body, or
/// when the body uses the cells around the binder.
///
/// # Cost
///
/// One walk of the body of the function, reading the terms as they are
/// written, once, and evaluating nothing; one `callee` for each call that
/// passes an address made from the binder.
///
/// # Called by
///
/// [`check_alias`], `lus_elab::alias::fill_alias`.
pub fn faithful<S: Terms>(
    store: &S,
    signature: &Signature,
    global: GlobalId,
    binder: u32,
    callee: &mut Callee<'_>,
) -> Option<Faithful> {
    let (binders, body) = function_of(store, signature, global)?;
    let builtins = *signature.builtins();
    if !is_ref(store, &builtins, binders.get(binder as usize)?.ty) {
        return None;
    }
    let (tokens, exact) = tokens_of(store, &builtins, binders, binder);
    let mut env = Vec::with_capacity(binders.len());
    for place in 0..binders.len() {
        env.push(if count(place) == binder {
            Abs::Addr
        } else if tokens.contains(&place) {
            Abs::Tok
        } else {
            Abs::Clean
        });
    }
    let mut walk = Walk {
        store,
        signature,
        builtins,
        callee,
        env,
        loops: Vec::new(),
        failed: false,
        writes: false,
        inside: 0,
    };
    let result = walk.abs(body, 0);
    let result = match result {
        // A function that never comes back gives nothing.
        Abs::Never => Abs::Clean,
        other => other,
    };
    if walk.failed {
        return None;
    }
    Some(Faithful {
        tokens: tokens.into_iter().map(count).collect(),
        exact,
        writes: walk.writes,
        result: result.shape()?,
    })
}

/// How many binders the function `global` takes, for the list of what is
/// known of each; none when it is no function with a body.
///
/// # Called by
///
/// [`check_alias`], `lus_elab::alias::fill_alias`.
pub fn binders_of<S: Terms>(store: &S, signature: &Signature, global: GlobalId) -> u32 {
    function_of(store, signature, global).map_or(0, |(binders, _)| count(binders.len()))
}

/// Checks what the checker says of each binder of the function `id` for
/// what the optimizer is told (`lang.md` 5): each answer is what the walk of
/// [`faithful`] gives, with the answers it reads of its callees as the
/// table has them, those of its own cycle only where their rank is lower
/// (`compiler.md` 3.4). A wrong `noalias` lets LLVM fold away a write made
/// through another pointer, so a yes is checked whole; the table may say
/// nothing of a binder, which only tells the optimizer less.
///
/// # Cost
///
/// One walk of the body of `id` for each binder the table says something
/// of, and one read of the table for each call such a walk meets.
///
/// # Mirrors
///
/// `lus_elab::alias::fill_alias`, which fills the table.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_alias<S: Terms>(
    kernel: &Kernel<'_, S>,
    cycles: &Cycles,
    id: GlobalId,
) -> Result<(), Refusal> {
    let info = kernel.info;
    crate::note_info(id);
    let Some(given) = info.certificates.get(id.index() as usize) else {
        return Ok(());
    };
    if given.alias.is_empty() {
        return Ok(());
    }
    let (store, signature) = (kernel.store, kernel.signature);
    let origin = signature
        .global(id)
        .and_then(|decl| decl.body())
        .and_then(|body| store.origin(body))
        .unwrap_or(Origin::CHECKER);
    let refuse = || Refusal {
        origin,
        global: id,
        why: Why::Alias,
        error: None,
    };
    if given.alias.len() != binders_of(store, signature, id) as usize {
        return Err(refuse());
    }
    let cycle = cycles.cycle(id);
    for (binder, entry) in (0u32..).zip(&given.alias) {
        let Some(claimed) = &entry.faithful else {
            continue;
        };
        let rank = entry.rank;
        let mut callee = |other: GlobalId, place: u32| -> Option<Faithful> {
            crate::note_info(other);
            let theirs = info
                .certificates
                .get(other.index() as usize)?
                .alias
                .get(place as usize)?;
            if cycle.contains(&other) && theirs.rank >= rank {
                return None;
            }
            theirs.faithful.clone()
        };
        let found = faithful(store, signature, id, binder, &mut callee);
        if found.as_ref() != Some(claimed) {
            return Err(refuse());
        }
    }
    Ok(())
}

/// What a term is, for one address.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Abs {
    /// Nothing of the address is in it.
    Clean,
    /// An address made from it.
    Addr,
    /// A token of it.
    Tok,
    /// A tuple, field by field. Never all clean.
    Agg(Vec<Abs>),
    /// A value that holds an address made from it and no token.
    Mention,
    /// Anything else.
    Mixed,
    /// The value of a call of a loop to itself, which never comes back here.
    Never,
    /// The loop of that number, where it calls itself.
    Loop(usize),
}

impl Abs {
    /// The result a caller reads: clean values, addresses and tokens alone,
    /// or nothing for anything else.
    fn shape(&self) -> Option<Shape> {
        Some(match self {
            Abs::Clean => Shape::Clean,
            Abs::Addr => Shape::Address,
            Abs::Tok => Shape::Token,
            Abs::Agg(fields) => Shape::Tuple(fields.iter().map(Abs::shape).collect::<Option<_>>()?),
            Abs::Mention | Abs::Mixed | Abs::Never | Abs::Loop(_) => return None,
        })
    }

    /// What a result a callee gives is, for the caller.
    fn of_shape(shape: &Shape) -> Abs {
        match shape {
            Shape::Clean => Abs::Clean,
            Shape::Address => Abs::Addr,
            Shape::Token => Abs::Tok,
            Shape::Tuple(fields) => Abs::Agg(fields.iter().map(Abs::of_shape).collect()),
        }
    }

    /// A tuple of these, or clean when every one is.
    fn tuple(fields: Vec<Abs>) -> Abs {
        if fields.iter().all(|field| *field == Abs::Clean) {
            Abs::Clean
        } else {
            Abs::Agg(fields)
        }
    }

    /// True when it is made of clean values, addresses and tokens alone,
    /// which is what a result has to be for a caller to read it.
    fn is_plain(&self) -> bool {
        match self {
            Abs::Clean | Abs::Addr | Abs::Tok => true,
            Abs::Agg(fields) => fields.iter().all(Abs::is_plain),
            Abs::Mention | Abs::Mixed | Abs::Never | Abs::Loop(_) => false,
        }
    }

    /// True when it may hold a token.
    fn may_hold_token(&self) -> bool {
        match self {
            Abs::Clean | Abs::Addr | Abs::Mention | Abs::Never => false,
            Abs::Tok | Abs::Mixed | Abs::Loop(_) => true,
            Abs::Agg(fields) => fields.iter().any(Abs::may_hold_token),
        }
    }

    /// The field of that number.
    fn field(&self, number: usize) -> Abs {
        match self {
            Abs::Clean => Abs::Clean,
            Abs::Agg(fields) => fields.get(number).cloned().unwrap_or(Abs::Mixed),
            Abs::Mention => Abs::Mention,
            _ => Abs::Mixed,
        }
    }

    /// What a value is that is one of the two, by the path taken.
    fn either(self, other: Abs) -> Abs {
        match (self, other) {
            (Abs::Never, other) | (other, Abs::Never) => other,
            (left, right) if left == right => left,
            (Abs::Agg(left), Abs::Agg(right)) if left.len() == right.len() => Abs::Agg(
                left.into_iter()
                    .zip(right)
                    .map(|(left, right)| left.either(right))
                    .collect(),
            ),
            (Abs::Agg(fields), Abs::Clean) | (Abs::Clean, Abs::Agg(fields)) => Abs::Agg(
                fields
                    .into_iter()
                    .map(|field| field.either(Abs::Clean))
                    .collect(),
            ),
            _ => Abs::Mixed,
        }
    }

    /// What a result is that two binders of one callee each say a part of:
    /// what is clean for one may be a token or an address for the other.
    fn over(self, other: Abs) -> Abs {
        match (self, other) {
            (Abs::Clean, other) | (other, Abs::Clean) => other,
            (left, right) if left == right => left,
            (Abs::Agg(left), Abs::Agg(right)) if left.len() == right.len() => Abs::Agg(
                left.into_iter()
                    .zip(right)
                    .map(|(left, right)| left.over(right))
                    .collect(),
            ),
            _ => Abs::Mixed,
        }
    }
}

/// The binders and the body of a definition that is a function.
fn function_of<'a, S: Terms>(
    store: &'a S,
    signature: &Signature,
    global: GlobalId,
) -> Option<(&'a [Binder], TermId)> {
    let decl = signature.global(global)?;
    if decl.kind != GlobalKind::Def {
        return None;
    }
    match store.term(decl.body()?)? {
        Term::Lam(telescope, body) => Some((store.telescope(telescope)?, body)),
        _ => None,
    }
}

/// True for the type `Pointer(T)`, as it is written.
fn is_ref<S: Terms>(store: &S, builtins: &Builtins, ty: TermId) -> bool {
    let Some(Term::App(head, _)) = store.term(ty) else {
        return false;
    };
    matches!(store.term(head), Some(Term::Global(id, ..)) if builtins.global(Known::MemoryPointer) == Some(id))
}

/// The address of the type of a token, `Access(T, at, ..)` or
/// `Shell(T, at, ..)`, and whether it is an access.
fn token_address<S: Terms>(store: &S, builtins: &Builtins, ty: TermId) -> Option<(TermId, bool)> {
    let Term::App(head, args) = store.term(ty)? else {
        return None;
    };
    let Term::Global(id, ..) = store.term(head)? else {
        return None;
    };
    let access = builtins.global(Known::MemoryAccess) == Some(id);
    if !access && builtins.global(Known::MemoryShell) != Some(id) {
        return None;
    }
    let at = store.terms(args).get(1).copied()?;
    Some((at, access))
}

/// True when a term is an address made from the variable of that index, as
/// it is written: the variable, a field of such an address, a cell or a
/// range of one, or one at another type.
fn made_from<S: Terms>(store: &S, builtins: &Builtins, term: TermId, ix: u32, rec: u32) -> bool {
    if rec >= MAX_DEPTH {
        return false;
    }
    let next = rec.saturating_add(1);
    match store.term(term) {
        Some(Term::Var(Ix(found))) => found == ix,
        Some(Term::Form(id)) => match store.form(id) {
            Some(
                Form::Field(base, ..)
                | Form::Arm(base, ..)
                | Form::View(base, _)
                | Form::At(base, _),
            ) => made_from(store, builtins, base, ix, next),
            _ => false,
        },
        Some(Term::App(head, args)) => {
            let Some(Term::Global(id, ..)) = store.term(head) else {
                return false;
            };
            if builtins.global(Known::MemoryAtCell) != Some(id)
                && builtins.global(Known::MemoryAtOffset) != Some(id)
                && builtins.global(Known::MemoryRetype) != Some(id)
            {
                return false;
            }
            store
                .terms(args)
                .get(2)
                .is_some_and(|at| made_from(store, builtins, *at, ix, next))
        }
        _ => false,
    }
}

/// The binders of a telescope that are tokens of the binder of that number,
/// and whether one of them is an access at the binder itself.
fn tokens_of<S: Terms>(
    store: &S,
    builtins: &Builtins,
    binders: &[Binder],
    binder: u32,
) -> (Vec<usize>, bool) {
    let mut tokens = Vec::new();
    let mut exact = false;
    for (place, one) in binders.iter().enumerate() {
        // The type of a binder is under the binders before it.
        let Some(ix) = count(place)
            .checked_sub(binder)
            .and_then(|above| above.checked_sub(1))
        else {
            continue;
        };
        let Some((at, access)) = token_address(store, builtins, one.ty) else {
            continue;
        };
        if !made_from(store, builtins, at, ix, 0) {
            continue;
        }
        tokens.push(place);
        if access && store.term(at) == Some(Term::Var(Ix(ix))) {
            exact = true;
        }
    }
    (tokens, exact)
}

/// True when two addresses are written the same, the first under `shift`
/// binders more than the second.
fn same_address<S: Terms>(store: &S, left: TermId, right: TermId, shift: u32, rec: u32) -> bool {
    if rec >= MAX_DEPTH {
        return false;
    }
    let next = rec.saturating_add(1);
    let (Some(one), Some(other)) = (store.term(left), store.term(right)) else {
        return false;
    };
    match (one, other) {
        (Term::Var(Ix(one)), Term::Var(Ix(other))) => other.checked_add(shift) == Some(one),
        (Term::Global(one, ..), Term::Global(other, ..)) => one == other,
        (Term::Proj(one, number, _), Term::Proj(other, same, _)) => {
            number == same && same_address(store, one, other, shift, next)
        }
        (Term::Form(one), Term::Form(other)) => match (store.form(one), store.form(other)) {
            (Some(Form::Field(one, number, _)), Some(Form::Field(other, same, _))) => {
                number == same && same_address(store, one, other, shift, next)
            }
            (Some(Form::Arm(one, ctor, number)), Some(Form::Arm(other, arm, same))) => {
                ctor == arm && number == same && same_address(store, one, other, shift, next)
            }
            _ => false,
        },
        _ => false,
    }
}

/// What a declaration of memory is to the walk.
enum Memory {
    /// A read or a write: where its address, its token and the value it
    /// stores are among its arguments, and whether it writes.
    Access {
        at: usize,
        token: usize,
        value: Option<usize>,
        writes: bool,
    },
    /// `index` and `slice`: an address made from the one at that argument,
    /// first in a tuple with a fact.
    Address(usize),
    /// `at_cell` and `at_offset`: an address made from the one at that
    /// argument.
    Named(usize),
    /// A move of the checker: tokens in, the same tokens out.
    Move,
}

/// The walk of one body, for one binder.
struct Walk<'a, 'c, S: Terms> {
    store: &'a S,
    signature: &'a Signature,
    builtins: Builtins,
    /// What is known of the binders of the functions called.
    callee: &'a mut Callee<'c>,
    /// What each variable in scope is, the outermost first.
    env: Vec<Abs>,
    /// What the state of each loop being walked is.
    loops: Vec<Vec<Abs>>,
    /// The binder is not faithful.
    failed: bool,
    /// A token of the binder is written through.
    writes: bool,
    /// How many lambdas and local functions the walk is inside. Their bodies
    /// run when they are called, so nothing of the address may be used there.
    inside: u32,
}

impl<S: Terms> Walk<'_, '_, S> {
    fn fail(&mut self) -> Abs {
        self.failed = true;
        Abs::Mixed
    }

    fn memory(&self, id: GlobalId) -> Option<Memory> {
        let b = &self.builtins;
        let is = |one: Option<GlobalId>| one == Some(id);
        let access = |at, token, value, writes| {
            Some(Memory::Access {
                at,
                token,
                value,
                writes,
            })
        };
        if is(b.global(Known::MemoryRead)) {
            access(1, 5, None, false)
        } else if is(b.global(Known::MemoryMoveOut)) {
            access(1, 4, None, true)
        } else if is(b.global(Known::MemoryWrite)) {
            access(1, 2, Some(3), true)
        } else if is(b.global(Known::MemoryReadAt)) {
            access(2, 8, None, false)
        } else if is(b.global(Known::MemoryMoveOutAt)) {
            access(2, 7, None, true)
        } else if is(b.global(Known::MemoryWriteAt)) {
            access(2, 7, Some(8), true)
        } else if is(b.global(Known::MemoryIndex)) || is(b.global(Known::MemorySlice)) {
            Some(Memory::Address(2))
        } else if is(b.global(Known::MemoryAtCell))
            || is(b.global(Known::MemoryAtOffset))
            || is(b.global(Known::MemoryRetype))
        {
            Some(Memory::Named(2))
        } else if [
            // `forget` empties the content and runs nothing: a write over a
            // content of class `free` is `forget` then `write` (`lang.md` 2.10).
            b.global(Known::MemoryForget),
            b.global(Known::MemorySpread),
            b.global(Known::MemoryGather),
            b.global(Known::MemorySplitPart),
            b.global(Known::MemoryJoinPart),
            b.global(Known::MemoryCut),
            b.global(Known::MemoryMend),
            b.global(Known::MemoryAsCell),
            b.global(Known::MemoryAsArray),
            b.global(Known::MemoryBounded),
            b.global(Known::MemoryApart),
            b.global(Known::MemoryHeldRangesDoNotOverlap),
            b.global(Known::MemoryAgree),
            b.global(Known::MemoryPlaced),
            b.global(Known::MemoryBelowFrozen),
            b.global(Known::BytesAsBytes),
            b.global(Known::BytesAsFullBytes),
            b.global(Known::BytesAsValue),
            b.global(Known::BytesAsUninitialized),
        ]
        .contains(&Some(id))
        {
            Some(Memory::Move)
        } else {
            None
        }
    }

    /// What the variable of that index is.
    fn var(&self, ix: u32) -> Abs {
        let depth = self.env.len();
        usize::try_from(ix)
            .ok()
            .and_then(|ix| depth.checked_sub(ix)?.checked_sub(1))
            .and_then(|level| self.env.get(level).cloned())
            .unwrap_or(Abs::Mixed)
    }

    /// What a term is.
    fn abs(&mut self, term: TermId, rec: u32) -> Abs {
        if rec >= MAX_DEPTH {
            return self.fail();
        }
        let next = rec.saturating_add(1);
        let Some(node) = self.store.term(term) else {
            return self.fail();
        };
        match node {
            Term::Var(Ix(ix)) => self.var(ix),
            // A type holds nothing that runs, and a closed value nothing of
            // a parameter.
            Term::Global(..)
            | Term::TypeCon(..)
            | Term::Ctor(..)
            | Term::Meta(_)
            | Term::MetaIn(..)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Array(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Decided(_)
            | Term::Ap(_) => Abs::Clean,
            Term::Const(_, value) => self.abs(value, next),
            // A cast is its value (`lang.md` 1.5).
            Term::Cast(parts) => match self.store.terms(parts).get(3) {
                Some(&value) => self.abs(value, next),
                None => self.fail(),
            },
            Term::Lam(telescope, body) => {
                let count = self.store.telescope_len(telescope);
                self.closed(count, body, next)
            }
            Term::Fix(id) => self.local_function(id, next),
            Term::App(head, args) => self.call(head, args, next),
            Term::Let(id) => self.binding(id, next),
            Term::Tuple(_, fields) => {
                let fields = self.all(fields, next);
                Abs::tuple(fields)
            }
            Term::Proj(of, number, _) => {
                let of = self.abs(of, next);
                of.field(usize::try_from(number).unwrap_or(usize::MAX))
            }
            Term::Match(id) => self.match_on(id, next),
            Term::List(_, items) => {
                let items = self.all(items, next);
                held(&items)
            }
            Term::Repeat(_, item, _) => {
                let item = self.abs(item, next);
                held(&[item])
            }
            Term::Form(id) => {
                let Some(form) = self.store.form(id) else {
                    return self.fail();
                };
                self.form(form, next)
            }
        }
    }

    fn all(&mut self, terms: Range<TermId>, rec: u32) -> Vec<Abs> {
        let terms = self.store.terms(terms);
        terms.iter().map(|term| self.abs(*term, rec)).collect()
    }

    /// The body of a lambda or of a local function, under `count` binders of
    /// its own: it runs where it is called, so it uses nothing of the
    /// address and gives nothing of it.
    fn closed(&mut self, count: u32, body: TermId, rec: u32) -> Abs {
        let depth = self.env.len();
        for _ in 0..count {
            self.env.push(Abs::Clean);
        }
        self.inside = self.inside.saturating_add(1);
        let result = self.abs(body, rec);
        self.inside = self.inside.saturating_sub(1);
        self.env.truncate(depth);
        if !matches!(result, Abs::Clean | Abs::Never) {
            self.failed = true;
        }
        Abs::Clean
    }

    fn local_function(&mut self, id: FixId, rec: u32) -> Abs {
        let Some(data) = self.store.fix_data(id) else {
            return self.fail();
        };
        // The binders, then the function itself.
        let count = self.store.telescope_len(data.telescope).saturating_add(1);
        self.closed(count, data.body, rec)
    }

    /// A use of the address or of a token that only stands where the
    /// function itself runs.
    fn uses(&mut self) {
        if self.inside > 0 {
            self.failed = true;
        }
    }

    fn form(&mut self, form: Form, rec: u32) -> Abs {
        match form {
            Form::Cell(_)
            | Form::Frame(_)
            | Form::Bytes(_)
            | Form::Frozen(_)
            | Form::ConstantRef(_)
            | Form::ConstantFrozen(_)
            | Form::ValueRef(..)
            | Form::ValueFrozen(..)
            | Form::Sized(..) => Abs::Clean,
            Form::End(frame, access) => {
                let frame = self.abs(frame, rec);
                let access = self.abs(access, rec);
                if frame != Abs::Clean || access != Abs::Clean {
                    return self.fail();
                }
                Abs::Clean
            }
            // A view is the address it views, and the record of a field is
            // an address made from the address of the field.
            Form::View(base, _) | Form::Outer(base, ..) | Form::At(base, _) => self.abs(base, rec),
            Form::Field(base, ..) | Form::Arm(base, ..) => match self.abs(base, rec) {
                Abs::Clean => Abs::Clean,
                Abs::Addr => Abs::Addr,
                Abs::Mention => Abs::Mention,
                _ => Abs::Mixed,
            },
            // The fields of a cut are told apart where it is bound.
            Form::Cut(access) | Form::Begin(_, access, _) => match self.abs(access, rec) {
                Abs::Clean => Abs::Clean,
                _ => Abs::Mixed,
            },
            // The access at the other type is the access.
            Form::Empty(access, _) => match self.abs(access, rec) {
                Abs::Tok => {
                    self.uses();
                    Abs::Tok
                }
                other => other,
            },
            Form::Mend(_, parts) => {
                let parts = self.all(parts, rec);
                if parts.iter().all(|part| *part == Abs::Clean) {
                    Abs::Clean
                } else if parts.iter().all(|part| *part == Abs::Tok) {
                    self.uses();
                    Abs::Tok
                } else {
                    Abs::Mixed
                }
            }
        }
    }

    /// The cut of a record by field, bound at that type. The shell and the
    /// access to the cell of a field of the record are tokens of the
    /// address. A token the record holds is not: it is the right to another
    /// cell.
    fn cut(&mut self, access: TermId, ty: TermId, rec: u32) -> Abs {
        match self.abs(access, rec) {
            Abs::Clean => return Abs::Clean,
            Abs::Tok => {}
            _ => return Abs::Mixed,
        }
        self.uses();
        let Some(Term::TupleTy(telescope, _)) = self.store.term(ty) else {
            return Abs::Mixed;
        };
        let Some(binders) = self.store.telescope(telescope) else {
            return Abs::Mixed;
        };
        // The shell is the last field of a cut, under the binders of the
        // pieces before it (`lang.md` 2.10).
        let Some((shell, pieces)) = binders.split_last() else {
            return Abs::Mixed;
        };
        let Some((record, false)) = token_address(self.store, &self.builtins, shell.ty) else {
            return Abs::Mixed;
        };
        let under = pieces.len();
        let mut fields = Vec::with_capacity(binders.len());
        for (place, binder) in pieces.iter().enumerate() {
            let of_record = token_address(self.store, &self.builtins, binder.ty)
                .and_then(|(at, _)| match self.store.term(at)? {
                    Term::Form(id) => match self.store.form(id)? {
                        Form::Field(base, ..) | Form::Arm(base, ..) => Some(base),
                        _ => None,
                    },
                    _ => None,
                })
                .is_some_and(|base| {
                    same_address(self.store, record, base, count(under - place), 0)
                });
            fields.push(if of_record { Abs::Tok } else { Abs::Mixed });
        }
        fields.push(Abs::Tok);
        Abs::Agg(fields)
    }

    fn binding(&mut self, id: LetId, rec: u32) -> Abs {
        let Some(data) = self.store.let_data(id) else {
            return self.fail();
        };
        let cut = match self.store.term(data.value) {
            Some(Term::Form(form)) => match self.store.form(form) {
                Some(Form::Cut(access) | Form::Begin(_, access, _)) => Some(access),
                _ => None,
            },
            _ => None,
        };
        let value = match cut {
            Some(access) => self.cut(access, data.ty, rec),
            // A binding that is nothing at runtime runs nothing: a lemma
            // about the address, as the checker writes inside a cut, holds
            // no right to its cells.
            None if self.erased_at(data.written, data.ty) => Abs::Clean,
            None => self.abs(data.value, rec),
        };
        // A binding that never comes back binds nothing that is used.
        let value = match value {
            Abs::Never => Abs::Clean,
            other => other,
        };
        self.env.push(value);
        let result = self.abs(data.body, rec);
        self.env.pop();
        result
    }

    fn match_on(&mut self, id: MatchId, rec: u32) -> Abs {
        let Some(data) = self.store.match_data(id) else {
            return self.fail();
        };
        let scrutinee = self.abs(data.scrutinee, rec);
        let mut result = Abs::Never;
        let branches = self.store.branches(data.branches);
        for branch in branches {
            let fields = match branch.ctor {
                Some(ctor) => {
                    let Some(decl) = self.signature.ctor(ctor) else {
                        return self.fail();
                    };
                    self.store.telescope_len(decl.own_fields)
                }
                None => count(self.store.names(branch.names).len()),
            };
            let depth = self.env.len();
            for number in 0..fields {
                let field = match (&scrutinee, branch.ctor) {
                    (Abs::Clean, _) => Abs::Clean,
                    (Abs::Agg(_), None) => {
                        scrutinee.field(usize::try_from(number).unwrap_or(usize::MAX))
                    }
                    (Abs::Mention, _) => Abs::Mention,
                    _ => Abs::Mixed,
                };
                self.env.push(field);
            }
            // What the branch knows is erased.
            for _ in 0..self.store.telescope_len(branch.hypotheses) {
                self.env.push(Abs::Clean);
            }
            let one = self.abs(branch.body, rec);
            self.env.truncate(depth);
            result = result.either(one);
        }
        if let Some(default) = data.default {
            let one = self.abs(default, rec);
            result = result.either(one);
        }
        result
    }

    fn call(&mut self, head: TermId, args: Range<TermId>, rec: u32) -> Abs {
        let Some(node) = self.store.term(head) else {
            return self.fail();
        };
        match node {
            Term::TypeCon(..) | Term::Pi(..) | Term::Sort(..) => Abs::Clean,
            // A decided hole is a proof, applied to the locals it stood
            // under (`lang.md` 3): it is erased, and no token is decided.
            Term::Decided(_) => Abs::Clean,
            Term::Ctor(..) => {
                let args = self.all(args, rec);
                held(&args)
            }
            Term::Global(id, ..) => self.call_global(id, args, rec),
            Term::Fix(id) => self.enter_loop(id, args, rec),
            _ => {
                let callee = self.abs(head, rec);
                let args = self.all(args, rec);
                if let Abs::Loop(number) = callee {
                    // A loop that calls itself goes around with the same
                    // state, or the walk of its body would not hold.
                    if self.loops.get(number) != Some(&args) {
                        self.failed = true;
                    }
                    return Abs::Never;
                }
                // A function value may be any function.
                if callee != Abs::Clean || args.iter().any(|arg| *arg != Abs::Clean) {
                    return self.fail();
                }
                Abs::Clean
            }
        }
    }

    /// A loop, entered with its first state. A local function called where
    /// it is written is walked as a lambda is.
    fn enter_loop(&mut self, id: FixId, args: Range<TermId>, rec: u32) -> Abs {
        let Some(data) = self.store.fix_data(id) else {
            return self.fail();
        };
        let state = self.all(args, rec);
        let binders = self.store.telescope_len(data.telescope);
        if data.kind != FixKind::Loop || count(state.len()) != binders {
            if state.iter().any(|arg| *arg != Abs::Clean) {
                return self.fail();
            }
            return self.local_function(id, rec);
        }
        if state.iter().any(|arg| !arg.is_plain()) {
            return self.fail();
        }
        let depth = self.env.len();
        let number = self.loops.len();
        self.env.extend(state.iter().cloned());
        self.env.push(Abs::Loop(number));
        self.loops.push(state);
        let result = self.abs(data.body, rec);
        self.loops.pop();
        self.env.truncate(depth);
        result
    }

    fn call_global(&mut self, id: GlobalId, args: Range<TermId>, rec: u32) -> Abs {
        // A cast gives back its value, and nothing else it takes runs: the
        // family it is given may name the address, and is not walked.
        if let Some((value, arity)) = self.transported(id) {
            let terms = self.store.terms(args);
            if terms.len() == arity
                && let Some(value) = terms.get(value)
            {
                let given = self.abs(*value, rec);
                if given != Abs::Clean {
                    self.uses();
                }
                return given;
            }
        }
        let found = self.all(args, rec);
        if found.iter().all(|arg| *arg == Abs::Clean) {
            return Abs::Clean;
        }
        let Some(decl) = self.signature.global(id) else {
            return self.fail();
        };
        let Some(Term::Pi(telescope, result, class)) = self.store.term(decl.ty) else {
            return self.fail();
        };
        let Some(binders) = self.store.telescope(telescope) else {
            return self.fail();
        };
        if binders.len() != found.len() {
            return self.fail();
        }
        match self.memory(id) {
            Some(Memory::Access {
                at,
                token,
                value,
                writes,
            }) => {
                let stored = value.and_then(|value| found.get(value));
                if stored.is_some_and(|stored| *stored != Abs::Clean) {
                    // An address made from the parameter is stored.
                    return self.fail();
                }
                match (found.get(at), found.get(token)) {
                    (Some(Abs::Clean), Some(Abs::Clean)) => Abs::Clean,
                    (Some(Abs::Addr), Some(Abs::Tok)) => {
                        self.uses();
                        self.writes |= writes;
                        self.result_of(result)
                    }
                    _ => self.fail(),
                }
            }
            Some(Memory::Address(at)) => match found.get(at) {
                Some(Abs::Clean) => Abs::Clean,
                Some(Abs::Addr) => Abs::Agg(vec![Abs::Addr, Abs::Clean]),
                _ => Abs::Mixed,
            },
            Some(Memory::Named(at)) => match found.get(at) {
                Some(Abs::Clean) => Abs::Clean,
                Some(Abs::Addr) => Abs::Addr,
                Some(Abs::Mention) => Abs::Mention,
                _ => Abs::Mixed,
            },
            Some(Memory::Move) => {
                let mut tokens = 0usize;
                let mut ours = 0usize;
                for (binder, arg) in binders.iter().zip(&found) {
                    if token_address(self.store, &self.builtins, binder.ty).is_some() {
                        tokens = tokens.saturating_add(1);
                        match arg {
                            Abs::Tok => ours = ours.saturating_add(1),
                            Abs::Clean => {}
                            _ => return self.fail(),
                        }
                    } else if arg.may_hold_token() {
                        return self.fail();
                    }
                }
                if ours == 0 {
                    Abs::Clean
                } else if ours == tokens {
                    self.uses();
                    self.result_of(result)
                } else {
                    // A token of the parameter beside one that is not.
                    self.fail()
                }
            }
            None => {
                if class == PiClass::Zero {
                    // An erased function runs nothing and takes no token.
                    if found.iter().any(Abs::may_hold_token) {
                        return self.fail();
                    }
                    return Abs::Mention;
                }
                if function_of(self.store, self.signature, id).is_some() {
                    self.call_function(id, binders, &found)
                } else {
                    self.call_unknown(binders, &found)
                }
            }
        }
    }

    /// What a declaration of memory gives back for tokens of the address: a
    /// token where its result type has an access or a shell, and a clean
    /// value elsewhere.
    fn result_of(&mut self, result: TermId) -> Abs {
        if token_address(self.store, &self.builtins, result).is_some() {
            return Abs::Tok;
        }
        let Some(Term::TupleTy(telescope, _)) = self.store.term(result) else {
            return self.fail();
        };
        let Some(fields) = self.store.telescope(telescope) else {
            return self.fail();
        };
        Abs::tuple(
            fields
                .iter()
                .map(|field| {
                    if token_address(self.store, &self.builtins, field.ty).is_some() {
                        Abs::Tok
                    } else {
                        Abs::Clean
                    }
                })
                .collect(),
        )
    }

    /// True for a binder that is nothing at runtime whatever it is given:
    /// one written `ghost`, a type, or a value of a type declared `ghost`.
    fn erased(&self, binder: &Binder) -> bool {
        self.erased_at(binder.written, binder.ty)
    }

    /// True for what is bound at a type with that mark: nothing at runtime
    /// when the mark is `ghost`, or the type is a type or one declared `ghost`.
    fn erased_at(&self, written: Written, ty: TermId) -> bool {
        if written == Written::Ghost {
            return true;
        }
        let head = match self.store.term(ty) {
            Some(Term::App(head, _)) => self.store.term(head),
            other => other,
        };
        match head {
            Some(Term::Sort(..)) => true,
            Some(Term::TypeCon(id, ..)) => self
                .signature
                .type_con(id)
                .is_some_and(|decl| decl.class == Some(Class::Zero)),
            _ => false,
        }
    }

    /// The argument `cast` of the prelude gives back, for a call of it. It
    /// is a `match` on a proof of `Equal` that gives that argument as it is
    /// (`lang.md` 3.4), and every other binder is a type, a family of types,
    /// a value of class `ghost` or the proof.
    fn transported(&self, id: GlobalId) -> Option<(usize, usize)> {
        (self.builtins.global(Known::PreludeCast) == Some(id)).then_some((4, 6))
    }

    /// A call of something whose body is not read: a declaration, or a
    /// definition that is no function. It may do anything with what it is
    /// given.
    fn call_unknown(&mut self, binders: &[Binder], found: &[Abs]) -> Abs {
        for (binder, arg) in binders.iter().zip(found) {
            let harmless = *arg == Abs::Clean
                || (matches!(arg, Abs::Addr | Abs::Mention) && self.erased(binder));
            if !harmless {
                return self.fail();
            }
        }
        Abs::Clean
    }

    /// A call of a function with a body. An address made from the parameter
    /// goes to a faithful binder with every token of that binder, and a
    /// token of the parameter goes nowhere else.
    fn call_function(&mut self, id: GlobalId, binders: &[Binder], found: &[Abs]) -> Abs {
        let mut taken = vec![false; found.len()];
        let mut result = Abs::Clean;
        for (place, arg) in found.iter().enumerate() {
            if *arg != Abs::Addr {
                continue;
            }
            let is_address = binders
                .get(place)
                .is_some_and(|binder| is_ref(self.store, &self.builtins, binder.ty));
            if !is_address {
                continue;
            }
            let Some(summary) = (self.callee)(id, count(place)) else {
                return self.fail();
            };
            for token in &summary.tokens {
                let token = *token as usize;
                if found.get(token) != Some(&Abs::Tok) {
                    // The callee uses at this address a token that is not
                    // one of the parameter.
                    return self.fail();
                }
                if let Some(slot) = taken.get_mut(token) {
                    *slot = true;
                }
            }
            if let Some(slot) = taken.get_mut(place) {
                *slot = true;
            }
            self.uses();
            self.writes |= summary.writes;
            result = result.over(Abs::of_shape(&summary.result));
        }
        for ((binder, arg), taken) in binders.iter().zip(found).zip(&taken) {
            let harmless = *taken
                || *arg == Abs::Clean
                || (matches!(arg, Abs::Addr | Abs::Mention) && self.erased(binder));
            if !harmless {
                return self.fail();
            }
        }
        result
    }
}

/// What a value built of these holds: nothing, a mention of the address, or
/// something that may hold a token.
fn held(parts: &[Abs]) -> Abs {
    if parts.iter().all(|part| *part == Abs::Clean) {
        Abs::Clean
    } else if parts.iter().any(Abs::may_hold_token) {
        Abs::Mixed
    } else {
        Abs::Mention
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_tuple_of_clean_fields_is_clean() {
        assert_eq!(Abs::tuple(vec![Abs::Clean, Abs::Clean]), Abs::Clean);
        assert_eq!(
            Abs::tuple(vec![Abs::Clean, Abs::Tok]),
            Abs::Agg(vec![Abs::Clean, Abs::Tok])
        );
    }

    #[test]
    fn a_value_that_is_a_token_on_one_path_only_is_mixed() {
        assert_eq!(Abs::Tok.either(Abs::Tok), Abs::Tok);
        assert_eq!(Abs::Tok.either(Abs::Clean), Abs::Mixed);
        assert_eq!(Abs::Addr.either(Abs::Mention), Abs::Mixed);
        // A path that never comes back gives nothing to choose from.
        assert_eq!(Abs::Never.either(Abs::Tok), Abs::Tok);
        assert_eq!(
            Abs::Agg(vec![Abs::Clean, Abs::Tok]).either(Abs::Agg(vec![Abs::Clean, Abs::Tok])),
            Abs::Agg(vec![Abs::Clean, Abs::Tok])
        );
        assert_eq!(
            Abs::Agg(vec![Abs::Clean, Abs::Tok]).either(Abs::Clean),
            Abs::Agg(vec![Abs::Clean, Abs::Mixed])
        );
    }

    #[test]
    fn two_binders_of_a_callee_each_say_their_part_of_its_result() {
        assert_eq!(
            Abs::Agg(vec![Abs::Tok, Abs::Clean]).over(Abs::Agg(vec![Abs::Clean, Abs::Tok])),
            Abs::Agg(vec![Abs::Tok, Abs::Tok])
        );
        assert_eq!(Abs::Clean.over(Abs::Addr), Abs::Addr);
        assert_eq!(Abs::Tok.over(Abs::Addr), Abs::Mixed);
    }

    #[test]
    fn only_clean_values_addresses_and_tokens_are_a_result() {
        assert!(
            Abs::Agg(vec![Abs::Clean, Abs::Tok, Abs::Addr])
                .shape()
                .is_some()
        );
        assert!(Abs::Agg(vec![Abs::Clean, Abs::Mention]).shape().is_none());
        assert!(Abs::Mixed.shape().is_none());
        let shape = Shape::Tuple(vec![Shape::Token, Shape::Address]);
        assert_eq!(Abs::of_shape(&shape).shape(), Some(shape));
    }

    #[test]
    fn a_value_built_of_an_address_mentions_it_and_one_of_a_token_is_mixed() {
        assert_eq!(held(&[Abs::Clean, Abs::Clean]), Abs::Clean);
        assert_eq!(held(&[Abs::Clean, Abs::Addr]), Abs::Mention);
        assert_eq!(held(&[Abs::Addr, Abs::Tok]), Abs::Mixed);
        assert!(!Abs::Mention.may_hold_token());
        assert!(Abs::Agg(vec![Abs::Clean, Abs::Tok]).may_hold_token());
    }

    #[test]
    fn a_definition_that_is_no_function_has_nothing_said() {
        let store = lus_term::store::TermStore::new();
        let signature = Signature::new();
        assert_eq!(binders_of(&store, &signature, GlobalId::new(0)), 0);
        let mut callee = |_: GlobalId, _: u32| None;
        assert_eq!(
            faithful(&store, &signature, GlobalId::new(0), 0, &mut callee),
            None
        );
    }
}
