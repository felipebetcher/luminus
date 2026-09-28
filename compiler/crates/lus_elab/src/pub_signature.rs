//! A `pub` signature names `pub` things (`lang.md` 2.9): the type of a `pub`
//! definition, and the fields of a `pub` constructor of a `pub` type, mention
//! `pub` definitions only. A private one there is LUS1011, at the
//! declaration.
//!
//! It is read on the core, after elaboration, so a type the checker inferred
//! counts as much as one that was written. A private definition whose value
//! is a `pub` name, `Heap = std.memory.Heap;`, stands for that name and is
//! allowed. A field path through a private constructor, `vector.len`, is a
//! projection and mentions no definition, so it is allowed too.

use std::collections::{BTreeMap, BTreeSet};

use lus_core::error::MAX_DEPTH;
use lus_core::ids::{GlobalId, TelescopeId, TermId, TypeConId};
use lus_core::term::Term;
use lus_diag::codes::PUB_SIGNATURE_MENTIONS_A_PRIVATE_NAME;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;

use crate::ctx::Ctx;
use crate::items::ItemRef;
use crate::session::{ModuleState, Session};

/// One error of this check: the item it is about, and the diagnostic.
pub type Refusal = (ItemRef, Diagnostic);

/// Checks every `pub` item of every module that was checked. An item that
/// `failed` says gave an error already is left alone: one definition gives
/// one error (`lang.md` section 8).
pub fn check(ctx: &Ctx, failed: &dyn Fn(ItemRef) -> bool) -> Vec<Refusal> {
    let session = ctx.session();
    let owners = type_owners(ctx, session);
    let mut out = Vec::new();
    for module in session.modules() {
        if module.state != ModuleState::Ok {
            continue;
        }
        for (index, item) in session.items(module.id).iter().enumerate() {
            let item_ref = ItemRef {
                module: module.id,
                index: u32::try_from(index).unwrap_or(u32::MAX),
            };
            if !item.is_pub || failed(item_ref) {
                continue;
            }
            if let Some(refusal) = check_item(ctx, &owners, item_ref) {
                out.push((item_ref, refusal));
            }
        }
    }
    out
}

/// The item that declares each type of the run.
fn type_owners(ctx: &Ctx, session: &Session) -> BTreeMap<TypeConId, ItemRef> {
    let mut owners = BTreeMap::new();
    for module in session.modules() {
        for index in 0..session.items(module.id).len() {
            let item = ItemRef {
                module: module.id,
                index: u32::try_from(index).unwrap_or(u32::MAX),
            };
            if let Some(type_con) = ctx.type_of_item(item) {
                owners.insert(type_con, item);
            }
        }
    }
    owners
}

/// The error of one `pub` item, if its signature mentions a private
/// definition: its type first, then the fields of its `pub` constructors.
fn check_item(
    ctx: &Ctx,
    owners: &BTreeMap<TypeConId, ItemRef>,
    item: ItemRef,
) -> Option<Diagnostic> {
    let global = ctx.global_of_item(item)?;
    let ty = ctx.cx().signature().global(global)?.ty;
    let mut mentioned = Mentioned::default();
    mentioned.term(ctx, ty);
    if let Some(private) = mentioned.first_private(ctx, owners, item) {
        return Some(refusal(ctx, item, private, None));
    }
    let type_con = ctx.type_of_item(item)?;
    let info = ctx.type_info(type_con)?;
    for ctor in info.ctors.iter().filter(|ctor| ctor.is_pub) {
        let Some(decl) = ctx.cx().signature().ctor(ctor.ctor) else {
            continue;
        };
        let mut mentioned = Mentioned::default();
        mentioned.telescope(ctx, decl.fields);
        for index in ctx.cx().store().terms(decl.result_indices) {
            mentioned.term(ctx, *index);
        }
        if let Some(private) = mentioned.first_private(ctx, owners, item) {
            return Some(refusal(ctx, item, private, Some(ctor.sym)));
        }
    }
    None
}

/// LUS1011 at the name of the `pub` item, with a note at the private one.
fn refusal(
    ctx: &Ctx,
    item: ItemRef,
    private: ItemRef,
    ctor: Option<lus_syntax::intern::Symbol>,
) -> Diagnostic {
    let session = ctx.session();
    let name = qualified(session, item);
    let other = qualified(session, private);
    let message = match ctor {
        Some(ctor) => format!(
            "`{name}` is `pub` and its constructor `{}` mentions `{other}`, which is not",
            session.interner.get(ctor)
        ),
        None => format!("`{name}` is `pub` and its type mentions `{other}`, which is not"),
    };
    let mut diag = Diagnostic::new(
        PUB_SIGNATURE_MENTIONS_A_PRIVATE_NAME,
        item_loc(session, item).unwrap_or_else(|| {
            Loc::new(
                lus_diag::span::FileId::new(0),
                lus_diag::span::Span::empty(0),
            )
        }),
        message,
    )
    .with_data("name", Data::str(name))
    .with_data("mentions", Data::str(other.clone()));
    if let Some(at) = item_loc(session, private) {
        diag = diag.with_note(at, format!("`{other}` is defined here without `pub`"));
    }
    diag
}

/// A definition as a message writes it: the last name of its module, then
/// its own name, `vec.Vec` (`lang.md` 2.9).
pub fn qualified(session: &Session, item: ItemRef) -> String {
    let name = session
        .items(item.module)
        .get(item.index as usize)
        .map_or("", |found| session.interner.get(found.name.sym));
    format!("{}.{name}", session.short_name(item.module))
}

/// Where an item writes its name.
fn item_loc(session: &Session, item: ItemRef) -> Option<Loc> {
    let module = session.module(item.module)?;
    let found = session.items(item.module).get(item.index as usize)?;
    Some(Loc::new(module.file, found.name.span))
}

/// The definitions and the types a signature mentions, in the order they
/// were first met.
#[derive(Default)]
struct Mentioned {
    globals: Vec<GlobalId>,
    types: Vec<TypeConId>,
    seen_globals: BTreeSet<GlobalId>,
    seen_types: BTreeSet<TypeConId>,
}

impl Mentioned {
    /// Everything a term mentions. The walk holds its work in a `Vec`, and
    /// stops at the depth the checker stops at.
    fn term(&mut self, ctx: &Ctx, term: TermId) {
        let store = ctx.cx().store();
        let mut stack = vec![(term, 0u32)];
        while let Some((term, depth)) = stack.pop() {
            if depth >= MAX_DEPTH {
                continue;
            }
            let next = depth.saturating_add(1);
            let Some(node) = store.term(term) else {
                continue;
            };
            let mut push = |term: TermId| stack.push((term, next));
            match node {
                // A memory term or a `const` binds nothing, so its parts
                // are walked as they are.
                Term::Array(..)
                | Term::Ref(..)
                | Term::Mut(..)
                | Term::Lend(..)
                | Term::Read(_)
                | Term::Write(..)
                | Term::Val(_)
                | Term::List(..)
                | Term::Repeat(..)
                | Term::Const(..) => {
                    for term in store.flat_parts(node).unwrap_or_default() {
                        push(term);
                    }
                }
                Term::Global(global) => {
                    if self.seen_globals.insert(global) {
                        self.globals.push(global);
                    }
                }
                Term::TypeCon(type_con) => {
                    if self.seen_types.insert(type_con) {
                        self.types.push(type_con);
                    }
                }
                Term::Var(_)
                | Term::Ctor(_)
                | Term::Meta(_)
                | Term::Sort(..)
                | Term::Nat(_)
                | Term::U64(_)
                | Term::Str(_) => {}
                Term::App(fun, args) => {
                    push(fun);
                    for arg in store.terms(args) {
                        push(*arg);
                    }
                }
                Term::Pi(telescope, result, _) | Term::Lam(telescope, result) => {
                    push(result);
                    for term in telescope_terms(ctx, telescope) {
                        push(term);
                    }
                }
                Term::TupleTy(telescope, _) => {
                    for term in telescope_terms(ctx, telescope) {
                        push(term);
                    }
                }
                Term::Tuple(ty, fields) => {
                    push(ty);
                    for field in store.terms(fields) {
                        push(*field);
                    }
                }
                Term::Proj(base, ..) => push(base),
                Term::Let(id) => {
                    if let Some(data) = store.let_data(id) {
                        push(data.ty);
                        push(data.value);
                        push(data.body);
                    }
                }
                Term::Match(id) => {
                    if let Some(data) = store.match_data(id) {
                        push(data.scrutinee);
                        push(data.motive);
                        if let Some(default) = data.default {
                            push(default);
                        }
                        for branch in store.branches(data.branches) {
                            push(branch.body);
                            for term in telescope_terms(ctx, branch.hypotheses) {
                                push(term);
                            }
                        }
                    }
                }
                Term::Fix(id) => {
                    if let Some(data) = store.fix_data(id) {
                        push(data.result);
                        push(data.body);
                        for term in telescope_terms(ctx, data.telescope) {
                            push(term);
                        }
                    }
                }
                Term::Decided(id) => {
                    if let Some(data) = store.decided(id) {
                        push(data.goal);
                    }
                }
                Term::Join(id) => {
                    if let Some(data) = store.join_data(id) {
                        push(data.record);
                        push(data.ptr);
                        push(data.state);
                        for perm in store.terms(data.perms) {
                            push(*perm);
                        }
                    }
                }
            }
        }
    }

    /// Everything the binders of a telescope mention.
    fn telescope(&mut self, ctx: &Ctx, telescope: TelescopeId) {
        for term in telescope_terms(ctx, telescope) {
            self.term(ctx, term);
        }
    }

    /// The first definition met that is not `pub` and does not stand for a
    /// `pub` name. The item being checked is `pub`, so it never answers.
    fn first_private(
        &self,
        ctx: &Ctx,
        owners: &BTreeMap<TypeConId, ItemRef>,
        checked: ItemRef,
    ) -> Option<ItemRef> {
        for global in &self.globals {
            if let Some(private) = private_global(ctx, *global)
                && private != checked
            {
                return Some(private);
            }
        }
        for type_con in &self.types {
            let Some(owner) = owners.get(type_con).copied() else {
                continue;
            };
            if owner != checked && !is_pub(ctx.session(), owner) {
                return Some(owner);
            }
        }
        None
    }
}

/// The types and the defaults of the binders of a telescope.
fn telescope_terms(ctx: &Ctx, telescope: TelescopeId) -> Vec<TermId> {
    let Some(binders) = ctx.cx().store().telescope(telescope) else {
        return Vec::new();
    };
    binders
        .iter()
        .flat_map(|binder| std::iter::once(binder.ty).chain(binder.default))
        .collect()
}

/// The item of a global when it is private and does not stand for a `pub`
/// name. A private definition whose whole value is another global stands for
/// that global, so the chain is followed; a global of no item is none of the
/// program's definitions and is passed over.
fn private_global(ctx: &Ctx, global: GlobalId) -> Option<ItemRef> {
    let session = ctx.session();
    let first = ctx.item_of_global(global)?;
    let mut at = global;
    for _ in 0..MAX_DEPTH {
        let item = ctx.item_of_global(at)?;
        if is_pub(session, item) {
            return None;
        }
        let body = ctx.cx().signature().global(at)?.body;
        match body.and_then(|body| ctx.cx().store().term(body)) {
            Some(Term::Global(next)) => at = next,
            _ => return Some(first),
        }
    }
    Some(first)
}

/// Whether an item is exported.
fn is_pub(session: &Session, item: ItemRef) -> bool {
    session
        .items(item.module)
        .get(item.index as usize)
        .is_some_and(|found| found.is_pub)
}
