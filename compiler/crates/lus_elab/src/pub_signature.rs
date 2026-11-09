//! A `public` signature names `public` things (`lang.md` 2.9): the type of a `public`
//! definition, and the fields of a `public` constructor of a `public` type, mention
//! `public` definitions only. A private one there is LUS1011, at the
//! declaration.
//!
//! It is read on the core, after elaboration, so a type the checker inferred
//! counts as much as one that was written. A private definition whose value
//! is a `public` name, `Heap = std.memory.Heap;`, stands for that name and is
//! allowed. A field path through a private constructor, `vector.count`, is a
//! projection and mentions no definition, so it is allowed too.

use std::collections::{BTreeMap, BTreeSet};

use lus_diag::codes::PUB_SIGNATURE_MENTIONS_A_PRIVATE_NAME;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_term::children::children;
use lus_term::error::MAX_DEPTH;
use lus_term::ids::{GlobalId, TelescopeId, TermId, TypeConId};
use lus_term::term::Term;

use crate::ctx::Ctx;
use crate::items::ItemRef;
use crate::session::{ModuleState, Session};

/// One error of this check: the item it is about, and the diagnostic.
pub type Refusal = (ItemRef, Diagnostic);

/// Checks every `public` item of every module that was checked. An item that
/// `failed` says gave an error already is left alone: one definition gives
/// one error (`lang.md` section 8).
pub fn check<'r>(ctx: &Ctx<'_, 'r>, failed: &dyn Fn(ItemRef) -> bool) -> Vec<Refusal> {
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
fn type_owners<'r>(ctx: &Ctx<'_, 'r>, session: &Session) -> BTreeMap<TypeConId, ItemRef> {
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

/// The error of one `public` item, if its signature mentions a private
/// definition: its type first, then the fields of its `public` constructors.
fn check_item<'r>(
    ctx: &Ctx<'_, 'r>,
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
        mentioned.telescope(ctx, decl.own_fields);
        for index in ctx.cx().store().terms(decl.own_result_indices) {
            mentioned.term(ctx, *index);
        }
        if let Some(private) = mentioned.first_private(ctx, owners, item) {
            return Some(refusal(ctx, item, private, Some(ctor.sym)));
        }
    }
    None
}

/// LUS1011 at the name of the `public` item, with a note at the private one.
fn refusal<'r>(
    ctx: &Ctx<'_, 'r>,
    item: ItemRef,
    private: ItemRef,
    ctor: Option<lus_syntax::intern::Symbol>,
) -> Diagnostic {
    let session = ctx.session();
    let name = qualified(session, item);
    let other = qualified(session, private);
    let message = match ctor {
        Some(ctor) => format!(
            "`{name}` is `public` and its constructor `{}` mentions `{other}`, which is not",
            session.interner.get(ctor)
        ),
        None => format!("`{name}` is `public` and its type mentions `{other}`, which is not"),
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
        diag = diag.with_note(at, format!("`{other}` is defined here without `public`"));
    }
    diag
}

/// A definition as a message writes it: the last name of its module, then
/// its own name, `array_list.ArrayList` (`lang.md` 2.9).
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
    /// Everything a term mentions, in the order it is written. The walk
    /// holds its work in a `ArrayList`, and stops at the depth the checker stops
    /// at.
    fn term<'r>(&mut self, ctx: &Ctx<'_, 'r>, term: TermId) {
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
            match node {
                Term::Global(global, ..) => {
                    if self.seen_globals.insert(global) {
                        self.globals.push(global);
                    }
                }
                Term::TypeCon(type_con, ..) => {
                    if self.seen_types.insert(type_con) {
                        self.types.push(type_con);
                    }
                }
                Term::Decided(id) => {
                    if let Some(data) = store.decided(id) {
                        stack.push((data.goal, next));
                    }
                }
                _ => {}
            }
            let parts = children(store, ctx.cx().signature(), node).unwrap_or_default();
            // The first part written is taken up first.
            stack.extend(parts.iter().rev().map(|child| (child.term, next)));
        }
    }

    /// Everything the binders of a telescope mention.
    fn telescope<'r>(&mut self, ctx: &Ctx<'_, 'r>, telescope: TelescopeId) {
        for term in telescope_terms(ctx, telescope) {
            self.term(ctx, term);
        }
    }

    /// The first definition met that is not `public` and does not stand for a
    /// `public` name. The item being checked is `public`, so it never answers.
    fn first_private<'r>(
        &self,
        ctx: &Ctx<'_, 'r>,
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
fn telescope_terms<'r>(ctx: &Ctx<'_, 'r>, telescope: TelescopeId) -> Vec<TermId> {
    let Some(binders) = ctx.cx().store().telescope(telescope) else {
        return Vec::new();
    };
    binders
        .iter()
        .flat_map(|binder| std::iter::once(binder.ty).chain(binder.default.given()))
        .collect()
}

/// The item of a global when it is private and does not stand for a `public`
/// name. A private definition whose whole value is another global stands for
/// that global, so the chain is followed; a global of no item is none of the
/// program's definitions and is passed over, and so is a global the library
/// table knows, which the language reaches by its own forms.
fn private_global<'r>(ctx: &Ctx<'_, 'r>, global: GlobalId) -> Option<ItemRef> {
    let session = ctx.session();
    let first = ctx.item_of_global(global)?;
    // What an operator, `decide` or the table stands for at a number is a
    // private definition of that number's module, which every client reaches
    // by the operator (`lang.md` 2.9, 2.12).
    if ctx.cx().known_of(global).is_some() {
        return None;
    }
    let mut at = global;
    for _ in 0..MAX_DEPTH {
        let item = ctx.item_of_global(at)?;
        if is_pub(session, item) {
            return None;
        }
        let body = ctx.cx().signature().global(at)?.body();
        match body.and_then(|body| ctx.cx().store().term(body)) {
            Some(Term::Global(next, ..)) => at = next,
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
