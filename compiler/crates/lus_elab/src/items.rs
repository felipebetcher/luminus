//! The items of each module, the names each module binds from other modules,
//! and the errors of the top level.
//!
//! It is `lang.md` 2.2 and 2.9 read as an algorithm. [`collect`] walks the
//! modules in the order of the session, so the names a module takes from
//! another are there before it is read. A definition whose value is a module,
//! `array_list = std.array_list;`, binds that module and is no item; so does a name a
//! pattern on a module takes, `(Pointer, read = rd) = std.memory;`. Every other
//! definition, `external` and forward declaration is an item.

use std::collections::{BTreeMap, BTreeSet};

use lus_core::components::components;
use lus_diag::codes::{
    self, ENTRY_NOT_WRITTEN_AS_ASKED, FORWARD_DECLARATION_HAS_NO_DEFINITION, NAME_DEFINED_TWICE,
    NAME_NOT_PUB, PUB_DISAGREES, STATEMENT_NOT_ALLOWED, UNKNOWN_NAME,
};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{
    Ast, Attr, Expr, ExprId, FieldPat, Ident, Mark, NodeId, Pat, PatId, Stmt, StmtId,
};
use lus_syntax::intern::Symbol;
use lus_term::signature::{Compile, Inlining};

use crate::lookup::{Head, MemberError, Scoped, module_of_path};
use crate::session::{Bound, Module, ModuleId, ModuleState, Session};

/// Which of the top-level forms declares an item.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemKind {
    /// `name = value;`, with or without a forward declaration.
    Def,
    /// `external name: ty;`: whether it exists at runtime is the class of its
    /// type (`lang.md` 2.2).
    Extern,
}

/// One top-level name of a module: where it is written, whether it is
/// exported, and the statement it is in scope after.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Item {
    /// The name, at the place its definition writes it.
    pub name: Ident,
    /// True when the item is exported. With a forward declaration it is what
    /// the declaration says, which is what `lang.md` 2.2 makes the rule.
    pub is_pub: bool,
    /// Which form declares it.
    pub kind: ItemKind,
    /// Its forward declaration, when it has one.
    pub declaration: Option<StmtId>,
    /// The statement that defines it.
    pub definition: StmtId,
    /// The index of the top-level statement it is in scope after: its forward
    /// declaration when it has one, and its definition when it has none.
    pub in_scope_after: u32,
    /// The cycle of forward declarations the item is in, by the index of its
    /// first item, when it is in one: the items whose definitions mention
    /// each other, read off the text before anything is elaborated
    /// (`lang.md` 2.2). A call inside the cycle asks the checker for a
    /// default it leaves out (2.3).
    pub cycle: Option<u32>,
    /// The block the item is in (`lang.md` 1.4), by the index of its first
    /// item: the items whose levels are generalized together, over one
    /// level context. An item with no forward declaration that no earlier
    /// definition mentions ahead of it is a block of its own.
    pub block: u32,
}

/// One item of one module, which is what a lookup gives back.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ItemRef {
    /// The module the item belongs to.
    pub module: ModuleId,
    /// Its place in the items of that module.
    pub index: u32,
}

/// Builds the items and the bound names of every module of the session and
/// reports the errors of the top level: LUS1004 to LUS1007, LUS1009, and the
/// errors of a pattern on a module, one for each name at most. It runs once,
/// on the session that [`crate::load`] gave.
pub fn collect(session: &mut Session) {
    let count = session.modules().len();
    for index in 0..count {
        let Ok(index) = u32::try_from(index) else {
            continue;
        };
        let id = ModuleId::new(index);
        // A module comes after every module it reaches, so the names it
        // takes from them are in the session already.
        let found = Collector::run(session, id);
        session.set_items(id, found.items, found.bound);
        for diag in found.diags {
            session.report(diag);
        }
    }
    session.sort_diagnostics();
}

/// Gives every item that is in a cycle of mentions the index of the first
/// item of its cycle (`lang.md` 2.2). A name is only in scope after its
/// definition or its forward declaration, so a cycle always goes through a
/// forward declaration, and an item that mentions itself is a cycle of one.
/// The walk reads names as written: a local that hides a top-level name
/// counts as a mention, which only makes a cycle larger.
fn cycles(ast: &Ast, items: &mut [Item]) {
    let by_name: BTreeMap<Symbol, usize> = items
        .iter()
        .enumerate()
        .map(|(at, item)| (item.name.sym, at))
        .collect();
    let edges: Vec<Vec<usize>> = items
        .iter()
        .map(|item| {
            let names = ast.bare_names(vec![NodeId::Stmt(item.definition)]);
            let found: BTreeSet<usize> = names
                .filter_map(|name| by_name.get(&name.sym).copied())
                .collect();
            found.into_iter().collect()
        })
        .collect();
    let mut cycle_of: Vec<Option<u32>> = vec![None; items.len()];
    for members in components(items.len(), &edges) {
        let recursive = match members.as_slice() {
            [one] => edges.get(*one).is_some_and(|targets| targets.contains(one)),
            _ => true,
        };
        if !recursive {
            continue;
        }
        // The members come in the order of their numbers.
        let first = members.first().and_then(|first| u32::try_from(*first).ok());
        for member in members {
            if let Some(slot) = cycle_of.get_mut(member) {
                *slot = first;
            }
        }
    }
    for (item, cycle) in items.iter_mut().zip(cycle_of) {
        item.cycle = cycle;
    }
}

/// Gives every item the index of the first item of its block (`lang.md`
/// 1.4). A definition that mentions an item whose block is still open where
/// the definition stands, as an item declared ahead whose definition comes
/// later, stands at levels that block names before they are generalized, so
/// the two are one block. That covers each cycle of forward declarations,
/// and each statement between a declaration and its definition that
/// mentions a name of the cycle, directly or through another such
/// statement. Mentions are read off the text, as the cycles are, so a block
/// is never smaller than it must be.
///
/// # Cost
///
/// One walk of the names of each definition, then passes over the mentions
/// until no block grows: a union for each mention of an item whose block
/// closes later, with path halving.
fn blocks(ast: &Ast, items: &mut [Item]) {
    let place: BTreeMap<StmtId, usize> = ast
        .stmt_list(ast.top)
        .iter()
        .enumerate()
        .map(|(at, stmt)| (*stmt, at))
        .collect();
    let defined_at = |item: &Item| place.get(&item.definition).copied().unwrap_or(usize::MAX);
    let by_name: BTreeMap<Symbol, usize> = items
        .iter()
        .enumerate()
        .map(|(at, item)| (item.name.sym, at))
        .collect();
    let mentions: Vec<Vec<usize>> = items
        .iter()
        .map(|item| {
            ast.bare_names(vec![NodeId::Stmt(item.definition)])
                .into_iter()
                .filter_map(|name| by_name.get(&name.sym).copied())
                .collect()
        })
        .collect();
    let mut parent: Vec<usize> = (0..items.len()).collect();
    // The last definition of each block, by its root: the block closes there.
    let mut closes: Vec<usize> = items.iter().map(defined_at).collect();
    let root = |parent: &mut Vec<usize>, mut at: usize| {
        while let Some(&up) = parent.get(at)
            && up != at
        {
            let above = parent.get(up).copied().unwrap_or(up);
            if let Some(slot) = parent.get_mut(at) {
                *slot = above;
            }
            at = above;
        }
        at
    };
    // A union can move a block's close later, which can open it to an item
    // looked at before, so the passes go on until no block grows.
    loop {
        let mut grew = false;
        for (at, item) in items.iter().enumerate() {
            let here = defined_at(item);
            for &target in mentions.get(at).map(Vec::as_slice).unwrap_or(&[]) {
                let (one, two) = (root(&mut parent, at), root(&mut parent, target));
                let open = closes.get(two).is_some_and(|&close| close > here);
                if one == two || !open {
                    continue;
                }
                // The smaller index stands for the block, so it is its first
                // item.
                let (low, high) = (one.min(two), one.max(two));
                let close = closes.get(one).copied().max(closes.get(two).copied());
                if let Some(slot) = parent.get_mut(high) {
                    *slot = low;
                }
                if let (Some(slot), Some(close)) = (closes.get_mut(low), close) {
                    *slot = close;
                }
                grew = true;
            }
        }
        if !grew {
            break;
        }
    }
    for at in 0..items.len() {
        let first = root(&mut parent, at);
        if let Some(item) = items.get_mut(at) {
            item.block = u32::try_from(first).unwrap_or(u32::MAX);
        }
    }
}

/// LUS1012 for every label that nothing in its scope mentions (`lang.md`
/// 2.2, 2.5 and 2.14). A label is in scope in the body only: the constructors
/// of a `type`, the body of a `function`, the body of a `loop`. A mention is
/// read off the text, as the cycles are, so a local that hides the label and
/// is named counts too: that only lets a label pass, never refuses one.
fn labels_never_mentioned(
    session: &Session,
    ast: &Ast,
    file: lus_diag::span::FileId,
) -> Vec<Diagnostic> {
    let mut found = Vec::new();
    let mut work: Vec<NodeId> = ast
        .stmt_list(ast.top)
        .iter()
        .map(|stmt| NodeId::Stmt(*stmt))
        .collect();
    while let Some(node) = work.pop() {
        ast.children_into(node, &mut work);
        let NodeId::Expr(expr) = node else {
            continue;
        };
        let (label, scope, what, own): (Ident, Vec<NodeId>, &str, &str) = match *ast.expr(expr) {
            Expr::Function(id) => {
                let Some(data) = ast.function(id) else {
                    continue;
                };
                let (Some(label), Some(body)) = (data.label, data.body) else {
                    continue;
                };
                (label, vec![NodeId::Expr(body)], "function", "self")
            }
            Expr::Loop(id) => {
                let Some(data) = ast.loop_data(id) else {
                    continue;
                };
                let Some(label) = data.label else {
                    continue;
                };
                (label, vec![NodeId::Expr(data.body)], "loop", "self")
            }
            Expr::TypeDef(id) => {
                let Some(label) = ast.type_def(id).and_then(|data| data.label) else {
                    continue;
                };
                let ctors = ast
                    .children(node)
                    .filter(|child| matches!(child, NodeId::Ctor(_)))
                    .collect();
                (label, ctors, "type", "Self")
            }
            _ => continue,
        };
        if ast.bare_names(scope).any(|name| name.sym == label.sym) {
            continue;
        }
        let text = session.interner.get(label.sym).to_string();
        let diagnostic = Diagnostic::new(
            codes::LABEL_NEVER_MENTIONED,
            Loc::new(file, label.span),
            format!(
                "`{text}` names this `{what}`, and nothing mentions it; `{own}` names the innermost one: drop the label"
            ),
        )
        .with_data("label", Data::str(text))
        .with_data("names", Data::str(what));
        // The fix drops the label with the space before it. The label
        // changes nothing, so it is a warning, and one with no fix is not
        // reported (`lang.md` 8).
        let source = session.sources.text(file);
        let start = label.span.start as usize;
        if start > 0 && source.get(start.saturating_sub(1)..start) == Some(" ") {
            let span =
                lus_diag::span::Span::new(label.span.start.saturating_sub(1), label.span.end);
            found.push(diagnostic.with_edit(Loc::new(file, span), "").as_warning());
        }
    }
    found
}

/// The attributes there are (`lang.md` 2.2), in the order a message lists
/// them.
const ATTRIBUTES: [&str; 4] = ["inline", "noinline", "cold", "tagged"];

/// The widths `tagged` takes, each with its bytes (`lang.md` 2.2).
const WIDTHS: [(&str, u32); 4] = [("u8", 1), ("u16", 2), ("u32", 4), ("u64", 8)];

/// What the attributes before a top-level statement ask.
#[derive(Clone, Copy, Default)]
pub(crate) struct Asked {
    /// How the code of the definition is compiled.
    pub(crate) compile: Compile,
    /// `tagged(W)`: the bytes of the tag, and the attribute, where an error
    /// of the type former it stands before is told.
    pub(crate) tagged: Option<(u32, Span)>,
}

/// What the attributes before a top-level statement ask, and LUS1014 and
/// LUS1015 for each that is no attribute or does not fit (`lang.md` 2.2).
/// An attribute that gives an error asks nothing. Each attribute is one
/// cause, so it gives one error at most: an unknown name first, then the
/// statement it stands before, its arguments, a second time, and its
/// opposite.
///
/// Whether the constructors of a `type` that `tagged` stands before have
/// result types that unify is read where its former is made,
/// `crate::inductive::type_body`: it needs them elaborated.
///
/// # Cost
///
/// Quadratic in the number of attributes of the statement, which is a
/// handful: each is compared with the ones before it.
///
/// # Called by
///
/// [`attributes_that_do_not_fit`], `crate::top::item_statement`, which
/// writes what they ask of a function into the signature, and
/// `crate::inductive::type_body`, which writes the width of the tag.
pub(crate) fn read_attributes(
    session: &Session,
    ast: &Ast,
    file: lus_diag::span::FileId,
    stmt: StmtId,
) -> (Asked, Vec<Diagnostic>) {
    let mut asked = Asked::default();
    let mut found = Vec::new();
    let attrs = ast.attributes(stmt);
    let place = misplaced(ast, stmt);
    // An empty list states nothing: it is a warning whose fix deletes it,
    // with the blanks after it (`lang.md` 2.2).
    if attrs.is_empty()
        && let Some(span) = ast.attribute_list_span(stmt)
    {
        let source = session.sources.text(file);
        let end = source
            .get(span.end as usize..)
            .map_or(0, |after| after.len() - after.trim_start().len());
        let blanks = u32::try_from(end).unwrap_or(0);
        let deleted = lus_diag::span::Span::new(span.start, span.end.saturating_add(blanks));
        found.push(
            Diagnostic::new(
                codes::ATTRIBUTE_DOES_NOT_FIT,
                Loc::new(file, span),
                "`#[]` names no attribute: delete it".to_string(),
            )
            .with_data("attribute", Data::str("#[]"))
            .with_data("why", Data::str("the list is empty"))
            .with_edit(Loc::new(file, deleted), "")
            .as_warning(),
        );
    }
    for (at, attr) in attrs.iter().enumerate() {
        let text = session.interner.get(attr.name.sym);
        let loc = Loc::new(file, attr.span);
        if !ATTRIBUTES.contains(&text) {
            let names: Vec<String> = ATTRIBUTES.iter().map(|name| format!("`{name}`")).collect();
            let listed = match names.split_last() {
                Some((last, before)) if !before.is_empty() => {
                    format!("{} and {last}", before.join(", "))
                }
                _ => names.concat(),
            };
            found.push(
                Diagnostic::new(
                    codes::UNKNOWN_ATTRIBUTE,
                    loc,
                    format!("`{text}` is no attribute; the attributes are {listed}"),
                )
                .with_data("attribute", Data::str(text))
                .with_data(
                    "attributes",
                    Data::List(ATTRIBUTES.iter().map(|name| Data::str(*name)).collect()),
                ),
            );
            continue;
        }
        let earlier = attrs.get(..at).unwrap_or(&[]);
        let same = |other: &&Attr| other.name.sym == attr.name.sym;
        let opposite = match text {
            "inline" => Some("noinline"),
            "noinline" => Some("inline"),
            _ => None,
        };
        let against = |other: &&Attr| {
            opposite.is_some_and(|name| session.interner.get(other.name.sym) == name)
        };
        // The place and the arguments, which are each attribute's own.
        let own = match text {
            "tagged" => tag_width(session, ast, stmt, attr).map(Some),
            _ => compiled(text, place, attr).map(|()| None),
        };
        let (message, why, note) = match own {
            Err((message, why)) => (message, why, None),
            Ok(_) if let Some(first) = earlier.iter().find(same) => (
                format!("`{text}` is written twice"),
                "it is written twice".to_string(),
                Some((first.span, "written here first")),
            ),
            Ok(_) if let Some(other) = earlier.iter().find(against) => (
                "`inline` and `noinline` do not stand together".to_string(),
                format!("it stands beside `{}`", opposite.unwrap_or_default()),
                Some((other.span, "the other one")),
            ),
            Ok(width) => {
                match (text, width) {
                    (_, Some(width)) => asked.tagged = Some((width, attr.span)),
                    ("inline", _) => asked.compile.inline = Inlining::Always,
                    ("noinline", _) => asked.compile.inline = Inlining::Never,
                    _ => asked.compile.cold = true,
                }
                continue;
            }
        };
        let mut diag = Diagnostic::new(codes::ATTRIBUTE_DOES_NOT_FIT, loc, message)
            .with_data("attribute", Data::str(text))
            .with_data("why", Data::str(why));
        if let Some((span, note)) = note {
            diag = diag.with_note(Loc::new(file, span), note);
        }
        found.push(diag);
    }
    (asked, found)
}

/// Why an attribute of compilation does not fit where it stands, as the
/// message and the reason: it stands before what is not a function that
/// runs, `place`, or it is given arguments (`lang.md` 2.2).
fn compiled(text: &str, place: Option<&str>, attr: &Attr) -> Result<(), (String, String)> {
    if let Some(place) = place {
        return Err((
            format!(
                "`{text}` stands only before a definition whose value is a `function` that runs, and this is {place}"
            ),
            format!("it stands before {place}"),
        ));
    }
    if !attr.args.is_empty() {
        return Err((
            format!("`{text}` takes no arguments"),
            "it takes arguments".to_string(),
        ));
    }
    Ok(())
}

/// The bytes of the tag `tagged(W)` asks, or why it does not fit, as the
/// message and the reason: it stands before the definition of a `type` of
/// more than one constructor that is not declared `ghost` or `tracked`, and
/// takes one argument, a width that holds the number of the last
/// constructor (`lang.md` 2.2).
fn tag_width(
    session: &Session,
    ast: &Ast,
    stmt: StmtId,
    attr: &Attr,
) -> Result<u32, (String, String)> {
    let count = tagged_type(ast, stmt).map_err(|place| {
        (
            format!(
                "`tagged` stands only before the definition of a `type` that needs a tag, and this is {place}"
            ),
            format!("it stands before {place}"),
        )
    })?;
    let arg = match ast.expr_list(attr.args) {
        [one] => *one,
        [] => {
            return Err((
                "`tagged` takes one argument, the width of the tag: `u8`, `u16`, `u32` or `u64`"
                    .to_string(),
                "it has no argument".to_string(),
            ));
        }
        many => {
            return Err((
                format!(
                    "`tagged` takes one argument, the width of the tag, and is given {}",
                    many.len()
                ),
                "it has more than one argument".to_string(),
            ));
        }
    };
    let written = match *ast.expr(arg) {
        Expr::Name(name) => Some(session.interner.get(name.sym)),
        _ => None,
    };
    let Some(&(name, bytes)) =
        written.and_then(|text| WIDTHS.iter().find(|(width, _)| *width == text))
    else {
        let shown = written.map_or("the argument".to_string(), |text| format!("`{text}`"));
        return Err((
            format!("{shown} is no width of a tag: write `u8`, `u16`, `u32` or `u64`"),
            "its argument is not `u8`, `u16`, `u32` or `u64`".to_string(),
        ));
    };
    let least = lus_core::layout::smallest_tag(count);
    if bytes < least {
        let last = count.saturating_sub(1);
        let enough = WIDTHS
            .iter()
            .find(|(_, width)| *width == least)
            .map_or("u64", |(width, _)| *width);
        return Err((
            format!(
                "`{name}` does not hold {last}, the number of the last constructor: write `{enough}`"
            ),
            "its width does not hold the number of the last constructor".to_string(),
        ));
    }
    Ok(bytes)
}

/// How many constructors the `type` a statement defines has, or what the
/// statement is when `tagged` may not stand before it: the definition of a
/// `type` of more than one constructor, not declared `ghost` or `tracked`
/// (`lang.md` 2.2). One constructor needs no tag (`lang.md` 3.3).
fn tagged_type(ast: &Ast, stmt: StmtId) -> Result<usize, &'static str> {
    let value = match *ast.stmt(stmt) {
        Stmt::Def {
            value: Some(value), ..
        } => value,
        Stmt::Def { value: None, .. } => return Err("a forward declaration"),
        Stmt::Extern { .. } => return Err("an `external`"),
        _ => return Err("a pattern on a module"),
    };
    let (mark, value) = match *ast.expr(value) {
        Expr::Marked { mark, inner } => (Some(mark), inner),
        _ => (None, value),
    };
    let Expr::TypeDef(id) = *ast.expr(value) else {
        return Err("a definition whose value is no `type`");
    };
    match mark {
        Some(Mark::Zero) => return Err("a `ghost type`"),
        Some(Mark::Tracked) => return Err("a `tracked type`"),
        _ => {}
    }
    match ast
        .type_def(id)
        .map_or(0, |data| ast.ctors(data.ctors).len())
    {
        0 => Err("a `type` of no constructor, which needs no tag"),
        1 => Err("a `type` of one constructor, which needs no tag"),
        count => Ok(count),
    }
}

/// What a statement is when attributes may not stand before it, or nothing
/// when they may: a definition whose value is a `function` with a body that
/// runs, which is not `tracked`, not `ghost` and not `async` (`lang.md` 2.2).
fn misplaced(ast: &Ast, stmt: StmtId) -> Option<&'static str> {
    let value = match *ast.stmt(stmt) {
        Stmt::Def {
            value: Some(value), ..
        } => value,
        Stmt::Def { value: None, .. } => return Some("a forward declaration"),
        Stmt::Extern { .. } => return Some("an `external`"),
        _ => return Some("a pattern on a module"),
    };
    let value = match *ast.expr(value) {
        Expr::Marked {
            mark: Mark::Tracked,
            ..
        } => return Some("a `tracked` function"),
        Expr::Marked {
            mark: Mark::Zero, ..
        } => return Some("a `ghost` function"),
        Expr::Marked { inner, .. } => inner,
        _ => value,
    };
    match *ast.expr(value) {
        Expr::Function(id) if ast.function(id).is_some_and(|data| data.body.is_some()) => None,
        Expr::Function(_) => Some("a function type"),
        Expr::Lambda { .. } => None,
        Expr::Async(_) => Some("an `async function`"),
        _ => Some("a definition whose value is no function"),
    }
}

/// LUS1014 and LUS1015 for the attributes of every top-level statement of a
/// module (`lang.md` 2.2).
fn attributes_that_do_not_fit(
    session: &Session,
    ast: &Ast,
    file: lus_diag::span::FileId,
) -> Vec<Diagnostic> {
    ast.stmt_list(ast.top)
        .iter()
        .flat_map(|&stmt| read_attributes(session, ast, file, stmt).1)
        .collect()
}

/// Where an error of this phase sits: one top-level statement, and, for an
/// entry of a pattern on a module, its place in the pattern. Each entry is a
/// cause of its own, so each one is told.
type Site = (StmtId, Option<u32>);

/// What one module gives: its items, the names it binds from modules, and
/// its errors.
struct Collected {
    items: Vec<Item>,
    bound: Vec<Bound>,
    diags: Vec<Diagnostic>,
}

impl Collected {
    /// What a module that is not checked gives.
    fn nothing() -> Self {
        Collected {
            items: Vec::new(),
            bound: Vec::new(),
            diags: Vec::new(),
        }
    }
}

/// What a top-level name of the module is bound to while the items are built.
struct Slot {
    /// The name as the first statement that took it writes it. The note of a
    /// later error points there.
    first: Ident,
    /// How far the name has come.
    state: State,
}

/// How far a top-level name has come while the items are built.
enum State {
    /// A forward declaration that is waiting for its definition.
    Declared {
        /// The statement that declares it.
        stmt: StmtId,
        /// Whether the declaration says `public`.
        is_pub: bool,
        /// The top-level statement it is in scope after.
        at: u32,
    },
    /// A name that needs nothing more: an item, a name bound from a module,
    /// or a declaration that an `external` took.
    Taken,
}

/// The walk over the top-level statements of one module.
struct Collector<'a> {
    session: &'a Session,
    id: ModuleId,
    me: &'a Module,
    slots: BTreeMap<Symbol, Slot>,
    /// The binding sites that have an error of this phase already.
    reported: BTreeSet<Site>,
    out: Collected,
}

impl<'a> Collector<'a> {
    /// The items, the bound names and the errors of one module. A module
    /// that is not `Ok` gets none of the three: its file is not read this
    /// far.
    fn run(session: &'a Session, id: ModuleId) -> Collected {
        let Some(me) = session.module(id) else {
            return Collected::nothing();
        };
        if me.state != ModuleState::Ok {
            return Collected::nothing();
        }
        let mut collector = Collector {
            session,
            id,
            me,
            slots: BTreeMap::new(),
            reported: BTreeSet::new(),
            out: Collected::nothing(),
        };
        let top: Vec<StmtId> = me.ast.stmt_list(me.ast.top).to_vec();
        for (at, stmt) in top.into_iter().enumerate() {
            let Ok(at) = u32::try_from(at) else {
                continue;
            };
            collector.statement(stmt, at);
        }
        collector.declarations_with_no_definition();
        cycles(&me.ast, &mut collector.out.items);
        blocks(&me.ast, &mut collector.out.items);
        let unmentioned = labels_never_mentioned(session, &me.ast, me.file);
        collector.out.diags.extend(unmentioned);
        let misfits = attributes_that_do_not_fit(session, &me.ast, me.file);
        collector.out.diags.extend(misfits);
        collector.out
    }

    /// One top-level statement. A statement of another kind, such as the
    /// `Error` a broken file leaves, declares nothing.
    fn statement(&mut self, stmt: StmtId, at: u32) {
        match *self.me.ast.stmt(stmt) {
            Stmt::Def {
                is_pub,
                name,
                value: None,
                ..
            } => self.forward_declaration(stmt, name, is_pub, at),
            Stmt::Def {
                is_pub,
                name,
                ty,
                value: Some(value),
            } => {
                // A definition whose value is a module binds the module
                // (`lang.md` 2.9). One with a declared type, or that answers
                // a forward declaration, asks the module for a type, which is
                // the elaborator's error.
                if ty.is_none()
                    && self.waiting(name.sym).is_none()
                    && let Some(target) = self.module_expr(value)
                {
                    self.module_definition(stmt, name, is_pub, at, target);
                } else {
                    self.definition(stmt, name, is_pub, at);
                }
            }
            Stmt::Extern { is_pub, name, .. } => {
                self.declared_name(stmt, name, is_pub, at, ItemKind::Extern);
            }
            Stmt::Let {
                pat,
                ty,
                value,
                exits,
            } => {
                let target = if ty.is_none() && exits.is_none() {
                    self.module_expr(value)
                } else {
                    None
                };
                match (target, self.me.ast.pat(pat)) {
                    (Some(target), Pat::Tuple(fields)) => {
                        let fields = self.me.ast.field_pats(*fields).to_vec();
                        self.pattern_on_module(stmt, at, target, &fields);
                    }
                    _ => self.not_a_module(stmt, pat),
                }
            }
            _ => {}
        }
    }

    /// The module an expression of the top level names, when it names one.
    fn module_expr(&self, expr: ExprId) -> Option<ModuleId> {
        let bound = &self.out.bound;
        let slots = &self.slots;
        let mut scoped = |sym: Symbol| {
            if let Some(found) = bound.iter().find(|found| found.name.sym == sym) {
                return match found.target {
                    Head::Module(target) => Scoped::Module(target),
                    Head::Item(_) => Scoped::Value,
                };
            }
            if slots.contains_key(&sym) {
                Scoped::Value
            } else {
                Scoped::Outside
            }
        };
        module_of_path(self.session, self.id, &self.me.ast, expr, &mut scoped)
    }

    /// `array_list = std.array_list;`: the name binds the module, and `public` exports it.
    fn module_definition(
        &mut self,
        stmt: StmtId,
        name: Ident,
        is_pub: bool,
        at: u32,
        target: ModuleId,
    ) {
        if self.defined_twice((stmt, None), name) {
            return;
        }
        self.bind(stmt, at, name, is_pub, Head::Module(target));
    }

    /// `(a, b = c, public d) = std.m;`: each entry takes the field it names and
    /// binds it under the name the file writes (`lang.md` 2.9). The entries
    /// go in any order, and a field not listed is not bound.
    fn pattern_on_module(&mut self, stmt: StmtId, at: u32, target: ModuleId, fields: &[FieldPat]) {
        for (index, field) in fields.iter().enumerate() {
            let site = (stmt, Some(u32::try_from(index).unwrap_or(u32::MAX)));
            let Some((field_name, bound)) = self.entry(site, fields, index) else {
                continue;
            };
            match self.session.member(target, field_name.sym) {
                Ok(head) => {
                    if !self.defined_twice(site, bound) {
                        self.bind(stmt, at, bound, field.is_pub, head);
                    }
                }
                Err(MemberError::Unknown) => {
                    let closest = self.session.near_names(target, field_name.sym);
                    self.no_such_field(site, target, field_name, closest);
                }
                Err(MemberError::NotPub { module, span }) => {
                    self.not_pub(site, module, field_name, span);
                }
                // The module was not checked, and this one is not either.
                Err(MemberError::NotChecked) => {}
            }
        }
    }

    /// The field an entry of a pattern on a module names and the name it
    /// binds it as, or `None` after the error of an entry that is not written
    /// as a module asks: every field is named, and bound to a name. `alone`
    /// is true for the one entry of a pattern, which is written `(name =
    /// name)`, since `(name)` would be a grouping.
    fn entry(&mut self, site: Site, fields: &[FieldPat], index: usize) -> Option<(Ident, Ident)> {
        let field = fields.get(index)?;
        let alone = fields.len() == 1;
        let pat = self.me.ast.pat(field.pat);
        match (field.name, pat) {
            (None, Pat::Name(name)) => Some((*name, *name)),
            (Some(label), Pat::Name(name)) if label.sym == name.sym && !alone => {
                // Written out, it says the same thing twice: a warning, and
                // the binding is kept.
                let text = self.text(name.sym);
                let span = label.span.join(name.span);
                let diag = Diagnostic::new(
                    ENTRY_NOT_WRITTEN_AS_ASKED,
                    self.loc(span),
                    format!("`{text} = {text}` names the field twice: write `{text}`"),
                )
                .with_data("entry", Data::str(format!("{text} = {text}")))
                .with_data("rule", Data::str(format!("write `{text}`")))
                .with_edit(self.loc(span), text.clone())
                .as_warning();
                self.report(site, diag);
                Some((label, *name))
            }
            (Some(label), Pat::Name(name)) => Some((label, *name)),
            (Some(label), Pat::Wildcard) => {
                // It binds nothing, as the field left out: a warning whose
                // fix takes the entry off with the comma beside it.
                let text = self.text(label.sym);
                let span = label.span.join(self.me.ast.pat_span(field.pat));
                let entry_of = |field: &FieldPat| {
                    let pat = self.me.ast.pat_span(field.pat);
                    field.name.map_or(pat, |label| label.span.join(pat))
                };
                let deleted = match (fields.get(index + 1), index.checked_sub(1)) {
                    (Some(next), _) => Some(Span::new(span.start, entry_of(next).start)),
                    (None, Some(before)) => fields
                        .get(before)
                        .map(|before| Span::new(entry_of(before).end, span.end)),
                    (None, None) => None,
                };
                let mut diag = Diagnostic::new(
                    ENTRY_NOT_WRITTEN_AS_ASKED,
                    self.loc(span),
                    format!("`{text} = _` binds nothing: leave it out"),
                )
                .with_data("entry", Data::str(format!("{text} = _")))
                .with_data("rule", Data::str("leave it out"));
                if let Some(deleted) = deleted {
                    diag = diag.with_edit(self.loc(deleted), "").as_warning();
                    self.report(site, diag);
                }
                None
            }
            _ => {
                let span = self.me.ast.pat_span(field.pat);
                let diag = Diagnostic::new(
                    ENTRY_NOT_WRITTEN_AS_ASKED,
                    self.loc(span),
                    "a field of a module is taken by its name: write `name` or `name = other`",
                )
                .with_data("rule", Data::str("write `name` or `name = other`"));
                self.report(site, diag);
                None
            }
        }
    }

    /// LUS0005 for a pattern binding at the top level whose value is no
    /// module: the top level takes a pattern on a module only (`lang.md`
    /// 2.2 and 2.9).
    fn not_a_module(&mut self, stmt: StmtId, pat: PatId) {
        let span = self.me.ast.stmt_span(stmt);
        let diag = Diagnostic::new(
            STATEMENT_NOT_ALLOWED,
            self.loc(span),
            "a pattern binding at the top level takes names from a module",
        )
        .with_data("what", Data::str("a pattern binding on a value"))
        .with_note(
            self.loc(self.me.ast.pat_span(pat)),
            "bind a module, or take the value apart inside a body",
        );
        self.report((stmt, None), diag);
    }

    /// LUS1004 for an entry that names no `public` field of the module, with
    /// the closest ones.
    fn no_such_field(&mut self, site: Site, target: ModuleId, name: Ident, closest: Vec<String>) {
        let text = self.text(name.sym);
        let short = self.session.short_name(target).to_string();
        let mut diag = Diagnostic::new(
            UNKNOWN_NAME,
            self.at(name),
            format!("`{short}` has no `{text}`"),
        )
        .with_data("name", Data::str(text))
        .with_data("where", Data::str(self.session.name_of(target)));
        if !closest.is_empty() {
            diag = diag.with_data(
                "closest",
                Data::List(closest.into_iter().map(Data::Str).collect()),
            );
        }
        self.report(site, diag);
    }

    /// LUS1005 for an entry that names a field the module does not export,
    /// with a note where the module defines it.
    fn not_pub(&mut self, site: Site, module: ModuleId, name: Ident, defined: Span) {
        let text = self.text(name.sym);
        let owner = self.session.name_of(module).to_string();
        let mut diag = Diagnostic::new(
            NAME_NOT_PUB,
            self.at(name),
            format!("`{text}` is not `public` in `{owner}`"),
        )
        .with_data("name", Data::str(text.clone()))
        .with_data("module", Data::str(owner));
        if let Some(file) = self.session.module(module).map(|found| found.file) {
            diag = diag.with_note(
                Loc::new(file, defined),
                format!("`{text}` is defined here without `public`"),
            );
        }
        self.report(site, diag);
    }

    /// Binds a name of the file to an item of another module or to a module.
    fn bind(&mut self, stmt: StmtId, at: u32, name: Ident, is_pub: bool, target: Head) {
        self.out.bound.push(Bound {
            name,
            is_pub,
            target,
            definition: stmt,
            in_scope_after: at,
        });
        self.slots.insert(
            name.sym,
            Slot {
                first: name,
                state: State::Taken,
            },
        );
    }

    /// `name: ty;`, a forward declaration, which puts the name in scope from
    /// the statement after it.
    fn forward_declaration(&mut self, stmt: StmtId, name: Ident, is_pub: bool, at: u32) {
        if self.defined_twice((stmt, None), name) {
            return;
        }
        self.slots.insert(
            name.sym,
            Slot {
                first: name,
                state: State::Declared { stmt, is_pub, at },
            },
        );
    }

    /// `name = value;`, which is the definition of a forward declaration above
    /// when there is one.
    fn definition(&mut self, stmt: StmtId, name: Ident, is_pub: bool, at: u32) {
        if let Some((first, declaration, declared, scope)) = self.waiting(name.sym) {
            if declared != is_pub {
                self.pub_disagrees(stmt, name, first, is_pub);
            }
            self.out.items.push(Item {
                name,
                // The declaration is what `lang.md` 2.2 makes the rule, so it
                // is what the item goes on with when the two disagree.
                is_pub: declared,
                kind: ItemKind::Def,
                declaration: Some(declaration),
                definition: stmt,
                in_scope_after: scope,
                cycle: None,
                block: 0,
            });
            self.set_state(name.sym, State::Taken);
            return;
        }
        if self.defined_twice((stmt, None), name) {
            return;
        }
        self.add_item(name, is_pub, ItemKind::Def, stmt, at);
    }

    /// `external name: ty;`. It cannot be the definition of a forward
    /// declaration, so one that follows a declaration of its name takes it a
    /// second time.
    fn declared_name(&mut self, stmt: StmtId, name: Ident, is_pub: bool, at: u32, kind: ItemKind) {
        if let Some((first, ..)) = self.waiting(name.sym) {
            self.name_defined_twice((stmt, None), name, first);
            // The declaration was answered, badly, so it is no LUS1006; and
            // the statement that is LUS1007 is no item.
            self.set_state(name.sym, State::Taken);
            return;
        }
        if self.defined_twice((stmt, None), name) {
            return;
        }
        self.add_item(name, is_pub, kind, stmt, at);
    }

    /// Adds an item with no forward declaration and binds its name.
    fn add_item(&mut self, name: Ident, is_pub: bool, kind: ItemKind, stmt: StmtId, at: u32) {
        self.out.items.push(Item {
            name,
            is_pub,
            kind,
            declaration: None,
            definition: stmt,
            in_scope_after: at,
            cycle: None,
            block: 0,
        });
        self.slots.insert(
            name.sym,
            Slot {
                first: name,
                state: State::Taken,
            },
        );
    }

    /// The forward declaration of that name that is still waiting for its
    /// definition: where it is written, its statement, its `public` and the
    /// statement it is in scope after.
    fn waiting(&self, name: Symbol) -> Option<(Ident, StmtId, bool, u32)> {
        match self.slots.get(&name) {
            Some(Slot {
                first,
                state: State::Declared { stmt, is_pub, at },
            }) => Some((*first, *stmt, *is_pub, *at)),
            _ => None,
        }
    }

    /// Moves a name on, keeping the place the first statement wrote it.
    fn set_state(&mut self, name: Symbol, state: State) {
        if let Some(slot) = self.slots.get_mut(&name) {
            slot.state = state;
        }
    }

    /// Reports LUS1007 when the name is taken already. A name that is
    /// LUS1007 is bound to nothing from then on.
    fn defined_twice(&mut self, site: Site, name: Ident) -> bool {
        let Some(first) = self.slots.get(&name.sym).map(|slot| slot.first) else {
            return false;
        };
        self.name_defined_twice(site, name, first);
        true
    }

    /// Reports LUS1007 at a name that is taken already, with a note at the
    /// statement that took it.
    fn name_defined_twice(&mut self, site: Site, name: Ident, first: Ident) {
        let text = self.text(name.sym);
        let diag = Diagnostic::new(
            NAME_DEFINED_TWICE,
            self.at(name),
            format!("`{text}` is defined twice"),
        )
        .with_data("name", Data::str(text))
        .with_note(self.at(first), "the first is here");
        self.report(site, diag);
    }

    /// Reports LUS1009 at the definition, with a note at its forward
    /// declaration. `is_pub` is what the definition says, so the message says
    /// which of the two has the `public`.
    fn pub_disagrees(&mut self, stmt: StmtId, name: Ident, declaration: Ident, is_pub: bool) {
        let text = self.text(name.sym);
        let message = if is_pub {
            format!("`{text}` is defined `public` and declared without it")
        } else {
            format!("`{text}` is declared `public` and defined without it")
        };
        let diag = Diagnostic::new(PUB_DISAGREES, self.at(name), message)
            .with_data("name", Data::str(text))
            .with_note(self.at(declaration), "the forward declaration is here");
        self.report((stmt, None), diag);
    }

    /// Reports LUS1006 for each forward declaration that stayed and that no
    /// definition answered.
    fn declarations_with_no_definition(&mut self) {
        let waiting: Vec<(StmtId, Ident)> = self
            .slots
            .values()
            .filter_map(|slot| match slot.state {
                State::Declared { stmt, .. } => Some((stmt, slot.first)),
                State::Taken => None,
            })
            .collect();
        for (stmt, name) in waiting {
            let text = self.text(name.sym);
            let diag = Diagnostic::new(
                FORWARD_DECLARATION_HAS_NO_DEFINITION,
                self.at(name),
                format!("`{text}` is declared and never defined"),
            )
            .with_data("name", Data::str(text));
            self.report((stmt, None), diag);
        }
    }

    /// Keeps one error of this phase for each binding site, the first the walk
    /// finds.
    fn report(&mut self, site: Site, diag: Diagnostic) {
        if self.reported.insert(site) {
            self.out.diags.push(diag);
        }
    }

    /// The text of a name.
    fn text(&self, name: Symbol) -> String {
        self.session.interner.get(name).to_string()
    }

    /// A place in the file of this module.
    fn loc(&self, span: Span) -> Loc {
        Loc::new(self.me.file, span)
    }

    /// Where a name of this module is written.
    fn at(&self, name: Ident) -> Loc {
        self.loc(name.span)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_item_reference_is_eight_bytes() {
        assert_eq!(size_of::<ItemRef>(), 8);
    }
}
