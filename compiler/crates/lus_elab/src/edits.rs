//! The edits that fix an error of spelling (`lang.md` 8): the text that
//! takes the place of what the program wrote, so that `lus check --fix`
//! writes the one spelling. An error carries one only where the edit keeps
//! what the program means.
//!
//! Most edits stand where the error does. The ones of a call's binders stand
//! at the binder's declaration, which may be in another file: a call that
//! leaves out a binder with no `= _` gets the `= _` added there (`lang.md`
//! 2.3). A binder of a telescope is found in the source by the place of its
//! type.

use std::collections::BTreeMap;

use lus_core::term::Binder;
use lus_diag::diagnostic::Edit;
use lus_diag::span::{FileId, Loc, Span};
use lus_syntax::ast::{Arg, Expr};

use crate::ctx::Ctx;

/// Where a binder is declared in the source: `name: type = default`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Declared {
    /// The file it is declared in.
    pub file: FileId,
    /// Its name.
    pub name: Span,
    /// Its type, with the marks written on it.
    pub ty: Span,
    /// Its default, `_` included, when it has one.
    pub default: Option<Span>,
    /// True when the default is `_`.
    pub found: bool,
}

impl Declared {
    /// The edit that writes ` = _` after the type: the checker finds the
    /// binder at each call that leaves it out.
    pub fn add_found(&self) -> Edit {
        Edit {
            loc: Loc::new(self.file, Span::empty(self.ty.end)),
            replacement: " = _".to_string(),
        }
    }

    /// The edit that takes the default off, `= _` included: from the end of
    /// the type to the end of the default.
    pub fn without_default(&self) -> Option<Edit> {
        self.default.map(|default| Edit {
            loc: Loc::new(self.file, Span::new(self.ty.end, default.end)),
            replacement: String::new(),
        })
    }

    /// Where its name stands: what every call of the binder shares.
    pub fn name_loc(&self) -> Loc {
        Loc::new(self.file, self.name)
    }
}

/// A call through a binder declared `= _`, as `lus check --positional`
/// reads the calls of a run: a binder that every call writes is made
/// written, and the calls are written again to fit.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ImplicitCall {
    /// The name of the binder where it is declared.
    pub binder: Loc,
    /// The edit that takes `= _` off the declaration.
    pub declaration: Edit,
    /// The call, so that a call read twice counts once.
    pub call: Loc,
    /// Whether the call writes the binder.
    pub written: bool,
    /// The entries of the call written again as they are with the binder
    /// written: by position at an erased callee, among the named entries in
    /// the order of the declaration at a counted one. None where they stay.
    pub entries: Option<Edit>,
}

/// What the edits read again and again: the binders of each file by the
/// place of their types, and the calls of `= _` binders read so far.
#[derive(Default)]
pub struct Sites {
    /// For each file, the binders of its tree by the span of their type, in
    /// the order of the start of that span.
    by_file: BTreeMap<FileId, Vec<Declared>>,
    /// The calls through a binder declared `= _`, in the order they were read.
    pub(crate) calls: Vec<ImplicitCall>,
    /// The calls of this definition that wrote an entry leaving out gives as
    /// well. A call inside one of them was checked against what it writes,
    /// so it asks nothing of the kind until those entries are gone: the two
    /// answers could each rest on the entry the other leaves out.
    pub(crate) claimed: Vec<Loc>,
}

impl Sites {
    /// Whether a call at `loc` stands inside a call that wrote an entry
    /// leaving out gives as well.
    pub(crate) fn inside_a_claim(&self, loc: Loc) -> bool {
        self.claimed.iter().any(|around| {
            around.file == loc.file
                && around.span.start <= loc.span.start
                && loc.span.end <= around.span.end
        })
    }
}

/// The declaration of a binder of a telescope, read off the place of its
/// written type, which the binder keeps through every copy of its
/// telescope: the binder of the source whose type is the smallest that
/// holds that place. A binder the checker made has none.
///
/// # Cost
///
/// The first look at a file reads every binder of its tree, and sorts them;
/// each look then scans the binders whose type starts before the place.
pub fn declared<'r>(ctx: &mut Ctx<'_, 'r>, binder: &Binder) -> Option<Declared> {
    if binder.declared.is_checker() {
        return None;
    }
    let loc = ctx.loc(binder.declared);
    let found = declared_at(ctx, loc)?;
    // A binder the checker wrote from another stands at a place that is not
    // its own: the binder found there has another name.
    let name = ctx.text_of(binder.name);
    let source = ctx.session().sources.text(found.file);
    (source.get(found.name.range()) == Some(name.as_str())).then_some(found)
}

/// The declaration of a binder of the future of an async function, which
/// the checker writes from the function's own (`lang.md` 2.5): the binder
/// of that name in the definition of the async function, the item before
/// the future in its module.
///
/// # Cost
///
/// A look at two items and a scan of the function's binders.
pub fn declared_in_async<'r>(
    ctx: &mut Ctx<'_, 'r>,
    future: lus_core::ids::GlobalId,
    binder: &Binder,
) -> Option<Declared> {
    let item = ctx.item_of_global(future)?;
    let session = ctx.session();
    let items = session.items(item.module);
    let at = usize::try_from(item.index).ok()?;
    // The call names the future, or the async function itself.
    let this = items.get(at)?;
    let record = match session.interner.get(this.name.sym).ends_with("#future") {
        true => items.get(at.checked_sub(1)?)?,
        false => this,
    };
    let module = session.module(item.module)?;
    let ast = &module.ast;
    let lus_syntax::ast::Stmt::Def {
        value: Some(value), ..
    } = *ast.stmt(record.definition)
    else {
        return None;
    };
    let Expr::Async(inner) = *ast.expr(value) else {
        return None;
    };
    let Expr::Function(id) = *ast.expr(inner) else {
        return None;
    };
    let name = ctx.text_of(binder.name);
    let params = ast.function(id)?.params;
    let written = ast
        .binders(params)
        .iter()
        .find(|written| session.interner.get(written.name.sym) == name)?;
    Some(Declared {
        file: module.file,
        name: written.name.span,
        ty: ast.expr_span(written.ty),
        default: written.default.map(|default| ast.expr_span(default)),
        found: written
            .default
            .is_some_and(|default| matches!(ast.expr(default), Expr::Hole)),
    })
}

/// The binder of the source whose type is the smallest that holds `loc`.
fn declared_at<'r>(ctx: &mut Ctx<'_, 'r>, loc: Loc) -> Option<Declared> {
    let session = ctx.session();
    if !ctx.binder_sites().by_file.contains_key(&loc.file) {
        let module = session.module_of_file(loc.file)?;
        let ast = &session.module(module)?.ast;
        let mut found: Vec<Declared> = ast
            .every_binder()
            .iter()
            .map(|written| {
                let default = written.default.map(|default| ast.expr_span(default));
                Declared {
                    file: loc.file,
                    name: written.name.span,
                    ty: ast.expr_span(written.ty),
                    default,
                    found: written
                        .default
                        .is_some_and(|default| matches!(ast.expr(default), Expr::Hole)),
                }
            })
            // A bare entry of a result has its name for its type.
            .filter(|declared| {
                !declared.ty.is_empty()
                    && (declared.name.end <= declared.ty.start || declared.name == declared.ty)
            })
            .collect();
        found.sort_by_key(|declared| (declared.ty.start, declared.ty.end));
        ctx.binder_sites_mut().by_file.insert(loc.file, found);
    }
    let binders = ctx.binder_sites().by_file.get(&loc.file)?;
    let before = binders.partition_point(|declared| declared.ty.start <= loc.span.start);
    binders
        .get(..before)?
        .iter()
        .filter(|declared| loc.span.end <= declared.ty.end)
        .min_by_key(|declared| declared.ty.len())
        .copied()
}

/// The span of an entry of a call: from its name, or its value where it has
/// none, to the end of its value.
pub fn entry_span<'r>(ctx: &Ctx<'_, 'r>, arg: &Arg) -> Span {
    let value = ctx.expr_loc(arg.value).span;
    match arg.name {
        Some(name) => Span::new(name.span.start, value.end),
        None => value,
    }
}

/// Whether the entries of a call stand in the source as they are listed:
/// each after the one before, its name before its value. A call the
/// checker builds holds entries that stand elsewhere, and is not written
/// again.
pub fn written_in_order<'r>(ctx: &Ctx<'_, 'r>, args: &[Arg]) -> bool {
    let source = ctx
        .session()
        .sources
        .text(ctx.loc_of_span(Span::empty(0)).file);
    let mut from = 0u32;
    for arg in args {
        let value = ctx.expr_loc(arg.value).span;
        if value.is_empty() {
            return false;
        }
        let start = match arg.name {
            Some(name) if name.span.end > value.start => return false,
            // A node the checker made for the part of an async function
            // stands at the text of the whole function: its name is not
            // what the source holds there.
            Some(name) if source.get(name.span.range()) != Some(ctx.text(name.sym)) => {
                return false;
            }
            Some(name) => name.span.start,
            None => value.start,
        };
        if start < from {
            return false;
        }
        from = value.end;
    }
    true
}

/// Whether the value of an entry is written in the source as `text`.
pub fn value_is<'r>(ctx: &Ctx<'_, 'r>, arg: &Arg, text: &str) -> bool {
    value_text(ctx, arg).as_deref() == Some(text)
}

/// The edit that takes entry `at` out of the entries of a call, with the
/// comma on one side of it: the one before it, or the one after it when it
/// is the first.
pub fn without_entry<'r>(ctx: &Ctx<'_, 'r>, args: &[Arg], at: usize) -> Option<Edit> {
    if !written_in_order(ctx, args) {
        return None;
    }
    let this = entry_span(ctx, args.get(at)?);
    let span = match (
        at.checked_sub(1).and_then(|before| args.get(before)),
        args.get(at + 1),
    ) {
        (Some(before), _) => Span::new(entry_span(ctx, before).end, this.end),
        (None, Some(after)) => Span::new(this.start, entry_span(ctx, after).start),
        (None, None) => this,
    };
    Some(Edit {
        loc: ctx.loc_of_span(span),
        replacement: String::new(),
    })
}

/// The edit that writes the entries of a call again: the entry in place
/// `at` of the result is `texts[at]`, and what stood between two entries
/// stays between the two in those places. None where nothing changes.
pub fn entries_again<'r>(ctx: &Ctx<'_, 'r>, args: &[Arg], texts: &[String]) -> Option<Edit> {
    if args.is_empty() || args.len() != texts.len() || !written_in_order(ctx, args) {
        return None;
    }
    let source = ctx
        .session()
        .sources
        .text(ctx.loc_of_span(Span::empty(0)).file);
    let spans: Vec<Span> = args.iter().map(|arg| entry_span(ctx, arg)).collect();
    let first = spans.first()?.start;
    let last = spans.last()?.end;
    let mut out = String::new();
    for (at, text) in texts.iter().enumerate() {
        out.push_str(text);
        if let (Some(this), Some(next)) = (spans.get(at), spans.get(at + 1)) {
            out.push_str(source.get(this.end as usize..next.start as usize)?);
        }
    }
    let span = Span::new(first, last);
    if source.get(span.range()) == Some(out.as_str()) {
        return None;
    }
    Some(Edit {
        loc: ctx.loc_of_span(span),
        replacement: out,
    })
}

/// The text of an entry as the source writes it.
pub fn entry_text<'r>(ctx: &Ctx<'_, 'r>, arg: &Arg) -> Option<String> {
    let source = ctx
        .session()
        .sources
        .text(ctx.loc_of_span(Span::empty(0)).file);
    source.get(entry_span(ctx, arg).range()).map(str::to_string)
}

/// The text of the value of an entry as the source writes it.
pub fn value_text<'r>(ctx: &Ctx<'_, 'r>, arg: &Arg) -> Option<String> {
    let source = ctx
        .session()
        .sources
        .text(ctx.loc_of_span(Span::empty(0)).file);
    source
        .get(ctx.expr_loc(arg.value).span.range())
        .map(str::to_string)
}
