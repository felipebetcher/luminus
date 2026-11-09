//! What `lus dump core` writes: each definition of a module as
//! `name : type` and `name = body`, with the implicit arguments shown. After
//! the type of a function comes `roles name(binder role, ...)`, and after the
//! definitions the same line for the fields of each constructor: how a call
//! writes each binder (`lang.md` 2.3).
//!
//! What `lus dump holes` writes: every hole of a module with its
//! goal and its hypotheses. It stays after elaboration: it is what the writer of a
//! proof wants to see.

use std::fmt::Write as _;

use lus_core::print::{InferredMarks, PrintOptions};
use lus_core::quote::printed_calls;
use lus_core::zonk::zonk;
use lus_term::check::CheckInfo;
use lus_term::ids::{FixId, GlobalId, LetId, Lvl, Mark, TermId};
use lus_term::signature::GlobalKind;
use lus_term::term::Term;

use lus_diag::source::SourceMap;
use lus_diag::span::FileId;

use crate::holes;
use crate::session::ModuleId;
use crate::top::Elaboration;

/// The definitions of one module, in source order. An `external`, an `axiom`
/// and a definition that failed have no body and write their type alone, with
/// the word that declares them.
pub fn print_module<'r>(run: &mut Elaboration<'_, 'r>, module: ModuleId) -> String {
    let wanted: Vec<(String, GlobalKind, GlobalId, TermId, Option<TermId>)> = run
        .definitions()
        .iter()
        .filter(|defined| defined.module == module)
        .filter_map(|defined| {
            let decl = run.ctx().cx().signature().global(defined.global)?;
            Some((
                run.ctx().text_of(defined.name),
                decl.kind,
                defined.global,
                decl.ty,
                decl.body(),
            ))
        })
        .collect();
    let mut out = String::new();
    for (name, kind, global, ty, body) in wanted {
        let decl_ty = ty;
        let ty = written(run, ty);
        // A cell of static memory is a name with no body, shown with what
        // it starts with (`lang.md` 2.2).
        let cell = run.ctx().cx().signature().static_cell(global).copied();
        let word = match kind {
            GlobalKind::Extern if cell.is_some() => "static ",
            GlobalKind::Extern => "external ",
            GlobalKind::Def => "",
        };
        let found = inferred(run, global);
        let _ = writeln!(out, "{word}{name}{found} : {ty}");
        let roles = crate::roles::type_roles(run.ctx(), &name, decl_ty);
        if !roles.is_empty() {
            let _ = write!(out, "roles {roles}");
        }
        if let Some(body) = body {
            let body = written(run, body);
            let _ = writeln!(out, "{name} = {body}");
        }
        if let Some(cell) = cell {
            let held = written(run, cell.ty);
            let value = written(run, cell.value);
            let _ = writeln!(out, "{name} = static({held}, {value})");
        }
    }
    for line in crate::roles::ctor_roles(run, module).lines() {
        let _ = writeln!(out, "roles {line}");
    }
    out
}

/// What the passes found out about one definition, written after its name:
/// whether it only works erased, and whether it may not end (`lang.md` 1.2
/// and 2.8). A definition no pass reached shows neither.
fn inferred<'r>(run: &Elaboration<'_, 'r>, global: GlobalId) -> String {
    let info = run.check_info();
    let at = global.index() as usize;
    let mut out = String::new();
    if info.erased.get(at) == Some(&lus_term::check::Kind::Erased) {
        out.push_str(" erased");
    }
    if info.may_not_end.get(at).copied().unwrap_or(false) {
        out.push_str(" may not end");
    }
    // The rows reached on two paths: how many copies of each body, and how
    // many names each binds. A copy that is no term of the body any more, or
    // no `Let` where the row binds names, is shown lost: the backend would
    // lower it in place.
    let joins = info.joins.get(at).map_or(&[][..], Vec::as_slice);
    if !joins.is_empty() {
        let ctx = run.ctx();
        let body = ctx
            .cx()
            .signature()
            .global(global)
            .and_then(|decl| decl.body());
        let terms = body.map_or_else(Vec::new, |body| terms_of(ctx, body));
        out.push_str(" joins");
        for join in joins {
            let lost = join.copies.iter().any(|copy| {
                let is_let = matches!(ctx.cx().store().term(*copy), Some(Term::Let(_)));
                !terms.contains(copy) || (join.params > 0 && !is_let)
            });
            let _ = write!(out, " {}x{}", join.copies.len(), join.params);
            if lost {
                out.push_str(" lost");
            }
        }
    }
    out
}

/// Every term of a body, each once.
fn terms_of<'r>(ctx: &crate::ctx::Ctx<'_, 'r>, root: TermId) -> Vec<TermId> {
    let mut seen = Vec::new();
    let mut todo = vec![root];
    while let Some(term) = todo.pop() {
        if seen.contains(&term) {
            continue;
        }
        seen.push(term);
        let store = ctx.cx().store();
        let Some(node) = store.term(term) else {
            continue;
        };
        if let Ok(children) = lus_term::children::children(store, ctx.cx().signature(), node) {
            todo.extend(children.iter().map(|child| child.term));
        }
    }
    seen
}

/// The marks of a run as the printer asks for them. A binding and the state
/// of a loop carry no mark in the source, so a dump shows the one that was
/// inferred (`lang.md` 1.2).
struct Marks<'a> {
    info: &'a CheckInfo,
}

impl InferredMarks for Marks<'_> {
    fn let_mark(&self, id: LetId) -> Option<Mark> {
        self.info.let_marks.get(id.index() as usize).copied()
    }

    fn loop_marks(&self, id: FixId) -> Option<&[Mark]> {
        // The pass leaves the row of a local function empty, and a loop
        // always has state, so an empty row is nothing inferred.
        let found = self.info.loop_marks.get(id.index() as usize)?;
        if found.is_empty() {
            return None;
        }
        Some(found)
    }
}

/// Every hole of one file, in the order they were found, each as four kinds
/// of line:
///
/// ```text
/// hole std/vec.lus:75:26
///   goal NaturalLess(natural(mid), length(items))
///   hypothesis nonempty: NaturalLess(zero, length(items))
///   decided
/// ```
///
/// The last line is `decided` when the checker decided the hole, and the one
/// line of the error when it did not. A hole with no hypothesis writes none.
/// The order is the order the checker found the holes in, which is the order
/// of the definitions and then of the unknowns inside one, so the same source
/// gives the same bytes.
pub fn print_holes<'r>(run: &mut Elaboration<'_, 'r>, file: FileId, sources: &SourceMap) -> String {
    let mut out = String::new();
    for hole in holes::reported(run.ctx_mut()) {
        if hole.loc.file != file {
            continue;
        }
        let at = sources.position(file, hole.loc.span.start);
        let path = sources.path(file);
        let _ = writeln!(out, "hole {path}:{}:{}", at.line, at.column);
        let _ = writeln!(out, "  goal {}", hole.goal);
        for hypothesis in &hole.hypotheses {
            let _ = writeln!(out, "  hypothesis {hypothesis}");
        }
        match &hole.failed {
            None => {
                let _ = writeln!(out, "  decided");
            }
            Some(error) => {
                let _ = writeln!(out, "  {}: {}", error.code, error.message);
            }
        }
    }
    out
}

/// One closed term as the dump writes it: every solved unknown replaced, and
/// every implicit argument and every motive shown. The motive is
/// the one thing a `match` cannot be read back from, so the dump carries it.
fn written<'r>(run: &mut Elaboration<'_, 'r>, term: TermId) -> String {
    // A call whose rule waited is written as what the rule gives, the number
    // the source reader expects; the stored term keeps the call.
    let (term, calls) = run.ctx_mut().cx_mut().printing(|cx| {
        let term = zonk(cx, Lvl(0), term).unwrap_or(term);
        (term, printed_calls(cx, Lvl(0), term).unwrap_or_default())
    });
    let marks = Marks {
        info: run.check_info(),
    };
    run.ctx()
        .print_with_marks(term, &[], PrintOptions::verbose(), &marks, &calls)
}
