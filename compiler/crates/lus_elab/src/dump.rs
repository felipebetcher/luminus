//! What `lus dump core` writes (m2.md B12): each definition of a module as
//! `name : type` and `name = body`, with the implicit arguments shown.
//!
//! What `lus dump holes` writes (m2c.md C1): every hole of a module with its
//! goal and its hypotheses. It stays after M4: it is what the writer of a
//! proof wants to see.

use std::fmt::Write as _;

use lus_core::ids::{Lvl, TermId};
use lus_core::print::PrintOptions;
use lus_core::signature::GlobalKind;
use lus_core::zonk::zonk;

use lus_diag::source::SourceMap;
use lus_diag::span::FileId;

use crate::holes;
use crate::session::ModuleId;
use crate::top::Elaboration;

/// The definitions of one module, in source order. An `extern`, an `axiom`
/// and a definition that failed have no body and write their type alone, with
/// the word that declares them (m2.md B12).
pub fn print_module(run: &mut Elaboration, module: ModuleId) -> String {
    let wanted: Vec<(String, GlobalKind, TermId, Option<TermId>)> = run
        .definitions()
        .iter()
        .filter(|defined| defined.module == module)
        .filter_map(|defined| {
            let decl = run.ctx().cx().signature().global(defined.global)?;
            Some((
                run.ctx().text_of(defined.name),
                decl.kind,
                decl.ty,
                decl.body,
            ))
        })
        .collect();
    let mut out = String::new();
    for (name, kind, ty, body) in wanted {
        let ty = written(run, ty);
        let word = match kind {
            GlobalKind::Extern => "extern ",
            GlobalKind::Axiom => "axiom ",
            GlobalKind::Def => "",
        };
        let _ = writeln!(out, "{word}{name} : {ty}");
        if let Some(body) = body {
            let body = written(run, body);
            let _ = writeln!(out, "{name} = {body}");
        }
    }
    out
}

/// Every hole of one file, in the order they were found, each as three kinds
/// of line:
///
/// ```text
/// hole examples/vec.lus:75:26
///   goal Lt(nat(mid), length(items))
///   hypothesis nonempty: Lt(zero, length(items))
/// ```
///
/// A hole with no hypothesis writes none. The order is the order the checker
/// found the holes in, which is the order of the definitions and then of the
/// unknowns inside one, so the same source gives the same bytes.
pub fn print_holes(run: &mut Elaboration, file: FileId, sources: &SourceMap) -> String {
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
    }
    out
}

/// One closed term as the dump writes it: every solved unknown replaced, and
/// every implicit argument and every motive shown (m2.md A11). The motive is
/// the one thing a `match` cannot be read back from, so the dump carries it.
fn written(run: &mut Elaboration, term: TermId) -> String {
    let term = match zonk(run.ctx_mut().cx_mut(), Lvl(0), term) {
        Ok(term) => term,
        Err(_) => term,
    };
    run.ctx().print_with(
        term,
        &[],
        PrintOptions {
            implicits: true,
            motives: true,
        },
    )
}
