//! What `lus dump core` writes (m2.md B12): each definition of a module as
//! `name : type` and `name = body`, with the implicit arguments shown.

use std::fmt::Write as _;

use lus_core::ids::{Lvl, TermId};
use lus_core::print::PrintOptions;
use lus_core::signature::GlobalKind;
use lus_core::zonk::zonk;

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
