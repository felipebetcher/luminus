//! Phases 4 and 5: the passes over the core, run over what the elaborator
//! built.
//!
//! The passes live in `lus_core` and answer with data. Only this file knows
//! spans and names, so it is where a `CheckError` becomes a `Diagnostic`.
//!
//! The work is done one module at a time, in the order the modules resolved
//! in, so that a definition is checked after everything it mentions. Inside a
//! module the definitions are grouped: a group is a cycle of forward
//! declarations, found as a strongly connected component of "the body of `a`
//! mentions `b`", and a definition that is in no cycle is a group of one. The
//! groups run callees first, which is the order the table of what may not end
//! needs (`lang.md` 2.8): a mention outside the group is read from the table
//! as it stands.
//!
//! Types are grouped apart. The body of the global a `type` defines is the
//! type former and nothing else, so the mentions between two types stand in
//! the fields of their constructors and not in those bodies. Positivity
//! reads the fields, so its groups are built from them (`lang.md` 2.4).
//!
//! A definition that failed in phase 2 has had its one error already
//! (`lang.md` section 8), so nothing here is reported for it.

use std::collections::{BTreeMap, BTreeSet};

use lus_core::check::action::fill_actions;
use lus_core::check::ends::fill_may_not_end;
use lus_core::check::typing::Locals;
use lus_core::check::{
    CheckCode, CheckError, Datum, contents, erased, nosize, positivity, recursion,
};
use lus_core::error::CoreError;
use lus_core::eval::Cx;
use lus_core::ids::{GlobalId, Lvl, Mark, Name, Origin, TelescopeId, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::print::PrintOptions;
use lus_core::store::TermStore;
use lus_core::term::{BranchData, Range, Term};
use lus_core::value::Value;
use lus_decide::cells::{ContentNames, Scope, full_cell};
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic, sort};
use lus_diag::span::Loc;

use crate::ctx::Ctx;
use crate::error::core_error;
use crate::items::ItemRef;
use crate::top::{Declared, Elaboration};

/// Runs every pass over the core on what the elaborator built, and gives the
/// errors in the order a run reports them. What the passes inferred stays in
/// the run, where the dump reads it.
pub fn run(run: &mut Elaboration) -> Vec<Diagnostic> {
    let declared: Vec<Declared> = run.declared().to_vec();
    let mut found: Vec<Found> = Vec::new();
    for module in &declared {
        types_of(run, module, &mut found);
        globals_of(run, module, &mut found);
    }
    run.ctx().free_work();
    reported(run, found)
}

/// One thing a pass refused, with the definition it belongs to and the place
/// it stands at.
struct Found {
    /// The definition, when there is one. One definition reports one error,
    /// so this is the key that picks it.
    item: Option<ItemRef>,
    /// Where it stands.
    at: Loc,
    /// What was refused.
    what: Refused,
}

/// What a pass gave back: an error of the program, or a fault of the compiler.
enum Refused {
    /// An error of `lang.md` section 8, phases 4 and 5.
    Check(CheckError),
    /// The core found its own data wrong while a pass read it. It is a defect
    /// of the compiler, reported at the definition and never a crash.
    Fault(CoreError),
}

/// Where one error of a pass stands and which definition it belongs to.
///
/// A pass that had no node to point at gives the origin of the checker, which
/// names no place and no definition: such an error stands at the definition
/// the group is about.
fn placed(ctx: &Ctx, origin: Origin, whose: Option<ItemRef>, at: Loc) -> (Option<ItemRef>, Loc) {
    if origin.is_checker() {
        return (whose, at);
    }
    let item = ctx
        .definition_of_origin(origin)
        .map(|found| found.item)
        .or(whose);
    (item, ctx.loc(origin))
}

// ---- the groups of one module ------------------------------------------------

/// Positivity over the type formers one module declared (`lang.md` 2.4).
///
/// The groups come callees first, so a former that another one mentions is
/// checked before it: the rule for a parameter of a former outside the group
/// reads what an earlier group settled.
fn types_of(run: &mut Elaboration, module: &Declared, found: &mut Vec<Found>) {
    let ids: Vec<TypeConId> = (module.type_cons.0..module.type_cons.1)
        .map(TypeConId::new)
        .collect();
    if ids.is_empty() {
        return;
    }
    let edges = type_edges(run.ctx(), &ids);
    for group in components(ids.len(), &edges) {
        let group: Vec<TypeConId> = group
            .iter()
            .filter_map(|at| ids.get(*at).copied())
            .collect();
        let at = type_loc(run.ctx(), group.first().copied());
        run.ctx().limit_work();
        let outcome = {
            let (ctx, info) = run.checking();
            positivity::check(ctx.cx(), &group, info)
        };
        match outcome {
            Ok(errors) => push(run, errors, None, at, found),
            Err(error) => found.push(Found {
                item: None,
                at,
                what: Refused::Fault(error),
            }),
        }
    }
}

/// Recursion, what may not end, and usage with erasure, over the globals one
/// module declared (`lang.md` 2.8, 1.1 and 1.2).
fn globals_of(run: &mut Elaboration, module: &Declared, found: &mut Vec<Found>) {
    let ids: Vec<GlobalId> = (module.globals.0..module.globals.1)
        .map(GlobalId::new)
        .collect();
    if ids.is_empty() {
        return;
    }
    let edges = global_edges(run.ctx(), &ids);
    for group in components(ids.len(), &edges) {
        let group: Vec<GlobalId> = group
            .iter()
            .filter_map(|at| ids.get(*at).copied())
            .collect();
        one_group(run, &group, found);
    }
}

/// The passes of one group, in the order they need each other: what a
/// recursive call is allowed to be, then the table of what may not end and
/// the table of actions, then the count of the uses, which reads both.
fn one_group(run: &mut Elaboration, group: &[GlobalId], found: &mut Vec<Found>) {
    let member = group.first().and_then(|id| run.ctx().item_of_global(*id));
    let at = item_loc(run.ctx(), member);
    // Each group is counted apart, as each definition was.
    run.ctx().limit_work();
    let recursive = {
        let (ctx, _) = run.checking();
        let (cx, levels) = ctx.core_mut();
        recursion::check_globals(cx, levels, group)
    };
    match recursive {
        Ok(errors) => push(run, errors, member, at, found),
        Err(error) => found.push(Found {
            item: member,
            at,
            what: Refused::Fault(error),
        }),
    }
    {
        let (ctx, info) = run.checking();
        let cx = ctx.cx();
        let filled = fill_may_not_end(cx.store(), cx.signature(), group, info);
        if let Err(error) = filled {
            found.push(Found {
                item: member,
                at,
                what: Refused::Fault(error),
            });
        }
    }
    // Which members of the group are actions (rule 6 of `lang.md` 1.3). A
    // cycle is asked as a whole: one member is an action by what another
    // runs.
    {
        let (ctx, info) = run.checking();
        if let Err(error) = fill_actions(ctx.cx_mut(), group, info) {
            found.push(Found {
                item: member,
                at,
                what: Refused::Fault(error),
            });
        }
    }
    // Whether a type holds nothing at runtime is the judgment of `lang.md`
    // 3.3, asked with no cycle of type formers assumed: the formers of the
    // run are all declared by now.
    let no_size =
        |cx: &mut Cx, levels: &mut LevelGraph, depth: Lvl, value: &Value, known: &[Value]| {
            nosize::no_size(cx, levels, depth, value, &[], known)
                .map(|answer| answer.reason().cloned())
        };
    let counted = {
        let (ctx, info) = run.checking();
        let (cx, levels) = ctx.core_mut();
        erased::check_group(cx, levels, info, group, &no_size)
    };
    match counted {
        Ok(errors) => {
            for (id, errors) in errors {
                let whose = run.ctx().item_of_global(id);
                let here = item_loc(run.ctx(), whose);
                push(run, errors, whose, here, found);
            }
        }
        Err(error) => found.push(Found {
            item: member,
            at,
            what: Refused::Fault(error),
        }),
    }
    // The content discipline reads which definitions run, which the count
    // decided (`lang.md` 2.10). Fullness is 3.2 with the steps of the
    // contents over the facts in scope.
    let full = |cx: &mut Cx, levels: &mut LevelGraph, locals: &mut Locals, content: &Value| {
        let Some(names) = ContentNames::from_builtins(cx.signature().builtins()) else {
            return Ok(false);
        };
        let facts = contents::hypotheses(cx, locals)?;
        let mut scope = Scope::new(cx, &names, levels, locals, &facts)?;
        Ok(full_cell(cx, &mut scope, content)?.is_some())
    };
    let filled = {
        let (ctx, info) = run.checking();
        let (cx, levels) = ctx.core_mut();
        contents::check_group(cx, levels, info, group, &full)
    };
    match filled {
        Ok(errors) => {
            for (id, errors) in errors {
                let whose = run.ctx().item_of_global(id);
                let here = item_loc(run.ctx(), whose);
                push(run, errors, whose, here, found);
            }
        }
        Err(error) => found.push(Found {
            item: member,
            at,
            what: Refused::Fault(error),
        }),
    }
}

/// Files the errors of one pass under the definitions they belong to.
/// `whose` and `at` are the definition of the group and its name, which an
/// error that points at no node of its own takes.
fn push(
    run: &Elaboration,
    errors: Vec<CheckError>,
    whose: Option<ItemRef>,
    at: Loc,
    found: &mut Vec<Found>,
) {
    for error in errors {
        let (item, here) = placed(run.ctx(), error.origin, whose, at);
        found.push(Found {
            item,
            at: here,
            what: Refused::Check(error),
        });
    }
}

/// Where a definition writes its name, which is where an error with no place
/// of its own points (`lang.md` section 8).
fn item_loc(ctx: &Ctx, item: Option<ItemRef>) -> Loc {
    let Some(item) = item else {
        return ctx.definition_loc();
    };
    let session = ctx.session();
    let span = session
        .items(item.module)
        .get(item.index as usize)
        .map(|found| found.name.span);
    let file = session.module(item.module).map(|found| found.file);
    match (file, span) {
        (Some(file), Some(span)) => Loc::new(file, span),
        _ => ctx.definition_loc(),
    }
}

/// Where an error of a group of type formers points when it has no place of
/// its own: the first field of the first of them, which is written inside the
/// `type` that declares it.
fn type_loc(ctx: &Ctx, id: Option<TypeConId>) -> Loc {
    let first = id
        .map(|id| field_types(ctx, id))
        .unwrap_or_default()
        .first()
        .copied();
    match first.and_then(|ty| ctx.cx().store().origin(ty)) {
        Some(origin) if !origin.is_checker() => ctx.loc(origin),
        _ => ctx.definition_loc(),
    }
}

// ---- what mentions what ------------------------------------------------------

/// For each global of the module, the globals of the module its body mentions.
fn global_edges(ctx: &Ctx, ids: &[GlobalId]) -> Vec<Vec<usize>> {
    let places: BTreeMap<u32, usize> = ids
        .iter()
        .enumerate()
        .map(|(at, id)| (id.index(), at))
        .collect();
    let store = ctx.cx().store();
    ids.iter()
        .map(|id| {
            let body = ctx.cx().signature().global(*id).and_then(|decl| decl.body);
            let mut out = BTreeSet::new();
            if let Some(body) = body {
                for term in nodes(store, body) {
                    if let Term::Global(other) = term
                        && let Some(at) = places.get(&other.index())
                    {
                        out.insert(*at);
                    }
                }
            }
            out.into_iter().collect()
        })
        .collect()
}

/// For each type former of the module, the type formers of the module that a
/// field of one of its constructors mentions.
///
/// A mention may stand behind a name: a forward declaration `Odd: Type;` is a
/// global with no body while the fields of the other type are elaborated, and
/// only later does that global become the type former. So the walk follows
/// the body of every global it meets.
fn type_edges(ctx: &Ctx, ids: &[TypeConId]) -> Vec<Vec<usize>> {
    let places: BTreeMap<u32, usize> = ids
        .iter()
        .enumerate()
        .map(|(at, id)| (id.index(), at))
        .collect();
    ids.iter()
        .map(|id| {
            let mut out = BTreeSet::new();
            for ty in field_types(ctx, *id) {
                for other in type_cons_in(ctx, ty) {
                    if let Some(at) = places.get(&other.index()) {
                        out.insert(*at);
                    }
                }
            }
            out.into_iter().collect()
        })
        .collect()
}

/// The declared type of every field of every constructor of a type former.
fn field_types(ctx: &Ctx, id: TypeConId) -> Vec<TermId> {
    let signature = ctx.cx().signature();
    let Some(decl) = signature.type_con(id) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for ctor in decl.ctors.clone() {
        let Some(ctor) = signature.ctor(ctor) else {
            continue;
        };
        let Some(fields) = ctx.cx().store().telescope(ctor.fields) else {
            continue;
        };
        out.extend(fields.iter().map(|binder| binder.ty));
    }
    out
}

/// Every type former a term mentions, through the body of any name it meets.
fn type_cons_in(ctx: &Ctx, term: TermId) -> BTreeSet<TypeConId> {
    let store = ctx.cx().store();
    let mut out = BTreeSet::new();
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut todo = vec![term];
    while let Some(root) = todo.pop() {
        for node in nodes(store, root) {
            match node {
                Term::TypeCon(id) => {
                    out.insert(id);
                }
                Term::Global(id) => {
                    if !seen.insert(id.index()) {
                        continue;
                    }
                    if let Some(body) = ctx.cx().signature().global(id).and_then(|decl| decl.body) {
                        todo.push(body);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

/// Every node of a term, each one once. A term is a graph: one subterm stands
/// under many parents, so the walk remembers what it has read.
fn nodes(store: &TermStore, root: TermId) -> Vec<Term> {
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut todo = vec![root];
    let mut out = Vec::new();
    while let Some(id) = todo.pop() {
        if !seen.insert(id.index()) {
            continue;
        }
        let Some(term) = store.term(id) else {
            continue;
        };
        children(store, &term, &mut todo);
        out.push(term);
    }
    out
}

/// The terms one node holds, in no particular order: the walk above only
/// gathers, and nothing here depends on the order.
fn children(store: &TermStore, term: &Term, todo: &mut Vec<TermId>) {
    let telescope = |id, todo: &mut Vec<TermId>| {
        if let Some(binders) = store.telescope(id) {
            todo.extend(binders.iter().map(|binder| binder.ty));
        }
    };
    let terms = |range: Range<TermId>, todo: &mut Vec<TermId>| {
        todo.extend_from_slice(store.terms(range));
    };
    match *term {
        Term::Form(id) => {
            if let Some(form) = store.form(id) {
                todo.extend(store.form_parts(form));
            }
        }
        // A memory term or a `const` binds nothing, so its parts are gathered
        // as they are.
        Term::Array(..)
        | Term::Ref(..)
        | Term::Mut(..)
        | Term::Lend(..)
        | Term::Read(_)
        | Term::Write(..)
        | Term::Val(_)
        | Term::Place(_)
        | Term::List(..)
        | Term::Repeat(..)
        | Term::Const(..) => {
            todo.extend(store.flat_parts(*term).unwrap_or_default());
        }
        Term::Var(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Integer(..)
        | Term::Str(_) => {}
        Term::Pi(id, body, _) | Term::Lam(id, body) => {
            telescope(id, todo);
            todo.push(body);
        }
        Term::App(fun, args) => {
            todo.push(fun);
            terms(args, todo);
        }
        Term::Let(id) => {
            if let Some(data) = store.let_data(id) {
                todo.extend([data.ty, data.value, data.body]);
            }
        }
        Term::TupleTy(id, _) => telescope(id, todo),
        Term::Tuple(ty, fields) => {
            todo.push(ty);
            terms(fields, todo);
        }
        Term::Proj(base, _, _) => todo.push(base),
        Term::Match(id) => {
            if let Some(data) = store.match_data(id) {
                todo.extend([data.scrutinee, data.motive]);
                for branch in store.branches(data.branches) {
                    telescope(branch.hypotheses, todo);
                    todo.push(branch.body);
                }
                todo.extend(data.default);
            }
        }
        Term::Fix(id) => {
            if let Some(data) = store.fix_data(id) {
                telescope(data.telescope, todo);
                todo.extend([data.result, data.body]);
            }
        }
        Term::Decided(id) => {
            if let Some(data) = store.decided(id) {
                todo.push(data.goal);
            }
        }
    }
}

// ---- the cycles --------------------------------------------------------------

/// The strongly connected components of a graph over `0..count`, callees
/// first: a component comes after every component it points into. The members
/// of a component come in the order of their numbers.
///
/// This is Tarjan's algorithm with a stack of its own, so a run of thousands
/// of definitions never goes deep on the machine stack.
fn components(count: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut state = Tarjan {
        index: vec![None; count],
        low: vec![0; count],
        on_stack: vec![false; count],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for start in 0..count {
        if state.index_of(start).is_some() {
            continue;
        }
        state.walk(start, edges);
    }
    state.out
}

/// What the walk above carries. Every read goes through a method that gives a
/// safe answer for a number the graph does not have.
struct Tarjan {
    index: Vec<Option<usize>>,
    low: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    next: usize,
    out: Vec<Vec<usize>>,
}

impl Tarjan {
    fn index_of(&self, node: usize) -> Option<usize> {
        self.index.get(node).copied().flatten()
    }

    fn low_of(&self, node: usize) -> usize {
        self.low.get(node).copied().unwrap_or(0)
    }

    fn lower(&mut self, node: usize, value: usize) {
        if let Some(found) = self.low.get_mut(node) {
            *found = (*found).min(value);
        }
    }

    fn open(&mut self, node: usize) {
        if let Some(found) = self.index.get_mut(node) {
            *found = Some(self.next);
        }
        if let Some(found) = self.low.get_mut(node) {
            *found = self.next;
        }
        self.next = self.next.saturating_add(1);
        self.stack.push(node);
        if let Some(found) = self.on_stack.get_mut(node) {
            *found = true;
        }
    }

    fn walk(&mut self, start: usize, edges: &[Vec<usize>]) {
        self.open(start);
        let mut work: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some((node, at)) = work.pop() {
            let neighbours = edges.get(node).map(Vec::as_slice).unwrap_or(&[]);
            if let Some(&to) = neighbours.get(at) {
                work.push((node, at.saturating_add(1)));
                match self.index_of(to) {
                    None => {
                        self.open(to);
                        work.push((to, 0));
                    }
                    Some(number) => {
                        if self.on_stack.get(to).copied().unwrap_or(false) {
                            self.lower(node, number);
                        }
                    }
                }
                continue;
            }
            if self.index_of(node) == Some(self.low_of(node)) {
                let mut group = Vec::new();
                while let Some(top) = self.stack.pop() {
                    if let Some(found) = self.on_stack.get_mut(top) {
                        *found = false;
                    }
                    group.push(top);
                    if top == node {
                        break;
                    }
                }
                group.sort_unstable();
                self.out.push(group);
            }
            let low = self.low_of(node);
            if let Some(&(parent, _)) = work.last() {
                self.lower(parent, low);
            }
        }
    }
}

// ---- from data to a diagnostic -----------------------------------------------

/// One error for each definition, the first in source order, as diagnostics in
/// the order a run reports them (`lang.md` section 8).
fn reported(run: &mut Elaboration, found: Vec<Found>) -> Vec<Diagnostic> {
    let mut kept: Vec<Found> = Vec::new();
    let mut first: BTreeMap<ItemRef, usize> = BTreeMap::new();
    for one in found {
        // A definition that already failed has had its one error.
        if one.item.is_some_and(|item| run.failed(item)) {
            continue;
        }
        let Some(item) = one.item else {
            kept.push(one);
            continue;
        };
        let key = order(&one);
        match first.get(&item).copied() {
            Some(at) => {
                let worse = kept.get(at).map(order).is_some_and(|there| key < there);
                if worse && let Some(slot) = kept.get_mut(at) {
                    *slot = one;
                }
            }
            None => {
                first.insert(item, kept.len());
                kept.push(one);
            }
        }
    }
    let mut diags: Vec<Diagnostic> = kept
        .into_iter()
        .map(|one| match one.what {
            Refused::Check(error) => diagnostic(run.ctx_mut(), &error, one.at),
            Refused::Fault(error) => core_error(&error, one.at),
        })
        .collect();
    sort(&mut diags, &run.ctx().session().file_order());
    diags
}

/// What puts two errors of one definition in source order: where they stand,
/// and then the code, so that the same source gives the same bytes.
fn order(one: &Found) -> (u32, u32, u16) {
    let code = match &one.what {
        Refused::Check(error) => error.code.number(),
        Refused::Fault(_) => codes::INTERNAL_ERROR.0,
    };
    (one.at.span.start, one.at.span.end, code)
}

/// One error of a pass as a reader sees it: its place, its message, what its
/// row of `lang.md` section 8 says it shows, and every other place it points
/// at.
fn diagnostic(ctx: &mut Ctx, error: &CheckError, loc: Loc) -> Diagnostic {
    let mut made = Diagnostic::new(code_of(error.code), loc, message(ctx, error));
    let names = names_around(ctx, error);
    for (key, datum) in &error.data {
        let text = match (key, datum) {
            (&"call" | &"occurrence", Datum::Term(term)) => {
                as_written(ctx, *term).unwrap_or_else(|| shown(ctx, datum, &names))
            }
            _ => shown(ctx, datum, &names),
        };
        made = made.with_data(key, Data::Str(text));
    }
    for (origin, what) in &error.related {
        // A related place with no node of its own points where the error does.
        let at = match origin.is_checker() {
            true => loc,
            false => ctx.loc(*origin),
        };
        made = made.with_note(at, (*what).to_string());
    }
    for note in &error.notes {
        made = made.with_note(loc, (*note).to_string());
    }
    made
}

/// A term as the source writes it, with every run of blanks read as one
/// space and no comment: a call or a name the elaborator made from the text
/// at its place. Nothing when the checker made it and it has no place.
///
/// A recursion the checker gave a fuel takes one argument more at each call,
/// and the fuel is no part of the program (`lang.md` 2.8 and 2.14): a call
/// printed from its term would show it, and the text never does.
fn as_written(ctx: &Ctx, term: TermId) -> Option<String> {
    let origin = ctx.cx().store().origin(term)?;
    if origin.is_checker() {
        return None;
    }
    let loc = ctx.loc(origin);
    let text = ctx.session().sources.text(loc.file);
    let slice = text.get(loc.span.start as usize..loc.span.end as usize)?;
    // A comment inside a call written on many lines is no part of it.
    let words: Vec<&str> = slice
        .lines()
        .flat_map(|line| line.split("//").next().unwrap_or("").split_whitespace())
        .collect();
    if words.is_empty() {
        return None;
    }
    Some(words.join(" "))
}

/// The code of `lus_diag` for a row of the table the passes use.
fn code_of(code: CheckCode) -> Code {
    match code {
        CheckCode::MarkMissing => codes::PREFIX_DOES_NOT_FIT,
        CheckCode::Usage => codes::USAGE_DOES_NOT_MATCH,
        CheckCode::ErasedDefinitionAtRuntime => codes::ERASED_DEFINITION_USED_AT_RUNTIME,
        CheckCode::RuntimeMatchOnErased => codes::RUNTIME_MATCH_ON_ERASED_VALUE,
        CheckCode::CapturesARuntimeVariable => codes::CAPTURES_A_RUNTIME_VARIABLE,
        CheckCode::CellNotFull => codes::CELL_NOT_FULL,
        CheckCode::CellCannotDie => codes::CELL_CANNOT_DIE,
        CheckCode::LendDoesNotMatch => codes::LEND_DOES_NOT_MATCH,
        CheckCode::ReaderWritten => codes::READER_WRITTEN_MOVED_OR_CONSUMED,
        CheckCode::WriterLeftEmpty => codes::MUT_LEAVES_WHAT_IT_DID_NOT_PROMISE,
        CheckCode::CellUsedWhileLent => codes::CELL_USED_WHILE_LENT,
        CheckCode::LeavesItsFrame => codes::LEAVES_ITS_FRAME,
        CheckCode::ActionNotInCode => codes::ACTION_WHERE_NOTHING_IS_COUNTED,
        CheckCode::MoreThanOneInstruction => {
            codes::MORE_THAN_ONE_INSTRUCTION_UNDER_AN_ATOMIC_INVARIANT
        }
        CheckCode::CapturesAFact => codes::CAPTURES_A_FACT_NOT_OBJECTIVE,
        CheckCode::NoPlace | CheckCode::ContentDiffers | CheckCode::AccessNotWhole => {
            unreachable!("the elaborator writes no built-in form of memory yet")
        }
        CheckCode::NotStructural => codes::RECURSION_NOT_STRUCTURAL,
        CheckCode::NotInTailPosition => codes::LOOP_NAME_NOT_IN_TAIL_POSITION,
        CheckCode::MayNotEndInErasedPosition => codes::MAY_NOT_END_IN_ERASED_POSITION,
        CheckCode::NotStrictlyPositive => codes::TYPE_NOT_STRICTLY_POSITIVE,
        CheckCode::HandlesAValueWithASize => codes::ZERO_FUNCTION_HANDLES_A_VALUE_WITH_A_SIZE,
        CheckCode::NotBuiltYet => codes::NOT_BUILT_YET,
    }
}

/// The one line an error says, after the title of its row. The title of
/// LUS4001 writes `name` for the path, so that error says which path it is
/// about and what did not fit. LUS6001 says which binder has a size and why.
/// LUS4021 says what is called, and LUS2018 of a pass which binder of a
/// `0 function` is used once. The other rows say the whole of it already, so
/// their data and their notes are all there is to add.
fn message(ctx: &Ctx, error: &CheckError) -> String {
    let value = |key: &str| {
        error
            .data
            .iter()
            .find(|(found, _)| *found == key)
            .map(|(_, datum)| shown_plainly(ctx, datum))
    };
    if error.code == CheckCode::HandlesAValueWithASize {
        let why = value("reason").unwrap_or_default();
        return match value("parameter") {
            Some(name) => format!("the parameter `{name}` has a size: {why}"),
            None => format!("the result has a size: {why}"),
        };
    }
    // The call is named by what it calls, and the note says where it stands
    // (rule 6 of `lang.md` 1.3).
    if error.code == CheckCode::ActionNotInCode {
        return match value("definition") {
            Some(name) => format!("a call of `{name}`, which is no term"),
            None => "a call through a function value that is not known".to_string(),
        };
    }
    // The fact is of the thread that holds it, and a function value is the
    // same for every thread (`lang.md` 2.5).
    if error.code == CheckCode::CapturesAFact {
        let name = value("variable").unwrap_or_default();
        let field = match value("field") {
            Some(path) => format!(", in the field `{path}`"),
            None => String::new(),
        };
        return match (value("objective").as_deref(), value("part")) {
            (Some("no"), Some(part)) => format!(
                "`{name}` is a fact of the thread that holds it: its type holds `{part}`{field}: the lambda takes it as a binder, and its caller gives it"
            ),
            (Some("no"), None) => format!(
                "`{name}` is a fact of the thread that holds it: the lambda takes it as a binder, and its caller gives it"
            ),
            (_, Some(part)) => format!(
                "nothing says that `{part}`{field}, in the type of `{name}`, is objective: the lambda takes `{name}` as a binder, or a fact `Objective` of that type is in scope"
            ),
            (_, None) => format!(
                "nothing says that the type of `{name}` is objective: the lambda takes it as a binder, or a fact `Objective` of its type is in scope"
            ),
        };
    }
    // The title says the rule, and the message what broke it (`lang.md`
    // 4.8).
    if error.code == CheckCode::MoreThanOneInstruction {
        return value("statement").unwrap_or_default();
    }
    if error.code == CheckCode::MarkMissing {
        return match (value("binder"), value("class")) {
            (Some(name), Some(class)) => {
                format!("`{name}` is of class `{class}` in a `0 function`")
            }
            _ => String::new(),
        };
    }
    if error.code != CheckCode::Usage {
        return String::new();
    }
    let Some(path) = value("path") else {
        return String::new();
    };
    // A token that no name reaches is written as the call that gave it. It
    // has no binder a reader could look at, so the message says what it is
    // and where it has to go (`lang.md` 2.7).
    let nameless = error.data.iter().any(|(key, datum)| {
        *key == "path" && matches!(datum, Datum::Path(name, _) if !is_written_name(ctx, *name))
    }) && error
        .data
        .iter()
        .any(|(key, datum)| *key == "mark" && matches!(datum, Datum::Mark(Mark::Tracked)));
    match (value("count"), value("mark")) {
        (Some(count), Some(_)) if nameless => format!(
            "`{path}` is a token that has no name, and it is used {count}: a token is used once, by a call that finds it or in the result of the function"
        ),
        (Some(count), Some(mark)) => {
            format!("`{path}` is used {count}, and its binder says `{mark}`")
        }
        _ => format!("`{path}`"),
    }
}

/// Whether a name is one a program writes: an identifier. A binding the
/// checker made is written as the text of what it holds, a call or a path,
/// which is none.
fn is_written_name(ctx: &Ctx, name: Name) -> bool {
    let text = ctx.text_of(name);
    text != "_"
        && !text.is_empty()
        && text
            .chars()
            .all(|found| found.is_alphanumeric() || found == '_')
}

/// One thing an error shows, as text. A term is written under the names of
/// the binders it stands under, so that a reader sees the names the source
/// wrote and not `#0`.
fn shown(ctx: &mut Ctx, datum: &Datum, names: &[Name]) -> String {
    match datum {
        Datum::Term(term) => ctx.print_with(*term, names, PrintOptions::default()),
        other => shown_plainly(ctx, other),
    }
}

/// The binders in scope where an error stands, outermost first.
///
/// A pass hands over a term of the middle of a definition, whose variables are
/// indices into that scope. Only the elaborator knows the names, so the walk
/// is here: it goes down the body of the definition the error belongs to,
/// carrying the names it opens, until it reaches a term that the error shows.
/// Nothing when the error shows no term, or when the term is not found, and
/// the term then prints its variables by number.
///
/// The term is looked for by the identity of its node, so a node that stands
/// in two places is met at the first of them in the order of the walk. The
/// names are the same either way in what an error shows: the terms one error
/// holds are nested in one another, so they stand under one scope.
fn names_around(ctx: &Ctx, error: &CheckError) -> Vec<Name> {
    let wanted: Vec<TermId> = error
        .data
        .iter()
        .filter_map(|(_, datum)| match datum {
            Datum::Term(term) => Some(*term),
            _ => None,
        })
        .collect();
    if wanted.is_empty() {
        return Vec::new();
    }
    // An error that stands at the name of a declaration has no node of its
    // own, and the places it points at say which definition it is about.
    let origins = std::iter::once(error.origin).chain(error.related.iter().map(|(at, _)| *at));
    let Some(global) = origins
        .filter_map(|origin| ctx.definition_of_origin(origin))
        .find_map(|found| found.global.or_else(|| ctx.global_of_item(found.item)))
    else {
        return Vec::new();
    };
    let Some(decl) = ctx.cx().signature().global(global).copied() else {
        return Vec::new();
    };
    // A term of the declared type stands under the binders before it, as a
    // parameter of an `axiom` does, and the type is walked for it the same
    // way as the body.
    for root in [decl.body, Some(decl.ty)].into_iter().flatten() {
        let mut scope = Vec::new();
        let mut found = Vec::new();
        if in_scope(ctx, root, &wanted, &mut scope, &mut found, 0) {
            return found;
        }
    }
    Vec::new()
}

/// Walks a term for one of `wanted`, carrying the names of the binders it
/// stands under. True once one is found, with `found` holding that scope.
fn in_scope(
    ctx: &Ctx,
    term: TermId,
    wanted: &[TermId],
    scope: &mut Vec<Name>,
    found: &mut Vec<Name>,
    depth: u32,
) -> bool {
    if depth >= lus_core::error::MAX_DEPTH {
        return false;
    }
    if wanted.contains(&term) {
        found.clone_from(scope);
        return true;
    }
    let next = depth.saturating_add(1);
    let store = ctx.cx().store();
    let Some(node) = store.term(term) else {
        return false;
    };
    let mut under = |scope: &mut Vec<Name>, parts: &[TermId], added: &[Name]| {
        let mark = scope.len();
        scope.extend_from_slice(added);
        let hit = parts
            .iter()
            .any(|part| in_scope(ctx, *part, wanted, scope, found, next));
        scope.truncate(mark);
        hit
    };
    match node {
        Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
            telescope_scope(ctx, telescope, Some(body), wanted, scope, found, next)
        }
        // The second part of a tuple type is the name it gives itself, not a
        // body: its binders are the whole of it (`lang.md` 2.13).
        Term::TupleTy(telescope, _) => {
            telescope_scope(ctx, telescope, None, wanted, scope, found, next)
        }
        Term::App(fun, args) => {
            let mut parts = vec![fun];
            parts.extend_from_slice(store.terms(args));
            under(scope, &parts, &[])
        }
        Term::Tuple(ty, fields) => {
            let mut parts = vec![ty];
            parts.extend_from_slice(store.terms(fields));
            under(scope, &parts, &[])
        }
        Term::Proj(base, _, _) => under(scope, &[base], &[]),
        Term::Let(id) => match store.let_data(id) {
            Some(data) => {
                under(scope, &[data.ty, data.value], &[])
                    || under(scope, &[data.body], &[data.name])
            }
            None => false,
        },
        Term::Match(id) => match_scope(ctx, id, wanted, scope, found, next),
        Term::Fix(id) => match store.fix_data(id) {
            Some(data) => {
                let names = binder_names(ctx, data.telescope);
                let mut inner = names.clone();
                // The body stands under the binders and then the name itself
                // (`lang.md` 2.5).
                inner.push(data.name);
                under(scope, &[data.result], &names) || under(scope, &[data.body], &inner)
            }
            None => false,
        },
        _ => false,
    }
}

/// The binders of a telescope and then what stands under them, which is what
/// a `Pi` and a `Lam` are. A tuple type has the binders and nothing else.
fn telescope_scope(
    ctx: &Ctx,
    telescope: TelescopeId,
    body: Option<TermId>,
    wanted: &[TermId],
    scope: &mut Vec<Name>,
    found: &mut Vec<Name>,
    depth: u32,
) -> bool {
    let mark = scope.len();
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .map(<[_]>::to_vec)
        .unwrap_or_default();
    let mut hit = false;
    for binder in &binders {
        hit = hit || in_scope(ctx, binder.ty, wanted, scope, found, depth);
        scope.push(binder.name);
    }
    if let Some(body) = body {
        hit = hit || in_scope(ctx, body, wanted, scope, found, depth);
    }
    scope.truncate(mark);
    hit
}

/// The parts of a `match`: the scrutinee and the motive, and each branch under
/// the fields it binds and then its hypotheses.
fn match_scope(
    ctx: &Ctx,
    id: lus_core::ids::MatchId,
    wanted: &[TermId],
    scope: &mut Vec<Name>,
    found: &mut Vec<Name>,
    depth: u32,
) -> bool {
    let Some(data) = ctx.cx().store().match_data(id) else {
        return false;
    };
    if in_scope(ctx, data.scrutinee, wanted, scope, found, depth) {
        return true;
    }
    let mark = scope.len();
    scope.push(data.motive_name);
    let mut hit = in_scope(ctx, data.motive, wanted, scope, found, depth);
    scope.truncate(mark);
    for branch in ctx.cx().store().branches(data.branches).to_vec() {
        if hit {
            break;
        }
        scope.extend(field_names(ctx, &branch));
        // The hypotheses stand under the fields, and the body under both
        // (`lang.md` 2.6).
        hit = telescope_scope(
            ctx,
            branch.hypotheses,
            Some(branch.body),
            wanted,
            scope,
            found,
            depth,
        );
        scope.truncate(mark);
    }
    // The catch-all stands under no binder (`lang.md` 2.6).
    match data.default {
        Some(body) if !hit => in_scope(ctx, body, wanted, scope, found, depth),
        _ => hit,
    }
}

/// The names of the binders of a telescope, in order.
fn binder_names(ctx: &Ctx, telescope: TelescopeId) -> Vec<Name> {
    ctx.cx()
        .store()
        .telescope(telescope)
        .map(|binders| binders.iter().map(|binder| binder.name).collect())
        .unwrap_or_default()
}

/// The names a branch binds: what its pattern wrote, and the declared name of
/// every field it left out (`lang.md` 2.6).
fn field_names(ctx: &Ctx, branch: &BranchData) -> Vec<Name> {
    let store = ctx.cx().store();
    let written = store.names(branch.names).to_vec();
    let Some(ctor) = branch.ctor else {
        return written;
    };
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return written;
    };
    let declared = binder_names(ctx, decl.fields);
    declared
        .iter()
        .enumerate()
        .map(|(at, name)| written.get(at).copied().unwrap_or(*name))
        .collect()
}

/// The same for everything but a term, which needs the printer.
fn shown_plainly(ctx: &Ctx, datum: &Datum) -> String {
    match datum {
        Datum::Text(words) => (*words).to_string(),
        Datum::Count(count) => count.to_string(),
        Datum::Mark(mark) => mark_text(*mark).to_string(),
        Datum::Name(name) => ctx.text_of(*name),
        Datum::Path(name, fields) => {
            let mut out = ctx.text_of(*name);
            for field in fields {
                out.push('.');
                out.push_str(&ctx.text_of(*field));
            }
            out
        }
        Datum::Global(id) => global_text(ctx, *id),
        Datum::TypeCon(id) => match ctx.cx().signature().type_con(*id) {
            Some(decl) => ctx.text_of(decl.name),
            None => String::new(),
        },
        Datum::Ctor(id) => match ctx.cx().signature().ctor(*id) {
            Some(decl) => ctx.text_of(decl.name),
            None => String::new(),
        },
        Datum::Term(_) => String::new(),
        Datum::Size(reason) => {
            crate::holes::why_it_has_a_size(ctx.cx(), &|name| ctx.text_of(name), reason)
        }
    }
}

/// A mark as an error writes it. The erased one is written `0`: the source
/// writes it by leaving it out (`lang.md` 1.1), and a message that said
/// nothing there would read as a mark that is missing.
fn mark_text(mark: Mark) -> &'static str {
    match mark {
        Mark::Erased => "0",
        Mark::One => "1",
        Mark::Many => "*",
        Mark::Tracked => "tracked",
    }
}

/// The name of a definition.
fn global_text(ctx: &Ctx, id: GlobalId) -> String {
    match ctx.cx().signature().global(id) {
        Some(decl) => ctx.text_of(decl.name),
        None => String::new(),
    }
}
