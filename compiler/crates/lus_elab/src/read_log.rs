//! What a run writes to the file `LUS_READS` names: for each top-level
//! statement, what its elaboration and the passes after it read of what
//! earlier statements made, and for each global, type former and
//! constructor of the run, and each table, a fingerprint of what it is.
//!
//! One JSON object per line. A fingerprint is a hash of the text the dump
//! writes, so it holds no id that depends on the order of the run and no
//! position. A run that names no file notes nothing.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::collections::hash_map::DefaultHasher;
use std::fmt::Write as _;
use std::hash::{Hash, Hasher};
use std::path::PathBuf;
use std::sync::OnceLock;
use std::time::Instant;

use lus_core::ids::{CtorId, GlobalId, Name, TypeConId};
use lus_core::library::{Found, Known};
use lus_core::read_set::{self, Read};
use lus_syntax::ast::StmtId;

use crate::items::ItemRef;
use crate::session::ModuleId;
use crate::top::Elaboration;

/// A statement whose reads are being noted.
pub(crate) struct Begun {
    item: ItemRef,
    text: u64,
    span: (u32, u32),
    globals: u32,
    type_cons: u32,
    ctors: u32,
    own: Option<GlobalId>,
    start: Instant,
    elaborated: u128,
    diagnostics: usize,
}

/// What one statement read, with what it made.
struct Record {
    item: ItemRef,
    text: u64,
    span: (u32, u32),
    globals: u32,
    type_cons: u32,
    ctors: u32,
    own: Option<GlobalId>,
    elaborated: u128,
    left: u128,
    reads: Vec<Read>,
    diagnostics: u64,
}

thread_local! {
    static RECORDS: RefCell<Vec<Record>> = const { RefCell::new(Vec::new()) };
}

/// The file `LUS_READS` names, read once.
fn file() -> Option<&'static PathBuf> {
    static FILE: OnceLock<Option<PathBuf>> = OnceLock::new();
    FILE.get_or_init(|| {
        std::env::var_os("LUS_READS")
            .filter(|path| !path.is_empty())
            .map(PathBuf::from)
    })
    .as_ref()
}

/// Forgets what an earlier run of the same session noted.
pub(crate) fn clear() {
    if file().is_some() {
        RECORDS.with(|records| records.borrow_mut().clear());
    }
}

/// Starts noting the reads of statement `stmt`, the definition of `item`.
pub(crate) fn begin(run: &Elaboration<'_, '_>, item: ItemRef, stmt: StmtId) -> Option<Begun> {
    file()?;
    let ctx = run.ctx();
    let session = ctx.session();
    let (text, span) = session
        .module(item.module)
        .zip(ctx.ast())
        .map(|(module, ast)| {
            let span = ast.stmt_span(stmt);
            let source = session.sources.text(module.file);
            let piece = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("");
            (hash_of(&piece), (span.start, span.end))
        })
        .unwrap_or((0, (0, 0)));
    let signature = ctx.cx().signature();
    let begun = Begun {
        item,
        text,
        span,
        globals: signature.global_count(),
        type_cons: signature.type_con_count(),
        ctors: signature.ctor_count(),
        own: ctx.global_of_item(item),
        start: Instant::now(),
        elaborated: 0,
        diagnostics: run.diagnostics().len(),
    };
    read_set::start();
    Some(begun)
}

/// Notes that the statement is elaborated, and the passes begin.
pub(crate) fn elaborated(begun: &mut Option<Begun>) {
    if let Some(begun) = begun {
        begun.elaborated = begun.start.elapsed().as_nanos();
    }
}

/// Ends the statement begun.
pub(crate) fn end(run: &Elaboration<'_, '_>, begun: Option<Begun>) {
    let Some(begun) = begun else {
        return;
    };
    let left = begun.start.elapsed().as_nanos() - begun.elaborated;
    let reads = read_set::finish();
    let said: Vec<(String, String)> = run
        .diagnostics()
        .get(begun.diagnostics..)
        .unwrap_or(&[])
        .iter()
        .map(|diagnostic| (diagnostic.code.to_string(), diagnostic.message.clone()))
        .collect();
    let diagnostics = hash_of(&said);
    RECORDS.with(|records| {
        records.borrow_mut().push(Record {
            item: begun.item,
            text: begun.text,
            span: begun.span,
            globals: begun.globals,
            type_cons: begun.type_cons,
            ctors: begun.ctors,
            own: begun.own,
            elaborated: begun.elaborated,
            left,
            reads,
            diagnostics,
        });
    });
}

fn hash_of(value: &impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The names that stay the same from one run to the next: a module by its
/// name, a global and a type former by their module and name, a
/// constructor by its type and name.
struct Names {
    modules: Vec<String>,
    globals: Vec<String>,
    type_cons: Vec<String>,
    ctors: Vec<String>,
}

fn module_name(run: &Elaboration<'_, '_>, module: ModuleId) -> String {
    run.ctx()
        .session()
        .module(module)
        .map(|found| found.name.clone())
        .unwrap_or_default()
}

fn names_of(run: &Elaboration<'_, '_>) -> Names {
    let ctx = run.ctx();
    let session = ctx.session();
    let signature = ctx.cx().signature();
    let modules = session
        .modules()
        .iter()
        .map(|module| module.name.clone())
        .collect();
    let mut module_of_global = Vec::new();
    let mut module_of_type = Vec::new();
    for declared in run.declared() {
        let name = module_name(run, declared.module);
        for at in declared.globals.0..declared.globals.1 {
            let at = at as usize;
            if module_of_global.len() <= at {
                module_of_global.resize(at + 1, String::new());
            }
            module_of_global[at].clone_from(&name);
        }
        for at in declared.type_cons.0..declared.type_cons.1 {
            let at = at as usize;
            if module_of_type.len() <= at {
                module_of_type.resize(at + 1, String::new());
            }
            module_of_type[at].clone_from(&name);
        }
    }
    let mut seen: BTreeMap<String, u32> = BTreeMap::new();
    let mut unique = |base: String| {
        let count = seen.entry(base.clone()).or_insert(0);
        *count += 1;
        if *count == 1 {
            base
        } else {
            format!("{base}#{count}")
        }
    };
    let globals = (0..signature.global_count())
        .map(|at| {
            let id = GlobalId::new(at);
            let name = signature
                .global(id)
                .map(|decl| ctx.text_of(decl.name))
                .unwrap_or_default();
            let module = module_of_global
                .get(at as usize)
                .cloned()
                .unwrap_or_default();
            unique(format!("{module}.{name}"))
        })
        .collect();
    let type_cons: Vec<String> = (0..signature.type_con_count())
        .map(|at| {
            let id = TypeConId::new(at);
            let name = signature
                .type_con(id)
                .map(|decl| ctx.text_of(decl.name))
                .unwrap_or_default();
            let module = module_of_type.get(at as usize).cloned().unwrap_or_default();
            unique(format!("type {module}.{name}"))
        })
        .collect();
    let ctors = (0..signature.ctor_count())
        .map(|at| {
            let id = CtorId::new(at);
            let (ty, name) = signature
                .ctor(id)
                .map(|decl| {
                    let ty = type_cons
                        .get(decl.type_con.index() as usize)
                        .cloned()
                        .unwrap_or_default();
                    (ty, ctx.text_of(decl.name))
                })
                .unwrap_or_default();
            unique(format!("{ty}.{name}"))
        })
        .collect();
    Names {
        modules,
        globals,
        type_cons,
        ctors,
    }
}

fn of(names: &[String], at: u32) -> &str {
    names.get(at as usize).map_or("?", String::as_str)
}

/// A telescope written binder by binder, each under the names of those
/// before it and of `outer`.
fn telescope(
    run: &mut Elaboration<'_, '_>,
    id: lus_core::ids::TelescopeId,
    outer: &mut Vec<Name>,
    out: &mut String,
) {
    let binders = run
        .ctx()
        .cx()
        .store()
        .telescope(id)
        .map(<[_]>::to_vec)
        .unwrap_or_default();
    for binder in binders {
        let ty = crate::dump::written_under(run, binder.ty, outer);
        let _ = write!(
            out,
            "({}:{} {:?} {} {});",
            run.ctx().text_of(binder.name),
            ty,
            binder.written,
            binder.implicit,
            binder.key
        );
        outer.push(binder.name);
    }
}

/// Writes what the run noted to the file `LUS_READS` names.
pub(crate) fn write(run: &mut Elaboration<'_, '_>) {
    let Some(path) = file() else {
        return;
    };
    let names = names_of(run);
    let mut out = String::new();
    let records = RECORDS.with(|records| std::mem::take(&mut *records.borrow_mut()));
    for record in &records {
        write_record(run, &names, record, &mut out);
    }
    write_globals(run, &names, &mut out);
    write_types(run, &names, &mut out);
    write_tables(run, &names, &mut out);
    write_holes(run, &mut out);
    if let Err(error) = std::fs::write(path, out) {
        eprintln!("lus: LUS_READS: {error}");
    }
}

fn write_record(run: &Elaboration<'_, '_>, names: &Names, record: &Record, out: &mut String) {
    let session = run.ctx().session();
    let item_name = session
        .items(record.item.module)
        .get(record.item.index as usize)
        .map(|item| session.interner.get(item.name.sym).to_string())
        .unwrap_or_default();
    let own = |id: GlobalId| id.index() >= record.globals || Some(id) == record.own;
    let mut reads = Vec::new();
    for read in &record.reads {
        let entry = match read {
            Read::Decl(id) if !own(*id) => {
                format!("[\"decl\",{}]", quoted(of(&names.globals, id.index())))
            }
            Read::DeclAt(id, file, line) if !own(*id) => format!(
                "[\"decl\",{},{}]",
                quoted(of(&names.globals, id.index())),
                quoted(&format!("{file}:{line}"))
            ),
            Read::Body(id) if !own(*id) => {
                format!("[\"body\",{}]", quoted(of(&names.globals, id.index())))
            }
            Read::HasBody(id, has) if !own(*id) => {
                format!("[\"has\",{},{has}]", quoted(of(&names.globals, id.index())))
            }
            Read::TypeCon(id) if id.index() < record.type_cons => {
                format!("[\"type\",{}]", quoted(of(&names.type_cons, id.index())))
            }
            Read::Ctor(id) if id.index() < record.ctors => {
                format!("[\"ctor\",{}]", quoted(of(&names.ctors, id.index())))
            }
            Read::Table(table) => format!("[\"table\",{}]", quoted(table)),
            Read::Derived(table, id) if !own(*id) => format!(
                "[\"derived\",{},{}]",
                quoted(table),
                quoted(of(&names.globals, id.index()))
            ),
            Read::Name {
                module,
                name,
                answer,
            } => {
                let answer = match answer {
                    None => "null".to_string(),
                    Some((target, u32::MAX)) => {
                        quoted(&format!("module {}", of(&names.modules, *target)))
                    }
                    Some((target, index)) => {
                        let target_id = ModuleId::new(*target);
                        let module = module_name(run, target_id);
                        let item = session
                            .items(target_id)
                            .get(*index as usize)
                            .map(|item| session.interner.get(item.name.sym).to_string())
                            .unwrap_or_default();
                        quoted(&format!("{module}.{item}"))
                    }
                };
                format!(
                    "[\"name\",{},{},{answer}]",
                    quoted(of(&names.modules, *module)),
                    quoted(name)
                )
            }
            _ => continue,
        };
        reads.push(entry);
    }
    reads.sort();
    reads.dedup();
    let _ = writeln!(
        out,
        "{{\"k\":\"item\",\"m\":{},\"i\":{},\"name\":{},\"text\":\"{:016x}\",\"span\":[{},{}],\"elab\":{},\"left\":{},\"made\":[{},{},{}],\"said\":\"{:016x}\",\"reads\":[{}]}}",
        quoted(&module_name(run, record.item.module)),
        record.item.index,
        quoted(&item_name),
        record.text,
        record.span.0,
        record.span.1,
        record.elaborated,
        record.left,
        record.globals,
        record.type_cons,
        record.ctors,
        record.diagnostics,
        reads.join(",")
    );
}

fn write_globals(run: &mut Elaboration<'_, '_>, names: &Names, out: &mut String) {
    let count = run.ctx().cx().signature().global_count();
    for at in 0..count {
        let id = GlobalId::new(at);
        let Some(decl) = run.ctx().cx().signature().global(id).copied() else {
            continue;
        };
        let ty = crate::dump::written_under(run, decl.ty, &[]);
        let body = decl
            .body
            .map(|body| crate::dump::written_under(run, body, &[]));
        let closed = {
            let (table, cx) = run.closed_with_cx();
            (table.may_not_end(cx, id).ok(), table.blocked(cx, id).ok())
        };
        let signature = run.ctx().cx().signature();
        let flags = format!(
            "{:?} {:?} {} {} {} {:?} {:?} {:?}",
            decl.kind,
            decl.unfold,
            signature.is_action(id),
            signature.is_ghost(id),
            signature.runs_in_checker(id),
            signature.variadic(id),
            signature.compile(id),
            signature
                .c_symbol(id)
                .map(|symbol| run.ctx().text_of(symbol)),
        );
        let _ = writeln!(
            out,
            "{{\"k\":\"global\",\"id\":{},\"at\":{at},\"ty\":\"{:016x}\",\"body\":{},\"flags\":\"{:016x}\",\"closed\":\"{:?}\"}}",
            quoted(of(&names.globals, at)),
            hash_of(&ty),
            body.map_or("null".to_string(), |body| format!(
                "\"{:016x}\"",
                hash_of(&body)
            )),
            hash_of(&flags),
            closed
        );
    }
}

fn write_types(run: &mut Elaboration<'_, '_>, names: &Names, out: &mut String) {
    let count = run.ctx().cx().signature().type_con_count();
    for at in 0..count {
        let Some(decl) = run
            .ctx()
            .cx()
            .signature()
            .type_con(TypeConId::new(at))
            .cloned()
        else {
            continue;
        };
        let mut text = String::new();
        let mut scope = Vec::new();
        telescope(run, decl.params, &mut scope, &mut text);
        text.push('|');
        let params = scope.clone();
        telescope(run, decl.indices, &mut scope, &mut text);
        let ctor_names: Vec<String> = decl
            .ctors
            .iter()
            .map(|ctor| of(&names.ctors, ctor.index()).to_string())
            .collect();
        let _ = write!(text, "|{:?} {:?} {:?}", decl.class, decl.tagged, ctor_names);
        let _ = writeln!(
            out,
            "{{\"k\":\"type\",\"id\":{},\"at\":{at},\"fp\":\"{:016x}\"}}",
            quoted(of(&names.type_cons, at)),
            hash_of(&text)
        );
        for ctor in &decl.ctors {
            let Some(made) = run.ctx().cx().signature().ctor(*ctor).copied() else {
                continue;
            };
            let mut text = String::new();
            let mut scope = params.clone();
            telescope(run, made.fields, &mut scope, &mut text);
            let indices: Vec<_> = run.ctx().cx().store().terms(made.result_indices).to_vec();
            for index in indices {
                let _ = write!(text, "|{}", crate::dump::written_under(run, index, &scope));
            }
            let _ = write!(text, "|{:?}", made.visible);
            let _ = writeln!(
                out,
                "{{\"k\":\"ctor\",\"id\":{},\"at\":{},\"fp\":\"{:016x}\"}}",
                quoted(of(&names.ctors, ctor.index())),
                ctor.index(),
                hash_of(&text)
            );
        }
    }
}

fn write_tables(run: &Elaboration<'_, '_>, names: &Names, out: &mut String) {
    let signature = run.ctx().cx().signature();
    let builtins = signature.builtins();
    let mut text = String::new();
    for known in Known::ALL {
        let found = match builtins.found(*known) {
            Some(Found::Global(id)) => of(&names.globals, id.index()).to_string(),
            Some(Found::Type(id)) => of(&names.type_cons, id.index()).to_string(),
            Some(Found::Ctor(id)) => of(&names.ctors, id.index()).to_string(),
            None => String::new(),
        };
        let _ = write!(text, "{}={found};", known.name());
    }
    let mut table = |name: &str, text: &str| {
        let _ = writeln!(
            out,
            "{{\"k\":\"table\",\"id\":{},\"fp\":\"{:016x}\"}}",
            quoted(name),
            hash_of(&text)
        );
    };
    table("builtins", &text);
    let statics: Vec<&str> = signature
        .statics()
        .map(|(id, _)| of(&names.globals, id.index()))
        .collect();
    table("statics", &format!("{statics:?}"));
    let devices: Vec<(&str, &str)> = signature
        .devices()
        .map(|(value, device)| {
            (
                of(&names.globals, value.index()),
                of(&names.globals, device.index()),
            )
        })
        .collect();
    table("devices", &format!("{devices:?}"));
    let actions: Vec<&str> = (0..signature.global_count())
        .filter(|at| signature.is_action(GlobalId::new(*at)))
        .map(|at| of(&names.globals, at))
        .collect();
    table("actions", &format!("{actions:?}"));
}

/// Each hole of the run, by its module and its place, with a hash of its goal
/// and its hypotheses as the dump writes them: the problem a decision is
/// asked, whatever its answer.
fn write_holes(run: &mut Elaboration<'_, '_>, out: &mut String) {
    let modules: Vec<(lus_diag::span::FileId, String)> = run
        .ctx()
        .session()
        .modules()
        .iter()
        .map(|module| (module.file, module.name.clone()))
        .collect();
    for hole in crate::holes::reported(run.ctx_mut()) {
        let module = modules
            .iter()
            .find(|(file, _)| *file == hole.loc.file)
            .map_or("", |(_, name)| name.as_str());
        let _ = writeln!(
            out,
            "{{\"k\":\"hole\",\"m\":{},\"pos\":{},\"key\":\"{:016x}\",\"decided\":{}}}",
            quoted(module),
            hole.loc.span.start,
            hash_of(&(&hole.goal, &hole.hypotheses)),
            hole.failed.is_none()
        );
    }
}
