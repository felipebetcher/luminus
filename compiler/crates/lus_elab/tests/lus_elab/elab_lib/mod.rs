//! What every test file shares: text in, a run of phase 1 and
//! phase 2 over files in memory, and the text of `dump.rs` or the diagnostics
//! out.
//!
//! The library of a test is small and written by hand, in
//! `compiler/tests/lus_elab/lib/`: the root `std` of the `roots` there.
//! `type` is source syntax, so a test that needs `Natural` and its
//! constructors declares `Natural` with an `external` and [`with_nat`] puts
//! the inductive type behind that name.

#![allow(dead_code)]

use lus_core::zonk::{has_unsolved_meta, zonk};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::ctx::{CtorInfo, Ctx, TypeInfo};
use lus_elab::files::{Files, ReadError};
use lus_elab::items::ItemRef;
use lus_elab::session::Session;
use lus_elab::top::Elaboration;
use lus_elab::{ReportedHole, collect, dump, holes, load, passes, top};
use lus_syntax::intern::Symbol;
use lus_term::ids::{Lvl, Mark, Origin, TelescopeId, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::signature::{CtorDecl, GlobalDecl, GlobalKind, TypeConDecl};
use lus_term::term::{Binder, Range as CoreRange, SortClass, Term, Unfold, Written};
use lus_testkit::memory_files::{self, MemoryFiles as Map};
use std::path::{Path, PathBuf};

/// True when the unifier solves metavariables. It does;
/// the constant stays because the tests below it are the ones that need a
/// solution and are worth finding as a group.
pub const SOLVES: bool = true;

/// What one run left: the errors, what was not checked, and the dump of the
/// file that was given.
pub struct Out {
    /// The errors, in the order the run reports them.
    pub diagnostics: Vec<Diagnostic>,
    /// What the passes over the core report once the run has elaborated:
    /// usage, recursion and the rest (`lang.md` 1.1 and 2.8).
    pub passes: Vec<Diagnostic>,
    /// The definitions that were not checked, each with the reason.
    pub not_checked: Vec<(String, String)>,
    /// What `lus dump core` writes for `main.lus`.
    pub dump: String,
    /// How many `_` of the source the run met.
    pub holes: usize,
    /// Every proof hole the run left open, as a report writes it
    /// (the decided-proof rules in `lang.md` section 3).
    pub open_holes: Vec<ReportedHole>,
    /// The holes of `open_holes` that `main.lus` writes: the library the
    /// program is checked over has holes of its own.
    pub own_holes: Vec<ReportedHole>,
    /// How many universe levels and how many edges between them the run made.
    pub levels: (u32, u32),
    /// True when no type the run stored holds a metavariable, solved or not.
    pub types_are_clean: bool,
}

impl Out {
    /// The code of each error, in order.
    pub fn codes(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    }

    /// The code of each error of the passes over the core, in order.
    pub fn pass_codes(&self) -> Vec<String> {
        self.passes
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    }

    /// The message of each error, in order.
    pub fn messages(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| diag.message.clone())
            .collect()
    }

    /// The goal of each open hole, in the order they were found.
    pub fn goals(&self) -> Vec<String> {
        self.open_holes
            .iter()
            .map(|hole| hole.goal.clone())
            .collect()
    }

    /// The goal of each hole of `main.lus`, in the order they were found.
    pub fn own_goals(&self) -> Vec<String> {
        self.own_holes
            .iter()
            .map(|hole| hole.goal.clone())
            .collect()
    }

    /// The code each open hole would report, in the same order.
    pub fn hole_codes(&self) -> Vec<String> {
        self.open_holes
            .iter()
            .map(|hole| hole.kind.code().to_string())
            .collect()
    }

    /// The only error of the run. It panics when there is not exactly one.
    pub fn only(&self) -> &Diagnostic {
        assert_eq!(
            self.diagnostics.len(),
            1,
            "expected one error, found {:?}",
            self.codes()
        );
        &self.diagnostics[0]
    }

    /// One data field of the only error, as text.
    pub fn field(&self, key: &str) -> Vec<String> {
        field(self.only(), key)
    }
}

/// One data field of an error, as text, with its entries when it is a list.
pub fn field(diag: &Diagnostic, key: &str) -> Vec<String> {
    let Some((_, value)) = diag.data.iter().find(|(name, _)| *name == key) else {
        return Vec::new();
    };
    match value {
        Data::Str(text) => vec![text.clone()],
        Data::List(items) => items.iter().map(one_data).collect(),
        Data::Map(entries) => entries
            .iter()
            .map(|(name, value)| format!("{name}={}", one_data(value)))
            .collect(),
    }
}

fn one_data(value: &Data) -> String {
    match value {
        Data::Str(text) => text.clone(),
        other => format!("{other:?}"),
    }
}

/// The files of the library of a test, each under `lib/`: those of the root
/// `std` of the `roots` that `dir` reads, as [`lus_testkit::programs::roots`]
/// finds it.
pub fn library(dir: &Path) -> Vec<(String, String)> {
    lus_testkit::programs::root_files(dir, "std", "lib")
}

/// The library of `dir` and one file `main.lus` that holds `text`.
pub fn over(dir: &Path, text: &str) -> Vec<(String, String)> {
    lus_testkit::programs::over(dir, text)
}

/// The directory whose `roots` names the library a test gets when it asks
/// for none: `compiler/tests/lus_elab`.
fn default_dir() -> PathBuf {
    lus_testkit::programs::suite_dir("lus_elab", "lus_elab")
}

/// One file `main.lus` over the library of [`default_dir`], with `Natural`
/// behind its `external`.
pub fn main(text: &str) -> Out {
    files(&[("main.lus", text)])
}

/// The same, with files of the caller's own. `main.lus` is the input and the
/// file the dump is taken from; `lib/prelude.lus` and `lib/fixed_integers.lus` are
/// the two silent modules, which the caller may give again.
pub fn files<P: AsRef<str>, T: AsRef<str>>(files: &[(P, T)]) -> Out {
    run_files(files, true)
}

/// The same with nothing built by hand: the prelude the caller gives declares
/// `Natural` and `Unit` as the library does, with `type`.
pub fn as_written<P: AsRef<str>, T: AsRef<str>>(files: &[(P, T)]) -> Out {
    run_files(files, false)
}

/// The files of the library of [`default_dir`] in memory, and `files` over
/// them: a file of the caller's at the path of one of the library replaces
/// it.
fn memory<P: AsRef<str>, T: AsRef<str>>(files: &[(P, T)]) -> Map {
    let mut map = Map::new();
    for (path, text) in library(&default_dir()) {
        map.insert(&path, &text);
    }
    for (path, text) in files {
        map.insert(path.as_ref(), text.as_ref());
    }
    map
}

/// A run over files, with `Natural` and `Unit` put behind the prelude's names by
/// hand when `by_hand` is set.
fn run_files<P: AsRef<str>, T: AsRef<str>>(files: &[(P, T)], by_hand: bool) -> Out {
    let memory = Memory { map: memory(files) };
    let roots = vec![("std".to_string(), "lib".to_string())];
    let inputs = vec!["main.lus".to_string()];
    let mut session = load(&memory, &roots, &inputs);
    collect(&mut session);
    let phase_one: Vec<Diagnostic> = session.diagnostics().to_vec();
    assert!(
        phase_one.is_empty(),
        "phase 1 reported {:?}",
        phase_one
            .iter()
            .map(|diag| (diag.code.to_string(), diag.message.clone()))
            .collect::<Vec<(String, String)>>()
    );
    // The names of the constructors have to be in the interner before the
    // run: nothing of the source writes them until inductive declarations do.
    let zero = session.interner.intern("zero");
    let succ = session.interner.intern("successor");
    let unit = session.interner.intern("unit");
    let mut run = top::elaborate_with(&session, move |ctx| {
        ctx.report_holes();
        if by_hand {
            with_nat(ctx, zero, succ);
            with_unit(ctx, unit);
        }
    });
    let module = session.module_by_name("main");
    let dump = match module {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    let not_checked = run
        .not_checked()
        .iter()
        .map(|entry| (entry.name.clone(), entry.because.clone()))
        .collect();
    let open_holes = holes::reported(run.ctx_mut());
    let main_file = module.and_then(|module| session.module(module).map(|found| found.file));
    let own_holes = open_holes
        .iter()
        .filter(|hole| Some(hole.loc.file) == main_file)
        .cloned()
        .collect();
    let types_are_clean = types_are_clean(&mut run);
    let holes = run.ctx().hole_sites().len();
    let levels = (
        run.ctx().levels().level_count(),
        run.ctx().levels().edge_count(),
    );
    let diagnostics = run.diagnostics().to_vec();
    // The passes run last, as the command runs them: they read the core the
    // elaboration left and change nothing a dump above has already printed.
    let passes = passes::run(&mut run);
    Out {
        diagnostics,
        passes,
        not_checked,
        dump,
        holes,
        open_holes,
        own_holes,
        levels,
        types_are_clean,
    }
}

/// True when the type of every global the run stored holds no metavariable.
///
/// A solved one comes back as its solution, so zonking again gives the same
/// id; an open one is what `has_unsolved_meta` finds. A definition that failed
/// may leave an open one behind, and such a run is not asked this.
fn types_are_clean(run: &mut Elaboration) -> bool {
    let types: Vec<TermId> = run
        .definitions()
        .iter()
        .filter_map(|defined| {
            run.ctx()
                .cx()
                .signature()
                .global(defined.global)
                .map(|decl| decl.ty)
        })
        .collect();
    types.into_iter().all(|ty| {
        if has_unsolved_meta(run.ctx().cx(), ty).is_some() {
            return false;
        }
        zonk(run.ctx_mut().cx_mut(), Lvl(0), ty) == Ok(ty)
    })
}

/// A session over files in memory, for a test that drives the elaborator
/// itself. It is what [`files`] builds before it elaborates.
pub fn session<P: AsRef<str>, T: AsRef<str>>(files: &[(P, T)]) -> Session {
    let memory = Memory { map: memory(files) };
    let roots = vec![("std".to_string(), "lib".to_string())];
    let inputs = vec!["main.lus".to_string()];
    let mut session = load(&memory, &roots, &inputs);
    collect(&mut session);
    session
}

/// Puts an inductive `Natural` with `zero` and `successor` behind the `external Natural` of
/// the prelude, and makes it the builtin. It is what the library builds from
/// `type Natural { zero; successor(free predecessor: Natural); }`.
pub fn with_nat(ctx: &mut Ctx, zero: Symbol, succ: Symbol) {
    let Some(module) = ctx.session().module_by_name("std.prelude") else {
        return;
    };
    let Some(item) = item_named(ctx, "Natural") else {
        return;
    };
    let name = ctx.made_name("Natural");
    let level = ctx.fresh_level();
    let empty = ctx.cx_mut().store_mut().add_telescope(&[]);
    let type_con = ctx.cx_mut().signature_mut().add_type_con(TypeConDecl {
        tags: Vec::new(),
        name,
        own_params: empty,
        own_indices: empty,
        own_level: level,
        class: None,
        claim: false,
        ctors: Vec::new(),
        tagged: None,
    });
    let ctors = ["zero", "successor"].map(|text| {
        let name = ctx.made_name(text);
        let fields = nat_fields(ctx, text, type_con);
        ctx.cx_mut()
            .signature_mut()
            .add_ctor(CtorDecl {
                name,
                type_con,
                own_fields: fields,
                own_result_indices: CoreRange::empty(),
                number: 0,
                visible: lus_term::signature::Visible::Everywhere,
            })
            .ok()
    });
    let sort = ctx.add(Term::Sort(level, SortClass::Any), Origin::CHECKER);
    let body = ctx.add(Term::own_type_con(type_con), Origin::CHECKER);
    ctx.declare_global(
        Some(item),
        GlobalDecl::new(name, sort, Some(body), Unfold::Transparent, GlobalKind::Def),
    )
    .expect("the signature knows the global it made");
    let mut infos = Vec::new();
    for (sym, ctor) in [zero, succ].iter().zip(ctors.iter()) {
        if let Some(ctor) = ctor {
            infos.push(CtorInfo {
                sym: *sym,
                ctor: *ctor,
                is_pub: true,
            });
        }
    }
    ctx.declare_type(
        type_con,
        Some(item),
        TypeInfo {
            module,
            is_pub: true,
            ctors: infos,
        },
    );
    let builtins = ctx.cx_mut().signature_mut().builtins_mut();
    builtins.set(Known::PreludeNatural, Found::Type(type_con));
    for (known, ctor) in [Known::PreludeNaturalZero, Known::PreludeNaturalSuccessor]
        .into_iter()
        .zip(ctors)
    {
        match ctor {
            Some(ctor) => builtins.set(known, Found::Ctor(ctor)),
            None => builtins.clear(known),
        }
    }
}

/// Puts an inductive `Unit` with one constructor behind the `external Unit` of
/// the prelude, so that a test has two types with constructors.
pub fn with_unit(ctx: &mut Ctx, unit: Symbol) {
    let Some(module) = ctx.session().module_by_name("std.prelude") else {
        return;
    };
    let Some(item) = item_named(ctx, "Unit") else {
        return;
    };
    let name = ctx.made_name("Unit");
    let level = ctx.fresh_level();
    let empty = ctx.cx_mut().store_mut().add_telescope(&[]);
    let type_con = ctx.cx_mut().signature_mut().add_type_con(TypeConDecl {
        tags: Vec::new(),
        name,
        own_params: empty,
        own_indices: empty,
        own_level: level,
        class: None,
        claim: false,
        ctors: Vec::new(),
        tagged: None,
    });
    let ctor_name = ctx.made_name("unit");
    let ctor = ctx
        .cx_mut()
        .signature_mut()
        .add_ctor(CtorDecl {
            name: ctor_name,
            type_con,
            own_fields: empty,
            own_result_indices: CoreRange::empty(),
            number: 0,
            visible: lus_term::signature::Visible::Everywhere,
        })
        .ok();
    let sort = ctx.add(Term::Sort(level, SortClass::Any), Origin::CHECKER);
    let body = ctx.add(Term::own_type_con(type_con), Origin::CHECKER);
    ctx.declare_global(
        Some(item),
        GlobalDecl::new(name, sort, Some(body), Unfold::Transparent, GlobalKind::Def),
    )
    .expect("the signature knows the global it made");
    let ctors = match ctor {
        Some(ctor) => vec![CtorInfo {
            sym: unit,
            ctor,
            is_pub: true,
        }],
        None => Vec::new(),
    };
    ctx.declare_type(
        type_con,
        Some(item),
        TypeInfo {
            module,
            is_pub: true,
            ctors,
        },
    );
}

/// The fields of one constructor of `Natural`: none for `zero`, and one `Natural` for
/// `successor`.
fn nat_fields(ctx: &mut Ctx, text: &str, type_con: TypeConId) -> TelescopeId {
    if text == "zero" {
        return ctx.cx_mut().store_mut().add_telescope(&[]);
    }
    let name = ctx.made_name("predecessor");
    let ty = ctx.add(Term::own_type_con(type_con), Origin::CHECKER);
    ctx.cx_mut().store_mut().add_telescope(&[Binder::new(
        name,
        ty,
        Written::from_mark(Mark::Many),
        false,
    )])
}

/// The item of that name in the `prelude` of a test.
fn item_named(ctx: &Ctx, text: &str) -> Option<ItemRef> {
    let session = ctx.session();
    let module = session.module_by_name("std.prelude")?;
    let index = session
        .items(module)
        .iter()
        .position(|item| session.interner.get(item.name.sym) == text)?;
    Some(ItemRef {
        module,
        index: u32::try_from(index).ok()?,
    })
}

/// The files of a test, in memory.
struct Memory {
    map: Map,
}

impl Files for Memory {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match self.map.get(path) {
            Some(text) => Ok(text.to_string()),
            None => Err(ReadError::NotFound),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        self.map.get(path)?;
        Some(memory_files::plain(path))
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let dir = memory_files::plain(dir);
        let prefix = if dir.is_empty() {
            String::new()
        } else {
            format!("{dir}/")
        };
        // A map holds files only, so a directory is a path that files sit
        // below; a path that nothing sits below is no directory.
        let mut below_it = false;
        let mut found = Vec::new();
        for path in self.map.paths() {
            let Some(rest) = path.strip_prefix(prefix.as_str()) else {
                continue;
            };
            below_it = true;
            if rest.ends_with(".lus") {
                found.push(rest.to_string());
            }
        }
        if !below_it {
            return None;
        }
        found.sort();
        Some(found)
    }
}
