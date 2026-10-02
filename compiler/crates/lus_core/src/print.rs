//! The printer. It writes a term in the surface syntax as far as
//! the term has one. This is the text that errors and snapshots show.
//!
//! Three things the core has and the surface has not are written the way this
//! module documents, and nowhere else. An opaque `Fix` prints with
//! `unbounded` after its result type. A `Fix` that a `loop` made prints the
//! word `loop` in place of `function`. The hypotheses of a branch of a
//! `match` print after its pattern as `with (h: T, ...)`.
//!
//! A binder prints as the source writes it: `name: 0 T`, `name: 1 T`,
//! `name: const T`, `name: T = default` (`lang.md` 1.2 and 2.3).
//!
//! A call writes what its source writes (`lang.md` 2.3): a named argument as
//! `name = e`, or `name` when it is the variable of that name; an implicit
//! argument left out; a defaulted one left out when it is the default, and
//! every later one written by name once one is left out. A definition of
//! another module is written behind its module, `vec.Vec`, when the caller
//! hands over [`ModulePaths`] (`lang.md` 2.9).
//!
//! A fourth is written only when a caller hands over [`InferredMarks`]: the
//! marks a body carries no mark for, those of a binding and of the state of a
//! loop (`lang.md` 1.2). They are written where the source writes none, and
//! the erased one is written `0`, which the source never writes: a reader of
//! a dump wants to tell "inferred erased" from "nothing was inferred".

use std::fmt::Write as _;

use crate::error::MAX_DEPTH;
use crate::ids::{Class, CtorId, FixId, GlobalId, Ix, LetId, Mark, MatchId, MetaId, Name};
use crate::ids::{PlaceId, TelescopeId, TermId, TypeConId};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::Place as Path;
use crate::term::Unfold;
use crate::term::Written;
use crate::term::{
    Binder, BranchData, FixKind, Form, MatchData, PiClass, Range, Role, SOME_VALUE, Term,
};

/// What the printer shows beyond the plain surface form.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct PrintOptions {
    /// Show the arguments a caller leaves out: the implicit ones, and the
    /// parameters of a constructor's type. Off by default, as in the source.
    pub implicits: bool,
    /// Show the motive of a `match`, as `match e as x return T`. Off by
    /// default, because the surface only writes it when inference needs it.
    pub motives: bool,
    /// The metavariable that `?0` stands for: every other one is written with
    /// its number counted from this one. A definition counts its own
    /// unknowns from its first, so the number a reader sees does not move
    /// when something before it in the run changes. `None`, which is the
    /// default, writes the number the metavariable really has.
    pub meta_base: Option<u32>,
    /// Write what an error shows: a `match` in the grammar of `lang.md` 2.1,
    /// a branch as `.C(fields) { body }` with no hypothesis, and a call that
    /// would read as a call of no argument with the implicit arguments it
    /// leaves out written by name. Off by default, where a branch shows its
    /// hypotheses as `with (h: T, ...)`, which `lus dump core` wants.
    pub surface: bool,
}

impl PrintOptions {
    /// Shows everything the term holds. This is what a `cannot infer` error
    /// wants and what the snapshot tests pin.
    pub fn verbose() -> Self {
        PrintOptions {
            implicits: true,
            motives: true,
            ..PrintOptions::default()
        }
    }
}

/// What a pass inferred for the binders that carry no mark: the binding of a
/// `Let` and the state of a `loop` (`lang.md` 1.2). The printer asks for them
/// and holds no table of its own, because the core does not run the passes.
pub trait InferredMarks {
    /// The mark of a binding, or nothing when none was inferred.
    fn let_mark(&self, id: LetId) -> Option<Mark>;

    /// The marks of the state of a loop, or nothing when none were inferred.
    /// A local function has no state, so it has none.
    fn loop_marks(&self, id: FixId) -> Option<&[Mark]>;
}

/// What a caller that ran no pass knows: nothing.
struct NothingInferred;

/// The module a definition of another module is written behind (`lang.md`
/// 2.9). The core knows no module, so the caller says.
pub trait ModulePaths {
    /// The path written in front of a global, `vec` in `vec.push`, or
    /// nothing when the global is written bare.
    fn of_global(&self, id: GlobalId) -> Option<String>;

    /// The same for a type former, `vec` in `vec.Vec`.
    fn of_type_con(&self, id: TypeConId) -> Option<String>;
}

/// What a caller that knows no module says: every name is written bare.
struct NoModules;

impl ModulePaths for NoModules {
    fn of_global(&self, _id: GlobalId) -> Option<String> {
        None
    }

    fn of_type_con(&self, _id: TypeConId) -> Option<String> {
        None
    }
}

/// What a caller hands the printer beyond the term: the marks a pass
/// inferred, and the module each definition is written behind.
#[derive(Clone, Copy)]
pub struct Hooks<'a> {
    /// The marks of the binders the term carries no mark on.
    pub marks: &'a dyn InferredMarks,
    /// The module path of a definition of another module.
    pub modules: &'a dyn ModulePaths,
}

impl Hooks<'static> {
    /// No inferred mark, and every name bare.
    pub fn none() -> Self {
        Hooks {
            marks: &NothingInferred,
            modules: &NoModules,
        }
    }
}

impl InferredMarks for NothingInferred {
    fn let_mark(&self, _id: LetId) -> Option<Mark> {
        None
    }

    fn loop_marks(&self, _id: FixId) -> Option<&[Mark]> {
        None
    }
}

/// How an inferred mark is written. The erased one is written `0` here and
/// nowhere else: on a binder of a signature it is written by leaving it out
/// (`lang.md` 1.1), but a reader of a dump has to tell it from a mark that no
/// pass inferred.
fn inferred_text(mark: Mark) -> &'static str {
    match mark {
        Mark::Erased => "0",
        Mark::One => "1",
        Mark::Many => "*",
        Mark::Tracked => "tracked",
    }
}

/// How a written mark stands in front of a binder's type: `0 T`, `1 T`,
/// `tracked T`, or nothing (`lang.md` 1.2).
fn written_text(written: Written) -> &'static str {
    match written {
        Written::None => "",
        Written::Ghost => "0 ",
        Written::Once => "1 ",
        Written::Tracked => "tracked ",
    }
}

/// Writes `term` in the surface syntax. `names` gives the text of a `Name`:
/// the core never reads a name itself.
pub fn print_term(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    term: TermId,
) -> String {
    print_term_with(store, signature, names, term, PrintOptions::default())
}

/// Writes a closed `term`, showing as much of it as `options` asks for.
pub fn print_term_with(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    term: TermId,
    options: PrintOptions,
) -> String {
    print_open_term(store, signature, names, &[], term, options)
}

/// Writes a term that stands under `scope`, the names of the variables of its
/// context, outermost first. This is what an error of the elaborator needs:
/// the type it shows is open, and its free variables are the locals of the
/// place it was found.
///
/// A variable that points past `scope` is written `#i`, with the de Bruijn
/// index it carries. The core knows nothing else about it.
///
/// Among the entries of `scope` that share a name the innermost keeps the
/// plain name, and each outer one it hides takes `'1`, `'2`, counting
/// outward. The message is read next to the source, and at that place the
/// plain `world` means the innermost one, because a rebind hides the old:
/// `add(world'1, world)` is the old world and then the new one.
pub fn print_open_term(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    term: TermId,
    options: PrintOptions,
) -> String {
    print_open_term_with_marks(
        store,
        signature,
        names,
        scope,
        term,
        options,
        &NothingInferred,
    )
}

/// The same, showing what a pass inferred on the binders that carry no mark.
/// This is what `lus dump core` writes once the passes have run.
pub fn print_open_term_with_marks(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    term: TermId,
    options: PrintOptions,
    marks: &dyn InferredMarks,
) -> String {
    let hooks = Hooks {
        marks,
        modules: &NoModules,
    };
    print_open_term_hooked(store, signature, names, scope, term, options, hooks)
}

/// The same, with everything the caller hands over in `hooks`.
pub fn print_open_term_hooked(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    term: TermId,
    options: PrintOptions,
    hooks: Hooks<'_>,
) -> String {
    let mut printer = Printer::new(store, signature, names, options, hooks, scope);
    printer.term(term, Place::Top, 0);
    printer.out
}

/// The two sides of a mismatch, `left` and `right`, as an error writes them
/// (`lang.md` 2.3). Each is written as the source writes it. When the two
/// would read the same, the first argument where they differ that a call
/// leaves out is written by name on both sides, and nothing else:
/// `Vec(items, T = u64)` and `Vec(items, T = Str)`. When there is no such
/// argument, both are written with everything the terms hold.
pub fn print_open_pair(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    (left, right): (TermId, TermId),
    options: PrintOptions,
    hooks: Hooks<'_>,
) -> (String, String) {
    let side = |term: TermId, reveal: Vec<(TermId, usize)>, options: PrintOptions| {
        let mut printer = Printer::new(store, signature, names, options, hooks, scope);
        printer.reveal = reveal;
        printer.term(term, Place::Top, 0);
        printer.out
    };
    let found = (
        side(left, Vec::new(), options),
        side(right, Vec::new(), options),
    );
    if found.0 != found.1 || options.implicits {
        return found;
    }
    let mut walker = Printer::new(store, signature, names, options, hooks, scope);
    if let Some((at_left, at_right, position)) = walker.first_hidden_difference(left, right, 0) {
        let revealed = (
            side(left, vec![(at_left, position)], options),
            side(right, vec![(at_right, position)], options),
        );
        if revealed.0 != revealed.1 {
            return revealed;
        }
    }
    let whole = PrintOptions {
        implicits: true,
        motives: true,
        ..options
    };
    (
        side(left, Vec::new(), whole),
        side(right, Vec::new(), whole),
    )
}

/// Where a term stands, which decides whether it needs parentheses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// On its own, as an argument, or as a field: nothing needs parentheses.
    Top,
    /// In front of a call or of a `.field`, where a compound form would read
    /// as something else.
    Head,
}

/// How many renamings the printer follows from one name to what it renames.
const MAX_RENAMINGS: u32 = 64;

/// The name the checker gives a binder it makes, which prints as `_`. A
/// parameter of type `Place` under this name is the checker's, and one under
/// any other is the program's.
const NO_NAME: Name = Name(0);

/// What a term that is nested past `MAX_DEPTH` prints as.
const TOO_DEEP: &str = "...";

/// One binder in scope.
#[derive(Clone)]
struct Entry {
    /// What it is written as, once the shadowing rule has had its say.
    text: String,
    /// Its parameters, when it is known to be a function: a `Fix` calling
    /// itself, or a binder whose type is a function type. A call of it can
    /// then leave its implicit arguments out, as a call of a global does.
    telescope: Option<TelescopeId>,
}

impl Entry {
    /// A binder, with its parameters when it is known to be a function.
    fn plain(text: String, telescope: Option<TelescopeId>) -> Self {
        Entry { text, telescope }
    }
}

/// How a call writes one parameter (`lang.md` 2.3): its role, its name, and
/// its default when it has one.
#[derive(Clone, Copy)]
struct Slot {
    role: Role,
    name: Name,
    default: Option<TermId>,
    /// True for a parameter the checker made, which the source never writes:
    /// a twin, and a `Place` such as the allocation of a `Ptr` or the cell of
    /// a lend field.
    never: bool,
    /// True for a parameter that is a type: a some-type writes it, where it
    /// leaves any other implicit one to be found (`lang.md` 2.3).
    is_type: bool,
}

impl Slot {
    fn of(binder: &Binder) -> Slot {
        // A binder made with `Binder::new` takes its role from `implicit`,
        // so the two agree; the flag is read too so that an implicit binder
        // is left out whatever made it.
        let role = if binder.implicit && binder.role == Role::Positional {
            Role::Implicit
        } else {
            binder.role
        };
        Slot {
            role,
            name: binder.name,
            default: binder.default,
            never: false,
            is_type: false,
        }
    }

    /// A parameter of a constructor's own type, which a call never writes.
    fn hidden(binder: &Binder) -> Slot {
        Slot {
            role: Role::Implicit,
            name: binder.name,
            default: None,
            never: false,
            is_type: false,
        }
    }
}

/// How one argument of a call is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shown {
    /// Left out.
    Hidden,
    /// Written by its value, in its place.
    ByValue,
    /// Written `name = e`, or `name` when the value is the variable of that
    /// name, in its place: a named binder of a runtime callee.
    ByName(Name),
    /// Written `name = e` after the entries written in their place: an
    /// implicit or defaulted binder that is written, or one after a default
    /// left out (`lang.md` 2.3).
    After(Name),
}

struct Printer<'a> {
    store: &'a TermStore,
    signature: &'a Signature,
    names: &'a dyn Fn(Name) -> String,
    options: PrintOptions,
    /// What a pass inferred for the binders the term carries no mark on.
    marks: &'a dyn InferredMarks,
    /// The module path a definition of another module is written behind.
    modules: &'a dyn ModulePaths,
    /// The arguments to write by name although a call leaves them out: the
    /// call, and the place of the argument in it. A mismatch whose two sides
    /// would read the same shows the first one that differs.
    reveal: Vec<(TermId, usize)>,
    /// Each binder in scope, the outermost first. A de Bruijn index counts
    /// back from the end.
    scope: Vec<Entry>,
    out: String,
}

impl<'a> Printer<'a> {
    /// A printer whose scope is the context `scope`, outermost first.
    fn new(
        store: &'a TermStore,
        signature: &'a Signature,
        names: &'a dyn Fn(Name) -> String,
        options: PrintOptions,
        hooks: Hooks<'a>,
        scope: &[Name],
    ) -> Self {
        let mut printer = Printer {
            store,
            signature,
            names,
            options,
            marks: hooks.marks,
            modules: hooks.modules,
            reveal: Vec::new(),
            scope: Vec::new(),
            out: String::new(),
        };
        // The whole scope is known before the walk, so it is read from the
        // inside out and the name goes to the entry that the source would
        // reach. Inside the term the printer cannot do this: it writes a
        // binder before it meets what hides it, so there the inner one takes
        // the mark.
        let mut texts: Vec<String> = Vec::with_capacity(scope.len());
        for name in scope.iter().rev() {
            let text = free_text(&names(*name), &texts);
            texts.push(text);
        }
        texts.reverse();
        for text in texts {
            // A context variable is not a binder of the term, so nothing is
            // known about its parameters: a call of it shows every argument.
            printer.scope.push(Entry::plain(text, None));
        }
        printer
    }

    /// A printer with other options, another scope and nothing to reveal,
    /// for a text that is compared and never written.
    fn aside(&self, options: PrintOptions, scope: Vec<Entry>) -> Printer<'a> {
        Printer {
            store: self.store,
            signature: self.signature,
            names: self.names,
            options,
            marks: self.marks,
            modules: self.modules,
            reveal: Vec::new(),
            scope,
            out: String::new(),
        }
    }

    /// `id` written on its own under the current scope, without touching
    /// what is written so far.
    fn text_of(&mut self, id: TermId, depth: u32) -> String {
        let around = std::mem::take(&mut self.out);
        self.term(id, Place::Top, depth);
        std::mem::replace(&mut self.out, around)
    }

    // ---- terms -------------------------------------------------------------

    fn term(&mut self, id: TermId, place: Place, depth: u32) {
        if depth >= MAX_DEPTH {
            self.out.push_str(TOO_DEEP);
            return;
        }
        let Some(term) = self.store.term(id) else {
            let _ = write!(self.out, "<term #{}>", id.index());
            return;
        };
        let compound = matches!(
            term,
            Term::Pi(..)
                | Term::Lam(..)
                | Term::Let(..)
                | Term::TupleTy(..)
                | Term::Match(..)
                | Term::Fix(..)
        );
        let wrap = compound && place == Place::Head;
        if wrap {
            self.out.push('(');
        }
        self.node(id, term, depth);
        if wrap {
            self.out.push(')');
        }
    }

    fn node(&mut self, id: TermId, term: Term, depth: u32) {
        let next = depth.saturating_add(1);
        match term {
            Term::Var(ix) => self.variable(ix),
            Term::Global(id) => self.global_name(id),
            Term::TypeCon(id) => self.type_con_name(id),
            Term::Ctor(id) => self.ctor_name(id),
            Term::Meta(id) => {
                let _ = write!(self.out, "?{}", self.meta_number(id));
            }
            // Levels are inferred and never written in the source, so the
            // level itself is not shown.
            Term::Sort(_, class) => {
                let class = class.as_str();
                if !class.is_empty() {
                    let _ = write!(self.out, "{class} ");
                }
                self.out.push_str("Type");
            }
            Term::Pi(telescope, result, class) => {
                // A function type with a `mut` parameter runs because of that
                // parameter, which is written, so only `0` and `tracked` are
                // written here.
                let prefix = match class {
                    PiClass::Zero => "0 function ",
                    PiClass::Tracked => "tracked function ",
                    PiClass::Computed | PiClass::Runs => "function ",
                };
                let bound = self.telescope(telescope, prefix, next);
                self.out.push_str(" -> ");
                self.term(result, Place::Top, next);
                self.unbind(bound);
            }
            Term::Lam(telescope, body) => {
                let bound = self.telescope(telescope, "function ", next);
                self.out.push_str(" { ");
                self.term(body, Place::Top, next);
                self.out.push_str("; }");
                self.unbind(bound);
            }
            Term::App(fun, args) => self.call(id, fun, args, next),
            Term::Let(id) => self.binding(id, next),
            Term::TupleTy(telescope, class) => self.tuple_ty(telescope, class, next),
            Term::Tuple(ty, fields) => self.tuple(ty, fields, next),
            // A path goes through the value of a some-type without a step
            // (`lang.md` 2.3).
            Term::Proj(base, _, name)
                if !self.options.implicits && (self.names)(name) == SOME_VALUE =>
            {
                self.term(base, Place::Head, next);
            }
            Term::Proj(base, _, name) => {
                self.term(base, Place::Head, next);
                let field = (self.names)(name);
                let _ = write!(self.out, ".{field}");
            }
            Term::Match(id) => self.match_term(id, next),
            Term::Fix(id) => self.fix(id, next),
            // A concrete place is written as the path that names it.
            Term::Place(place) => self.place(place, next),
            Term::Nat(id) => match self.store.nat(id) {
                Some(value) => {
                    let _ = write!(self.out, "{value}");
                }
                None => {
                    let _ = write!(self.out, "<nat #{}>", id.index());
                }
            },
            Term::U64(value) => {
                let _ = write!(self.out, "{value}");
            }
            // A literal of another integer type is written as the source
            // writes it: the number, which its place gives the type of.
            Term::Integer(ty, bits) => {
                let _ = write!(self.out, "{}", ty.number_text(bits));
            }
            Term::Str(id) => match self.store.str_bytes(id) {
                Some(bytes) => self.out.push_str(&quoted(bytes)),
                None => {
                    let _ = write!(self.out, "<string #{}>", id.index());
                }
            },
            // A decided hole prints as the `_` the source wrote.
            Term::Decided(_) => self.out.push('_'),
            Term::Array(elem, len) => {
                self.out.push_str("Array(");
                self.term(elem, Place::Top, next);
                self.out.push_str(", ");
                self.term(len, Place::Top, next);
                self.out.push(')');
            }
            Term::Ref(ty, place) => self.lend_type("Ref", ty, place, next),
            Term::Mut(ty, place) => self.lend_type("Mut", ty, place, next),
            Term::Lend(kind, place) => {
                let _ = write!(self.out, "{} ", kind.as_str());
                self.place(place, next);
            }
            Term::Read(place) => self.place(place, next),
            Term::Write(place, value) => {
                self.place(place, next);
                self.out.push_str(" = ");
                self.term(value, Place::Top, next);
            }
            // The content of a cell is written as the source reaches it.
            Term::Val(pointer) => self.content(pointer, next),
            Term::List(_, items) => {
                self.out.push('[');
                for (at, item) in self.store.terms(items).to_vec().into_iter().enumerate() {
                    if at > 0 {
                        self.out.push_str(", ");
                    }
                    self.term(item, Place::Top, next);
                }
                self.out.push(']');
            }
            Term::Repeat(_, item, count) => {
                self.out.push('[');
                self.term(item, Place::Top, next);
                self.out.push_str("; ");
                self.term(count, Place::Top, next);
                self.out.push(']');
            }
            // What the source wrote, and not the value it computed.
            Term::Const(written, _) => {
                self.out.push_str("const ");
                self.term(written, Place::Head, next);
            }
            Term::Form(id) => match self.store.form(id) {
                Some(form) => self.form(form, next),
                None => {
                    let _ = write!(self.out, "<form #{}>", id.index());
                }
            },
        }
    }

    /// A built-in form of memory. A part, the address of a field and the
    /// bytes of a string are written as the source writes them. The others
    /// have no word in the source, since the checker writes them, and are
    /// shown as calls.
    fn form(&mut self, form: Form, depth: u32) {
        match form {
            Form::Part(numerator, denominator) => {
                let number = |id| self.store.nat(id).map(ToString::to_string);
                match (number(numerator), number(denominator)) {
                    (Some(numerator), Some(denominator)) if denominator == "1" => {
                        self.out.push_str(&numerator);
                    }
                    (Some(numerator), Some(denominator)) => {
                        let _ = write!(self.out, "{numerator}/{denominator}");
                    }
                    _ => self.out.push_str("<part>"),
                }
            }
            Form::Field(at, _, name) => {
                self.term(at, Place::Head, depth);
                let field = (self.names)(name);
                let _ = write!(self.out, ".{field}.ref");
            }
            Form::Bytes(id) => match self.store.str_bytes(id) {
                Some(bytes) => self.out.push_str(&quoted(bytes)),
                None => {
                    let _ = write!(self.out, "<string #{}>", id.index());
                }
            },
            Form::Frozen(id) => {
                let text = self.store.str_bytes(id).map(quoted).unwrap_or_default();
                let _ = write!(self.out, "Frozen({text})");
            }
            Form::Cell(part) => self.form_call("cell", &[part], depth),
            Form::Frame(part) => self.form_call("Frame", &[part], depth),
            Form::End(frame, access) => self.form_call("end", &[frame, access], depth),
            Form::Cut(part) => self.form_call("cut", &[part], depth),
            Form::Mend(content, parts) => {
                let mut all = vec![content];
                all.extend_from_slice(self.store.terms(parts));
                self.form_call("mend", &all, depth);
            }
        }
    }

    /// A form shown as a call of that word.
    fn form_call(&mut self, word: &str, parts: &[TermId], depth: u32) {
        self.out.push_str(word);
        self.out.push('(');
        for (at, part) in parts.iter().enumerate() {
            if at > 0 {
                self.out.push_str(", ");
            }
            self.term(*part, Place::Top, depth);
        }
        self.out.push(')');
    }

    /// A lend type: `Ref e` and `Mut e` with the place `e` it names, `Ref
    /// Const T` for static data, and `Ref T` where the place is a variable of
    /// type `Place`, which the source writes as the type of the content of
    /// any cell (`lang.md` 4.6).
    fn lend_type(&mut self, word: &str, ty: TermId, place: PlaceId, depth: u32) {
        self.out.push_str(word);
        self.out.push(' ');
        match self.store.place(place) {
            Some(Path::Static) => {
                self.out.push_str("Const ");
                self.term(ty, Place::Head, depth);
            }
            Some(Path::Abstract(_)) | None => self.term(ty, Place::Head, depth),
            Some(Path::Term(term)) => self.term(term, Place::Head, depth),
            Some(named) => self.path(named, depth),
        }
    }

    /// A place, as the source writes it: `p.deref` for the cell a pointer or
    /// a lend points to, and `p.f` and `p[i]` with the one `deref` a path on
    /// a pointer implies (`lang.md` 2.10).
    fn place(&mut self, id: PlaceId, depth: u32) {
        match self.store.place(id) {
            Some(place) => self.path(place, depth),
            None => {
                let _ = write!(self.out, "<place #{}>", id.index());
            }
        }
    }

    fn path(&mut self, place: Path, depth: u32) {
        if depth >= MAX_DEPTH {
            self.out.push_str(TOO_DEEP);
            return;
        }
        let next = depth.saturating_add(1);
        match place {
            Path::Cell(ix) | Path::Abstract(ix) => self.variable(ix),
            Path::Val(inner) => self.content(inner, next),
            // A place a term gives is that term: a `match` of places.
            Path::Term(term) => self.term(term, Place::Top, next),
            Path::Static => self.out.push_str("static"),
            Path::Proj(inner, _, name) => {
                self.implied(inner, next);
                let field = (self.names)(name);
                let _ = write!(self.out, ".{field}");
            }
            Path::Index(inner, index) => {
                self.implied(inner, next);
                self.out.push('[');
                self.term(index, Place::Top, next);
                self.out.push(']');
            }
        }
    }

    /// The cell the place holds a pointer or a lend to: `p.deref`. A lend is
    /// a cell like any other, so its variable is written whole
    /// (`lang.md` 2.10).
    fn content(&mut self, pointer: PlaceId, depth: u32) {
        self.place(pointer, depth);
        self.out.push_str(".deref");
    }

    /// True for a binder the checker made and the source never writes: a twin,
    /// which is named by its place, and a `Place` the checker added, which has
    /// no name. A `Place` the program wrote has one, and is shown.
    fn is_made_by_checker(&self, binder: &Binder) -> bool {
        binder.twin_of.is_some() || (binder.name == NO_NAME && self.is_place_type(binder.ty))
    }

    /// The base of a field or of an index: the pointer itself when the base
    /// is its content, since the source writes that `deref` once and implied.
    fn implied(&mut self, id: PlaceId, depth: u32) {
        match self.store.place(id) {
            Some(Path::Val(pointer)) => self.place(pointer, depth),
            _ => self.place(id, depth),
        }
    }

    /// A place written on its own under the current scope.
    fn path_text(&mut self, place: Path, depth: u32) -> String {
        let around = std::mem::take(&mut self.out);
        self.path(place, depth);
        std::mem::replace(&mut self.out, around)
    }

    /// True when `ty` is the prelude's `Place`.
    fn is_place_type(&self, ty: TermId) -> bool {
        let place = self.signature.builtins().place;
        place.is_some()
            && matches!(self.store.term(ty), Some(Term::Global(id)) if Some(id) == place)
    }

    /// What a coercion the checker inserted stands for: `v` for `.Init(v)` and
    /// `items` for `contents(items)`, which the source writes bare (`lang.md`
    /// 2.10). `None` for any other call, and when the options ask for every
    /// implicit argument: then the call is written whole.
    fn coerced(&self, fun: TermId, args: Range<TermId>) -> Option<TermId> {
        if self.options.implicits {
            return None;
        }
        let builtins = self.signature.builtins();
        let head = self.store.term(fun)?;
        let is_coercion = match head {
            Term::Ctor(id) => {
                builtins.init == Some(id)
                    && builtins.content.is_some()
                    && self.signature.ctor(id).map(|decl| decl.type_con) == builtins.content
            }
            Term::Global(id) => builtins.contents == Some(id),
            _ => false,
        };
        if !is_coercion {
            return None;
        }
        // Both take the parameter of `Content` or `List` first, then the one
        // value they wrap.
        match self.store.terms(args) {
            [_, inside] => Some(*inside),
            _ => None,
        }
    }

    /// A call, written as its source writes it (`lang.md` 2.3), or with every
    /// argument in its place when the options ask for the implicit ones.
    fn call(&mut self, id: TermId, fun: TermId, args: Range<TermId>, depth: u32) {
        self.call_leaving_out(id, fun, args, depth, 0);
    }

    /// A call whose arguments that are one of the `left` innermost variables
    /// are left out: the type of the value of a some-type, written as the
    /// source writes the some-type (`lang.md` 2.3). With `left` at zero it
    /// is any call.
    fn call_leaving_out(
        &mut self,
        id: TermId,
        fun: TermId,
        args: Range<TermId>,
        depth: u32,
        left: u32,
    ) {
        // A decided hole is applied to the context it stood in, which its
        // goal already holds, so it prints as the `_` the source wrote and
        // nothing else.
        if matches!(self.store.term(fun), Some(Term::Decided(_))) {
            self.out.push('_');
            return;
        }
        if let Some(inside) = self.coerced(fun, args) {
            self.term(inside, Place::Top, depth);
            return;
        }
        self.term(fun, Place::Head, depth);
        let args = self.store.terms(args).to_vec();
        let texts: Vec<String> = args.iter().map(|arg| self.text_of(*arg, depth)).collect();
        let mut shown = self.shown(id, fun, &texts);
        if left > 0 {
            self.leave_out(fun, &args, left, &mut shown);
        }
        // The entries written in their place come first, then the ones
        // written by name after them, each group in the order of the
        // declaration (`lang.md` 2.3).
        let in_place = |how: &Shown| matches!(how, Shown::ByValue | Shown::ByName(_));
        let after = |how: &Shown| matches!(how, Shown::After(_));
        let paired: Vec<(Shown, &String)> = shown.iter().copied().zip(&texts).collect();
        let written: Vec<(Shown, &String)> = paired
            .iter()
            .filter(|(how, _)| in_place(how))
            .chain(paired.iter().filter(|(how, _)| after(how)))
            .copied()
            .collect();
        // A constructor with nothing left to write is written bare, and so is
        // a type former with no parameters. A function with no explicit
        // parameters keeps its empty parentheses (`lang.md` 2.3).
        let bare = matches!(self.store.term(fun), Some(Term::Ctor(_) | Term::TypeCon(_)));
        if written.is_empty() && (bare || left > 0) {
            return;
        }
        self.out.push('(');
        for (position, (how, text)) in written.into_iter().enumerate() {
            if position > 0 {
                self.out.push_str(", ");
            }
            match how {
                Shown::ByName(name) => {
                    let name = (self.names)(name);
                    // The pun: a named argument that is the variable of its
                    // own name is written as that name alone.
                    if *text != name {
                        let _ = write!(self.out, "{name} = ");
                    }
                }
                // An implicit binder has no pun: `k = k` is how it takes the
                // variable of its own name.
                Shown::After(name) => {
                    let _ = write!(self.out, "{} = ", (self.names)(name));
                }
                Shown::ByValue | Shown::Hidden => {}
            }
            self.out.push_str(text);
        }
        self.out.push(')');
    }

    /// How a some-type writes the arguments of the type of its value: a
    /// parameter left out is not written, a parameter that is a type is
    /// written by name, and so is every one after a parameter left out.
    fn leave_out(&self, fun: TermId, args: &[TermId], left: u32, shown: &mut [Shown]) {
        let slots = self.slots(fun);
        let mut after = false;
        for (position, how) in shown.iter_mut().enumerate() {
            let Some(slot) = slots.get(position) else {
                continue;
            };
            let is_left = matches!(
                args.get(position).and_then(|arg| self.store.term(*arg)),
                Some(Term::Var(ix)) if ix.0 < left
            );
            let a_type = *how == Shown::Hidden && slot.is_type && !slot.never;
            let later = *how == Shown::ByValue && after;
            if is_left {
                *how = Shown::Hidden;
                after = true;
            } else if a_type || later {
                *how = Shown::After(slot.name);
            }
        }
    }

    /// How each argument of the call `id` of `fun` is written, given the text
    /// of each argument.
    fn shown(&self, id: TermId, fun: TermId, texts: &[String]) -> Vec<Shown> {
        let slots = self.slots(fun);
        if self.options.implicits {
            // A place is never written, not even with the implicit arguments.
            return (0..texts.len())
                .map(|position| match slots.get(position) {
                    Some(slot) if slot.never => Shown::Hidden,
                    _ => Shown::ByValue,
                })
                .collect();
        }
        // A runtime callee names its runtime binders, and an entry written
        // after them is written by name too (`lang.md` 2.3).
        let runtime = slots.iter().any(|slot| slot.role == Role::Named);
        // Once a defaulted binder is left out, every later one is written by
        // name.
        let mut left_out = false;
        let mut shown = Vec::with_capacity(texts.len());
        for (position, text) in texts.iter().enumerate() {
            let revealed = self.reveal.contains(&(id, position));
            let Some(slot) = slots.get(position) else {
                shown.push(Shown::ByValue);
                continue;
            };
            if slot.never {
                shown.push(Shown::Hidden);
                continue;
            }
            let how = match slot.role {
                Role::Named => Shown::ByName(slot.name),
                Role::Positional if left_out => Shown::After(slot.name),
                Role::Positional => Shown::ByValue,
                Role::Implicit if revealed => Shown::After(slot.name),
                Role::Implicit => Shown::Hidden,
                // A token is shown by its name: which one a call uses is
                // what a reader of the call looks for.
                Role::Found => Shown::After(slot.name),
                Role::Defaulted => {
                    let earlier = texts.get(..position).unwrap_or(&[]);
                    if !revealed && self.is_default(slot, earlier, text) {
                        left_out = true;
                        Shown::Hidden
                    } else if left_out || runtime || revealed {
                        Shown::After(slot.name)
                    } else {
                        Shown::ByValue
                    }
                }
            };
            shown.push(how);
        }
        if self.options.surface {
            self.write_left_out(fun, &slots, &mut shown);
        }
        shown
    }

    /// In an error, a call of a function whose every argument is an implicit
    /// one left out writes them by name: `decide_le(a = a, b = b)` and not
    /// `decide_le()`, which says nothing of what it was called on. A
    /// constructor or a type former written bare is left as it is.
    fn write_left_out(&self, fun: TermId, slots: &[Slot], shown: &mut [Shown]) {
        if matches!(self.store.term(fun), Some(Term::Ctor(_) | Term::TypeCon(_))) {
            return;
        }
        let implicit = |position: usize| {
            slots
                .get(position)
                .is_some_and(|slot| slot.role == Role::Implicit)
        };
        let all_left_out = !shown.is_empty()
            && shown
                .iter()
                .enumerate()
                .all(|(position, how)| *how == Shown::Hidden && implicit(position));
        if !all_left_out {
            return;
        }
        for (how, slot) in shown.iter_mut().zip(slots) {
            *how = Shown::After(slot.name);
        }
    }

    /// True when `text`, the argument of `slot`, is what its default gives
    /// under the arguments before it, whose texts are `earlier`. A default
    /// stands under the binders before its own and nothing else, so it is
    /// written with those names standing for the arguments given to them.
    fn is_default(&self, slot: &Slot, earlier: &[String], text: &str) -> bool {
        let Some(default) = slot.default else {
            return false;
        };
        let scope = earlier
            .iter()
            .map(|text| Entry::plain(text.clone(), None))
            .collect();
        let mut aside = self.aside(self.options, scope);
        aside.term(default, Place::Top, 0);
        aside.out == text
    }

    /// For each argument of a call of `fun`, how a call writes it. A callee
    /// the core cannot read has no slots, and every argument is written by
    /// value.
    fn slots(&self, fun: TermId) -> Vec<Slot> {
        let of_telescope = |telescope: TelescopeId| -> Vec<Slot> {
            self.store
                .telescope(telescope)
                .unwrap_or(&[])
                .iter()
                .map(|binder| Slot {
                    never: self.is_made_by_checker(binder),
                    is_type: matches!(self.store.term(binder.ty), Some(Term::Sort(..))),
                    ..Slot::of(binder)
                })
                .collect()
        };
        match self.store.term(fun) {
            // A renaming takes the parameters of what it renames.
            Some(Term::Global(id)) if self.alias_target(id).is_some() => self
                .alias_target(id)
                .map(|target| self.slots(target))
                .unwrap_or_default(),
            // A global's parameters are the binders of its type, when that
            // type is a function type.
            Some(Term::Global(id)) => {
                let Some(decl) = self.signature.global(id) else {
                    return Vec::new();
                };
                match self.store.term(decl.ty) {
                    Some(Term::Pi(telescope, ..)) => of_telescope(telescope),
                    _ => Vec::new(),
                }
            }
            // A type former takes its parameters, then its indices, as an
            // erased callee (`lang.md` 2.3).
            Some(Term::TypeCon(id)) => {
                let Some(decl) = self.signature.type_con(id) else {
                    return Vec::new();
                };
                let mut slots = of_telescope(decl.params);
                slots.extend(of_telescope(decl.indices));
                slots
            }
            // A constructor takes the parameters of its type first, and those
            // are never written (`lang.md` 2.3), then its fields.
            Some(Term::Ctor(id)) => {
                let Some(decl) = self.signature.ctor(id) else {
                    return Vec::new();
                };
                let mut slots: Vec<Slot> = self
                    .signature
                    .type_con(decl.type_con)
                    .and_then(|owner| self.store.telescope(owner.params))
                    .unwrap_or(&[])
                    .iter()
                    .map(Slot::hidden)
                    .collect();
                slots.extend(of_telescope(decl.fields));
                slots
            }
            // A local function: a `Fix` calling itself, or a binder whose type
            // is a function type. The scope remembers its parameters.
            Some(Term::Var(ix)) => {
                let telescope = (ix.0 as usize)
                    .checked_add(1)
                    .and_then(|back| self.scope.len().checked_sub(back))
                    .and_then(|position| self.scope.get(position))
                    .and_then(|entry| entry.telescope);
                match telescope {
                    Some(telescope) => of_telescope(telescope),
                    None => Vec::new(),
                }
            }
            // Anything else has a type the core cannot read from here.
            _ => Vec::new(),
        }
    }

    /// The first argument, walking the two terms side by side, where they
    /// differ and that a call leaves out on either side: the call on the
    /// left, the call on the right, and the place of the argument. The walk
    /// goes through calls only, so both sides stand under the same scope.
    fn first_hidden_difference(
        &mut self,
        left: TermId,
        right: TermId,
        depth: u32,
    ) -> Option<(TermId, TermId, usize)> {
        if depth >= MAX_DEPTH {
            return None;
        }
        let (Some(Term::App(left_fun, left_args)), Some(Term::App(right_fun, right_args))) =
            (self.store.term(left), self.store.term(right))
        else {
            return None;
        };
        let whole = PrintOptions {
            implicits: true,
            motives: true,
            ..self.options
        };
        let mut aside = self.aside(whole, self.scope.clone());
        if aside.text_of(left_fun, depth) != aside.text_of(right_fun, depth) {
            return None;
        }
        let left_args = self.store.terms(left_args).to_vec();
        let right_args = self.store.terms(right_args).to_vec();
        if left_args.len() != right_args.len() {
            return None;
        }
        let left_texts: Vec<String> = left_args
            .iter()
            .map(|arg| self.text_of(*arg, depth))
            .collect();
        let right_texts: Vec<String> = right_args
            .iter()
            .map(|arg| self.text_of(*arg, depth))
            .collect();
        let left_shown = self.shown(left, left_fun, &left_texts);
        let right_shown = self.shown(right, right_fun, &right_texts);
        let next = depth.saturating_add(1);
        for (position, (left_arg, right_arg)) in left_args.iter().zip(&right_args).enumerate() {
            if aside.text_of(*left_arg, depth) == aside.text_of(*right_arg, depth) {
                continue;
            }
            let hidden = |shown: &[Shown]| shown.get(position) == Some(&Shown::Hidden);
            if hidden(&left_shown) || hidden(&right_shown) {
                return Some((left, right, position));
            }
            return self.first_hidden_difference(*left_arg, *right_arg, next);
        }
        None
    }

    /// The parameters of a binder whose type is a function type, so that a
    /// call of it can leave its implicit arguments out.
    fn parameters_of(&self, ty: TermId) -> Option<TelescopeId> {
        match self.store.term(ty) {
            Some(Term::Pi(telescope, ..)) => Some(telescope),
            _ => None,
        }
    }

    /// A tuple type, `(a: T, b: U)`, with `0` in front when that is its
    /// written class. A later field names an earlier one bare
    /// (`lang.md` 2.13).
    fn tuple_ty(&mut self, telescope: TelescopeId, class: Option<Class>, depth: u32) {
        if class.is_none() && !self.options.implicits && self.some_type(telescope, depth) {
            return;
        }
        if let Some(class) = class {
            let _ = write!(self.out, "{} ", class.as_str());
        }
        let bound = self.telescope(telescope, "", depth);
        self.unbind(bound);
    }

    /// The fields of a tuple type that is the type of some value of a type
    /// former (`lang.md` 2.3): every field is written `0` but the last,
    /// which is the value and whose type is a former applied.
    fn some_fields(&self, telescope: TelescopeId) -> Option<(usize, TermId)> {
        let binders = self.store.telescope(telescope)?;
        let (last, left) = binders.split_last()?;
        let fits = !left.is_empty()
            && (self.names)(last.name) == SOME_VALUE
            && last.written != Written::Ghost
            && left.iter().all(|binder| binder.written == Written::Ghost)
            && matches!(self.store.term(last.ty), Some(Term::App(..)));
        fits.then_some((left.len(), last.ty))
    }

    /// A some-type, written as the source writes it: the former with the
    /// parameters left out not written, `Vec(T = u64)`. False, with nothing
    /// written, for any other tuple type.
    fn some_type(&mut self, telescope: TelescopeId, depth: u32) -> bool {
        let Some((left, value)) = self.some_fields(telescope) else {
            return false;
        };
        let Some(Term::App(fun, args)) = self.store.term(value) else {
            return false;
        };
        let names: Vec<Name> = self
            .store
            .telescope(telescope)
            .unwrap_or(&[])
            .iter()
            .take(left)
            .map(|binder| binder.name)
            .collect();
        // The type of the value stands under the parameters left out.
        for name in names {
            let text = self.fresh(name);
            self.scope.push(Entry::plain(text, None));
        }
        let count = u32::try_from(left).unwrap_or(u32::MAX);
        self.call_leaving_out(value, fun, args, depth, count);
        self.unbind(left);
        true
    }

    /// A tuple value. The type is not written: the source writes the fields
    /// only, and leaves an implicit one out.
    fn tuple(&mut self, ty: TermId, fields: Range<TermId>, depth: u32) {
        let binders = self
            .tuple_binders(ty, 0)
            .and_then(|id| self.store.telescope(id))
            .unwrap_or(&[])
            .to_vec();
        // A value packed into a some-type is written as the value it holds.
        if !self.options.implicits
            && let Some(telescope) = self.tuple_binders(ty, 0)
            && self.some_fields(telescope).is_some()
            && let Some(value) = self.store.terms(fields).last().copied()
        {
            self.term(value, Place::Top, depth);
            return;
        }
        self.out.push('(');
        let mut written = 0;
        for (position, field) in self.store.terms(fields).to_vec().into_iter().enumerate() {
            let implicit = binders.get(position).is_some_and(|binder| binder.implicit);
            if implicit && !self.options.implicits {
                continue;
            }
            // An out twin is a field the source never writes.
            if binders
                .get(position)
                .is_some_and(|binder| binder.twin_of.is_some())
            {
                continue;
            }
            if written > 0 {
                self.out.push_str(", ");
            }
            written += 1;
            self.term(field, Place::Top, depth);
        }
        self.out.push(')');
    }

    /// The fields of the tuple type that `ty` stands for: the type itself, or
    /// a name that unfolds to one.
    fn tuple_binders(&self, ty: TermId, depth: u32) -> Option<TelescopeId> {
        if depth >= MAX_DEPTH {
            return None;
        }
        match self.store.term(ty)? {
            Term::TupleTy(telescope, _) => Some(telescope),
            Term::Global(id) => {
                let body = self.signature.global(id)?.body?;
                self.tuple_binders(body, depth.saturating_add(1))
            }
            _ => None,
        }
    }

    fn binding(&mut self, id: LetId, depth: u32) {
        let Some(data) = self.store.let_data(id) else {
            let _ = write!(self.out, "<let #{}>", id.index());
            return;
        };
        // A twin is the content of a cell, which the source names by its
        // place: the binding is not written, and a mention of it is `p.deref`.
        if let Some(place) = data.twin_of {
            let text = self.path_text(place, depth);
            self.scope.push(Entry::plain(text, None));
            self.term(data.body, Place::Top, depth);
            self.unbind(1);
            return;
        }
        self.out.push_str("{ ");
        let text = self.fresh(data.name);
        let _ = write!(self.out, "{text}: ");
        // A mark the usage pass inferred stands where the source writes one,
        // in front of the type (`lang.md` 1.2).
        match self.marks.let_mark(id) {
            Some(mark) => {
                let _ = write!(self.out, "{} ", inferred_text(mark));
            }
            None => self.out.push_str(written_text(data.written)),
        }
        self.term(data.ty, Place::Top, depth);
        self.out.push_str(" = ");
        self.term(data.value, Place::Top, depth);
        self.out.push_str("; ");
        let telescope = self.parameters_of(data.ty);
        self.scope.push(Entry::plain(text, telescope));
        self.term(data.body, Place::Top, depth);
        self.unbind(1);
        self.out.push_str("; }");
    }

    fn match_term(&mut self, id: MatchId, depth: u32) {
        let Some(data) = self.store.match_data(id) else {
            let _ = write!(self.out, "<match #{}>", id.index());
            return;
        };
        if self.options.surface {
            self.match_as_written(&data, depth);
            return;
        }
        self.out.push_str("match ");
        self.term(data.scrutinee, Place::Head, depth);
        if self.options.motives {
            self.motive(&data, depth);
        }
        self.out.push_str(" {");
        let next = depth.saturating_add(1);
        for branch in self.store.branches(data.branches).to_vec() {
            self.out.push(' ');
            let mut bound = self.pattern(&branch);
            if self.store.telescope_len(branch.hypotheses) > 0 {
                bound = bound.saturating_add(self.telescope(branch.hypotheses, " with ", next));
            }
            self.out.push_str(" => ");
            self.term(branch.body, Place::Top, next);
            self.out.push(',');
            self.unbind(bound);
        }
        // A catch-all takes the scrutinee as it is and binds nothing, so `_`
        // is the pattern that stands for it (`lang.md` 2.6).
        if let Some(body) = data.default {
            self.out.push_str(" _ => ");
            self.term(body, Place::Top, next);
            self.out.push(',');
        }
        self.out.push_str(" }");
    }

    /// `as x return T`. The motive has one binder, the scrutinee, and the
    /// match carries the name the source gave it.
    fn motive(&mut self, data: &MatchData, depth: u32) {
        let text = self.fresh(data.motive_name);
        let _ = write!(self.out, " as {text} return ");
        self.scope.push(Entry::plain(text, None));
        self.term(data.motive, Place::Top, depth);
        self.unbind(1);
    }

    /// A `match` as the source writes it (`lang.md` 2.1, 2.6): each branch a
    /// pattern and a block, `.C(fields) { body }`, with no `=>` and no `,`,
    /// and a catch-all as `_ { body }`. The hypotheses of a branch have no
    /// name the program can write, so they are not written; the body still
    /// stands under them, so they are brought into scope.
    fn match_as_written(&mut self, data: &MatchData, depth: u32) {
        self.out.push_str("match ");
        self.term(data.scrutinee, Place::Head, depth);
        self.out.push_str(" {");
        let next = depth.saturating_add(1);
        for branch in self.store.branches(data.branches).to_vec() {
            self.out.push(' ');
            let mut bound = self.pattern_as_written(&branch);
            for binder in self
                .store
                .telescope(branch.hypotheses)
                .unwrap_or(&[])
                .to_vec()
            {
                let text = self.fresh(binder.name);
                self.scope.push(Entry::plain(text, None));
                bound = bound.saturating_add(1);
            }
            self.out.push_str(" { ");
            self.term(branch.body, Place::Top, next);
            self.out.push_str(" }");
            self.unbind(bound);
        }
        if let Some(body) = data.default {
            self.out.push_str(" _ { ");
            self.term(body, Place::Top, next);
            self.out.push_str(" }");
        }
        self.out.push_str(" }");
    }

    /// The pattern of a branch as the source writes it (`lang.md` 2.6): the
    /// constructor with its dot, a named field bare when the branch binds it
    /// to its own name and `name = x` when not, a positional field in its
    /// place, an implicit one by name after them, and a bare `.C` when
    /// nothing is written. A tuple is `(a, b)`. Every field is bound, in
    /// declaration order, because the body is under all of them.
    fn pattern_as_written(&mut self, branch: &BranchData) -> usize {
        let written = self.store.names(branch.names).to_vec();
        let fields = branch
            .ctor
            .and_then(|ctor| self.signature.ctor(ctor))
            .map(|decl| decl.fields)
            .and_then(|id| self.store.telescope(id))
            .unwrap_or(&[])
            .to_vec();
        if let Some(ctor) = branch.ctor {
            self.out.push('.');
            self.ctor_name(ctor);
        }
        let count = fields.len().max(written.len());
        let mut in_place = Vec::with_capacity(count);
        let mut after = Vec::new();
        for position in 0..count {
            let binder = fields.get(position);
            let name = written
                .get(position)
                .copied()
                .or_else(|| binder.map(|b| b.name));
            let text = match name {
                Some(name) => self.fresh(name),
                None => self.fresh_text("_field"),
            };
            let telescope = binder.and_then(|b| self.parameters_of(b.ty));
            self.scope.push(Entry::plain(text.clone(), telescope));
            let Some(binder) = binder else {
                in_place.push(text);
                continue;
            };
            let declared = (self.names)(binder.name);
            match Slot::of(binder).role {
                Role::Positional => in_place.push(text),
                Role::Named | Role::Defaulted if text == declared => in_place.push(text),
                Role::Named | Role::Defaulted => in_place.push(format!("{declared} = {text}")),
                Role::Implicit | Role::Found => after.push(format!("{declared} = {text}")),
            }
        }
        in_place.extend(after);
        if !in_place.is_empty() || branch.ctor.is_none() {
            let _ = write!(self.out, "({})", in_place.join(", "));
        }
        count
    }

    /// The pattern of a branch. Explicit fields come positionally and implicit
    /// ones by name, as `lang.md` 2.6 writes them. Every field is bound, in
    /// declaration order, because the body is under all of them.
    fn pattern(&mut self, branch: &BranchData) -> usize {
        let written = self.store.names(branch.names).to_vec();
        let fields = branch
            .ctor
            .and_then(|ctor| self.signature.ctor(ctor))
            .map(|decl| decl.fields)
            .and_then(|id| self.store.telescope(id))
            .unwrap_or(&[])
            .to_vec();
        // With no constructor the scrutinee is a tuple, and the branch binds
        // every field, so what is left is the tuple pattern alone.
        if let Some(ctor) = branch.ctor {
            self.ctor_name(ctor);
        }
        // The source names win. A term the checker made may carry fewer, and
        // then the field's declared name stands in.
        let count = fields.len().max(written.len());
        let mut bound = Vec::with_capacity(count);
        for position in 0..count {
            let binder = fields.get(position);
            let name = written
                .get(position)
                .copied()
                .or_else(|| binder.map(|b| b.name));
            let text = match name {
                Some(name) => self.fresh(name),
                None => self.fresh_text("_field"),
            };
            let telescope = binder.and_then(|b| self.parameters_of(b.ty));
            self.scope.push(Entry::plain(text.clone(), telescope));
            bound.push(text);
        }
        if bound.is_empty() && branch.ctor.is_some() {
            return 0;
        }
        // The explicit fields come in order, and the implicit ones by name
        // after them, which is how `lang.md` 2.6 writes `le_step(rest, k: k)`.
        // A tuple pattern has no declared binders, so every name is explicit.
        let implicit_at = |position: usize| fields.get(position).is_some_and(|b| b.implicit);
        let explicit = (0..count).filter(|position| !implicit_at(*position));
        let implicit = (0..count).filter(|position| implicit_at(*position));
        self.out.push('(');
        for (written_so_far, position) in explicit.chain(implicit).enumerate() {
            if written_so_far > 0 {
                self.out.push_str(", ");
            }
            let text = bound.get(position).cloned().unwrap_or_default();
            if implicit_at(position) {
                let _ = write!(self.out, "{text}: {text}");
            } else {
                self.out.push_str(&text);
            }
        }
        self.out.push(')');
        bound.len()
    }

    fn fix(&mut self, id: FixId, depth: u32) {
        let Some(data) = self.store.fix_data(id) else {
            let _ = write!(self.out, "<fix #{}>", id.index());
            return;
        };
        // A `loop` and a local function are one node, and only `kind` tells
        // them apart.
        let word = match data.kind {
            FixKind::Function => "function",
            FixKind::Loop => "loop",
        };
        // The binders and the result are not under the function; only the body
        // is, and there the function comes last. So they are
        // written aside first: the self name is only known once they are in
        // scope, because a binder of that name hides it.
        let around = std::mem::take(&mut self.out);
        // The state of a loop carries no mark in the source either, so the
        // marks the usage pass inferred stand on its binders.
        let state: Vec<Mark> = match self.marks.loop_marks(id) {
            Some(marks) => marks.to_vec(),
            None => Vec::new(),
        };
        let bound = self.telescope_marked(data.telescope, "", depth, &state);
        self.out.push_str(" -> ");
        self.term(data.result, Place::Top, depth);
        if data.unfold == Unfold::Opaque {
            // The core has one node for a local function and for a loop, and
            // an opaque one is a loop that says `unbounded` (`lang.md` 2.14).
            self.out.push_str(" unbounded");
        }
        let signature = std::mem::replace(&mut self.out, around);
        let name = self.fresh(data.name);
        let _ = write!(self.out, "{word} {name}{signature} {{ ");
        self.scope.push(Entry::plain(name, Some(data.telescope)));
        self.term(data.body, Place::Top, depth);
        self.out.push_str("; }");
        self.unbind(bound + 1);
    }

    // ---- pieces ------------------------------------------------------------

    /// Writes `prefix` and then `(binder, binder, ...)`, leaving every binder
    /// in scope. The caller unbinds as many as this returns.
    fn telescope(&mut self, id: TelescopeId, prefix: &str, depth: u32) -> usize {
        self.telescope_marked(id, prefix, depth, &[])
    }

    /// The same, with a mark for each binder that a pass inferred. A binder
    /// past the end of `inferred` keeps the mark the term carries.
    fn telescope_marked(
        &mut self,
        id: TelescopeId,
        prefix: &str,
        depth: u32,
        inferred: &[Mark],
    ) -> usize {
        let binders = self.store.telescope(id).unwrap_or(&[]).to_vec();
        self.out.push_str(prefix);
        self.out.push('(');
        let mut written = 0;
        for (position, binder) in binders.iter().enumerate() {
            // A twin and a place the checker added are binders the source
            // never writes: a twin is named by its place, `p.deref`, and such a
            // place not at all. A `Place` the program wrote is shown.
            if let Some(place) = binder.twin_of {
                let text = self.path_text(place, depth);
                self.scope.push(Entry::plain(text, None));
                continue;
            }
            if self.is_made_by_checker(binder) {
                let text = self.fresh(binder.name);
                self.scope.push(Entry::plain(text, None));
                continue;
            }
            if written > 0 {
                self.out.push_str(", ");
            }
            written += 1;
            self.binder(*binder, depth, inferred.get(position).copied());
        }
        self.out.push(')');
        binders.len()
    }

    /// One binder, `name: 1 T`. Its type is under the binders before it, so
    /// it is written before the name is pushed. `inferred` is the mark a pass
    /// found for a binder the source writes none on.
    fn binder(&mut self, binder: Binder, depth: u32, inferred: Option<Mark>) {
        let text = self.fresh(binder.name);
        let _ = write!(self.out, "{text}: ");
        // The prefixes stand at the head of the type, as the source writes
        // them (`lang.md` 1.2).
        match inferred {
            Some(mark) => {
                let _ = write!(self.out, "{} ", inferred_text(mark));
            }
            None => self.out.push_str(written_text(binder.written)),
        }
        if binder.key {
            self.out.push_str("const ");
        }
        self.term(binder.ty, Place::Top, depth);
        if let Some(default) = binder.default {
            self.out.push_str(" = ");
            self.term(default, Place::Top, depth);
        }
        let telescope = self.parameters_of(binder.ty);
        self.scope.push(Entry::plain(text, telescope));
    }

    // ---- names -------------------------------------------------------------

    /// The number a metavariable is written with: counted from the base when
    /// there is one, and the number it really has when there is none or when
    /// it was made before the base, which nothing of one definition is.
    fn meta_number(&self, id: MetaId) -> u32 {
        match self.options.meta_base {
            Some(base) => id.index().checked_sub(base).unwrap_or(id.index()),
            None => id.index(),
        }
    }

    fn variable(&mut self, ix: Ix) {
        let from_end = (ix.0 as usize).checked_add(1);
        let found = from_end
            .and_then(|back| self.scope.len().checked_sub(back))
            .and_then(|position| self.scope.get(position))
            .map(|entry| entry.text.clone());
        let Some(text) = found else {
            // A term printed on its own may mention binders that are not here.
            let _ = write!(self.out, "#{}", ix.0);
            return;
        };
        self.out.push_str(&text);
    }

    fn global_name(&mut self, id: GlobalId) {
        // A name that renames a definition of another module is written as
        // the path of that definition (`lang.md` 2.9).
        let id = match self
            .alias_target(id)
            .and_then(|target| self.store.term(target))
        {
            Some(Term::Global(target)) => target,
            Some(Term::TypeCon(target)) => return self.type_con_name(target),
            _ => id,
        };
        match self.signature.global(id) {
            Some(decl) => {
                if let Some(module) = self.modules.of_global(id) {
                    let _ = write!(self.out, "{module}.");
                }
                let text = (self.names)(decl.name);
                self.out.push_str(&text);
            }
            None => {
                let _ = write!(self.out, "<global #{}>", id.index());
            }
        }
    }

    /// What a global that renames a definition of another module stands
    /// for: `pub Vec = std.vec.Vec;` has the body `std.vec.Vec`, a name
    /// written behind its module. A renaming of a renaming is followed to
    /// the end. Any other global is not a renaming.
    fn alias_target(&self, id: GlobalId) -> Option<TermId> {
        let mut at = id;
        let mut found = None;
        // A chain of renamings is as long as the modules it crosses, and no
        // run holds a chain this long; the bound only keeps the walk total.
        for _ in 0..MAX_RENAMINGS {
            let Some(body) = self.signature.global(at).and_then(|decl| decl.body) else {
                break;
            };
            match self.store.term(body) {
                Some(Term::Global(target))
                    if target != at && self.modules.of_global(target).is_some() =>
                {
                    found = Some(body);
                    at = target;
                }
                Some(Term::TypeCon(target)) if self.modules.of_type_con(target).is_some() => {
                    return Some(body);
                }
                _ => break,
            }
        }
        found
    }

    fn type_con_name(&mut self, id: TypeConId) {
        match self.signature.type_con(id) {
            Some(decl) => {
                if let Some(module) = self.modules.of_type_con(id) {
                    let _ = write!(self.out, "{module}.");
                }
                let text = (self.names)(decl.name);
                self.out.push_str(&text);
            }
            None => {
                let _ = write!(self.out, "<type #{}>", id.index());
            }
        }
    }

    fn ctor_name(&mut self, id: CtorId) {
        match self.signature.ctor(id) {
            Some(decl) => {
                let text = (self.names)(decl.name);
                self.out.push_str(&text);
            }
            None => {
                let _ = write!(self.out, "<ctor #{}>", id.index());
            }
        }
    }

    /// The text to write a new binder with. An inner binder that would hide an
    /// outer one of the same name gets `'1`, then `'2`, and so on.
    fn fresh(&self, name: Name) -> String {
        self.fresh_text(&(self.names)(name))
    }

    fn fresh_text(&self, base: &str) -> String {
        let taken = |text: &str| self.scope.iter().any(|entry| entry.text == text);
        if !taken(base) {
            return base.to_string();
        }
        let mut tick: u32 = 1;
        loop {
            let candidate = format!("{base}'{tick}");
            if !taken(&candidate) {
                return candidate;
            }
            // The scope is finite, so some number is free.
            tick = tick.saturating_add(1);
        }
    }

    /// Drops the last `count` binders of the scope.
    fn unbind(&mut self, count: usize) {
        let keep = self.scope.len().saturating_sub(count);
        self.scope.truncate(keep);
    }
}

/// `base`, or `base` with the first mark that `taken` does not already hold.
/// It is what `fresh_text` does, against a list instead of the scope, for the
/// entries of a context that are named before the walk begins.
///
/// A mark can never be a name of the source: an identifier is `_`, a letter or
/// a digit (`lus_syntax::lexer`), so no name holds a `'`.
fn free_text(base: &str, taken: &[String]) -> String {
    if !taken.iter().any(|text| text == base) {
        return base.to_string();
    }
    let mut tick: u32 = 1;
    loop {
        let candidate = format!("{base}'{tick}");
        if !taken.contains(&candidate) {
            return candidate;
        }
        // The context is finite, so some number is free.
        tick = tick.saturating_add(1);
    }
}

/// A string literal with its quotes, using the six escapes of `lang.md` 2.1.
/// A byte that is not printable ASCII is written `\xHH`, so any byte comes out.
fn quoted(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().saturating_add(2));
    out.push('"');
    for &byte in bytes {
        match byte {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            0 => out.push_str("\\0"),
            0x20..=0x7e => out.push(byte as char),
            _ => {
                let _ = write!(out, "\\x{byte:02x}");
            }
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::Builder;

    #[test]
    fn a_string_keeps_every_byte() {
        assert_eq!(quoted(b"hi"), "\"hi\"");
        assert_eq!(quoted(b"a\nb\tc"), "\"a\\nb\\tc\"");
        assert_eq!(quoted(b"say \"no\""), "\"say \\\"no\\\"\"");
        assert_eq!(quoted(b"back\\slash"), "\"back\\\\slash\"");
        assert_eq!(quoted(&[0, 0x01, 0xff]), "\"\\0\\x01\\xff\"");
        assert_eq!(quoted(b""), "\"\"");
    }

    #[test]
    fn a_variable_that_is_not_in_scope_prints_its_index() {
        let mut builder = Builder::new();
        let term = builder.var(2);
        assert_eq!(builder.print(term), "#2");
    }

    #[test]
    fn an_id_the_store_does_not_hold_prints_instead_of_panicking() {
        let builder = Builder::new();
        assert_eq!(builder.print(TermId::new(0)), "<term #0>");
    }

    #[test]
    fn a_term_nested_past_the_limit_is_cut_off() {
        // Ten thousand frames of the printer need more stack than a test
        // thread is given, so this one runs on a big one.
        let text = lus_testkit::with_big_stack(|| {
            let mut builder = Builder::new();
            let mut term = builder.u64_lit(1);
            for _ in 0..(MAX_DEPTH + 10) {
                term = builder.proj(term, 0, "f");
            }
            builder.print(term)
        });
        assert!(
            text.starts_with(TOO_DEEP),
            "{}",
            &text[..20.min(text.len())]
        );
        // The ten nodes above the limit are still written, and nothing
        // overflowed on the way out.
        assert!(text.ends_with(".f"));
        assert_eq!(text.len(), TOO_DEEP.len() + 2 * MAX_DEPTH as usize);
    }
}
