//! The printer. It writes a term in the surface syntax as far as
//! the term has one. This is the text that errors and snapshots show.
//!
//! Four things the core has and the surface has not are written the way this
//! module documents, and nowhere else. An opaque `Fix` prints with
//! `unbounded` after its result type. A `Fix` that a `loop` made prints the
//! word `loop` in place of `function`. A tuple type one of whose fields a
//! later one mentions prints with the self name `self`. The hypotheses of a
//! branch of a `match` print after its pattern as `with (h: T, ...)`.
//!
//! A fourth is written only when a caller hands over [`InferredMarks`]: the
//! marks a body carries no mark for, those of a binding and of the state of a
//! loop (`lang.md` 1.2). They are written where the source writes none, and
//! the erased one is written `0`, which the source never writes: a reader of
//! a dump wants to tell "inferred erased" from "nothing was inferred".

use std::fmt::Write as _;

use crate::error::MAX_DEPTH;
use crate::ids::{Class, CtorId, FixId, GlobalId, Ix, LetId, Mark, MatchId, MetaId, Name};
use crate::ids::{TelescopeId, TermId, TypeConId};
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::{Binder, BranchData, FixKind, MatchData, PiClass, Range, Term, Unfold};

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
    let mut printer = Printer {
        store,
        signature,
        names,
        options,
        marks,
        scope: Vec::new(),
        tuples: Vec::new(),
        out: String::new(),
    };
    // The whole scope is known before the walk, so it is read from the inside
    // out and the name goes to the entry that the source would reach. Inside
    // the term the printer cannot do this: it writes a binder before it meets
    // what hides it, so there the inner one takes the mark.
    let mut texts: Vec<String> = Vec::with_capacity(scope.len());
    for name in scope.iter().rev() {
        let text = free_text(&names(*name), &texts);
        texts.push(text);
    }
    texts.reverse();
    for text in texts {
        // A context variable is not a binder of the term, so nothing is known
        // about its parameters: a call of it shows every argument.
        printer.scope.push(Entry::plain(text, None));
    }
    printer.term(term, Place::Top, 0);
    printer.out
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

/// What a term that is nested past `MAX_DEPTH` prints as.
const TOO_DEEP: &str = "...";

/// One binder in scope.
struct Entry {
    /// What it is written as, once the shadowing rule has had its say.
    text: String,
    /// Its parameters, when it is known to be a function: a `Fix` calling
    /// itself, or a binder whose type is a function type. A call of it can
    /// then leave its implicit arguments out, as a call of a global does.
    telescope: Option<TelescopeId>,
    /// The tuple type this binder is a field of, when it is one. A field is
    /// never written bare (`lang.md` 2.13): it goes through the self name of
    /// its tuple, so this holds which tuple that is.
    field_of: Option<u32>,
}

impl Entry {
    /// A binder that is not a field of a tuple type.
    fn plain(text: String, telescope: Option<TelescopeId>) -> Self {
        Entry {
            text,
            telescope,
            field_of: None,
        }
    }
}

struct Printer<'a> {
    store: &'a TermStore,
    signature: &'a Signature,
    names: &'a dyn Fn(Name) -> String,
    options: PrintOptions,
    /// What a pass inferred for the binders the term carries no mark on.
    marks: &'a dyn InferredMarks,
    /// Each binder in scope, the outermost first. A de Bruijn index counts
    /// back from the end.
    scope: Vec<Entry>,
    /// The name of each tuple type that is being written, and whether a field
    /// of it was reached. A tuple type writes its self name when the source
    /// gave one or when a field needed it.
    tuples: Vec<Tuple>,
    out: String,
}

/// A tuple type whose binders are being written.
struct Tuple {
    /// What its self name is written as.
    name: String,
    /// True once a field of it has been written as `name.field`.
    used: bool,
}

impl Printer<'_> {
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
        self.node(term, depth);
        if wrap {
            self.out.push(')');
        }
    }

    fn node(&mut self, term: Term, depth: u32) {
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
                // parameter, which is written, so only `0` is written here.
                let prefix = match class {
                    PiClass::Zero => "0 function ",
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
            Term::App(fun, args) => self.call(fun, args, next),
            Term::Let(id) => self.binding(id, next),
            Term::TupleTy(telescope, class) => self.tuple_ty(telescope, class, next),
            Term::Tuple(ty, fields) => self.tuple(ty, fields, next),
            Term::Proj(base, _, name) => {
                self.term(base, Place::Head, next);
                let field = (self.names)(name);
                let _ = write!(self.out, ".{field}");
            }
            Term::Match(id) => self.match_term(id, next),
            Term::Fix(id) => self.fix(id, next),
            // A permission over a record is written as its fields joined
            // again (`lang.md` 2.10). The record, the address and the state
            // are in the type it is used at, so only the fields are shown.
            Term::Join(id) => {
                self.out.push_str("join(");
                let perms = match self.store.join_data(id) {
                    Some(data) => self.store.terms(data.perms).to_vec(),
                    None => Vec::new(),
                };
                for (at, perm) in perms.iter().enumerate() {
                    if at > 0 {
                        self.out.push_str(", ");
                    }
                    self.term(*perm, Place::Top, next);
                }
                self.out.push(')');
            }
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
            Term::Str(id) => match self.store.str_bytes(id) {
                Some(bytes) => self.out.push_str(&quoted(bytes)),
                None => {
                    let _ = write!(self.out, "<string #{}>", id.index());
                }
            },
            // A decided hole prints as the `_` the source wrote.
            Term::Decided(_) => self.out.push('_'),
        }
    }

    /// A call. Arguments a caller would leave out are left out too, unless the
    /// options ask for them (`lang.md` 2.3).
    fn call(&mut self, fun: TermId, args: Range<TermId>, depth: u32) {
        // A decided hole is applied to the context it stood in, which its
        // goal already holds, so it prints as the `_` the source wrote and
        // nothing else.
        if matches!(self.store.term(fun), Some(Term::Decided(_))) {
            self.out.push('_');
            return;
        }
        self.term(fun, Place::Head, depth);
        let hidden = self.hidden_arguments(fun);
        let shown: Vec<TermId> = self
            .store
            .terms(args)
            .iter()
            .enumerate()
            .filter(|(position, _)| {
                self.options.implicits || !hidden.get(*position).copied().unwrap_or(false)
            })
            .map(|(_, argument)| *argument)
            .collect();
        // A constructor with nothing left to write is written bare, and so is
        // a type former with no parameters. A function with no explicit
        // parameters keeps its empty parentheses (`lang.md` 2.3).
        let bare = matches!(self.store.term(fun), Some(Term::Ctor(_) | Term::TypeCon(_)));
        if shown.is_empty() && bare {
            return;
        }
        self.out.push('(');
        for (position, argument) in shown.into_iter().enumerate() {
            if position > 0 {
                self.out.push_str(", ");
            }
            self.term(argument, Place::Top, depth);
        }
        self.out.push(')');
    }

    /// For each argument of a call of `fun`, whether the source leaves it out.
    /// An unknown callee hides nothing.
    fn hidden_arguments(&self, fun: TermId) -> Vec<bool> {
        match self.store.term(fun) {
            // A global's implicit parameters are the implicit binders of its
            // type, when that type is a function type.
            Some(Term::Global(id)) => {
                let Some(decl) = self.signature.global(id) else {
                    return Vec::new();
                };
                match self.store.term(decl.ty) {
                    Some(Term::Pi(telescope, ..)) => self
                        .store
                        .telescope(telescope)
                        .unwrap_or(&[])
                        .iter()
                        .map(|binder| binder.implicit)
                        .collect(),
                    _ => Vec::new(),
                }
            }
            // A constructor takes the parameters of its type first, and those
            // are never written (`lang.md` 2.3), then its fields.
            Some(Term::Ctor(id)) => {
                let Some(decl) = self.signature.ctor(id) else {
                    return Vec::new();
                };
                let params = self
                    .signature
                    .type_con(decl.type_con)
                    .map_or(0, |owner| self.store.telescope_len(owner.params));
                let mut hidden = vec![true; params as usize];
                hidden.extend(
                    self.store
                        .telescope(decl.fields)
                        .unwrap_or(&[])
                        .iter()
                        .map(|binder| binder.implicit),
                );
                hidden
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
                    Some(telescope) => self
                        .store
                        .telescope(telescope)
                        .unwrap_or(&[])
                        .iter()
                        .map(|binder| binder.implicit)
                        .collect(),
                    None => Vec::new(),
                }
            }
            // A type former has no implicit parameters (`lang.md` 2.3), and
            // anything else has a type the core cannot read from here.
            _ => Vec::new(),
        }
    }

    /// The parameters of a binder whose type is a function type, so that a
    /// call of it can leave its implicit arguments out.
    fn parameters_of(&self, ty: TermId) -> Option<TelescopeId> {
        match self.store.term(ty) {
            Some(Term::Pi(telescope, ..)) => Some(telescope),
            _ => None,
        }
    }

    /// A tuple type. Its fields are never written bare (`lang.md` 2.13), so a
    /// field that a later field mentions goes through the self name. The
    /// binders are written aside first: only then is it known whether a self
    /// name is needed.
    fn tuple_ty(&mut self, telescope: TelescopeId, class: Option<Class>, depth: u32) {
        let name = self.fresh_text("self");
        let frame = count(self.tuples.len());
        self.tuples.push(Tuple {
            name: name.clone(),
            used: false,
        });
        let binders = self.store.telescope(telescope).unwrap_or(&[]).to_vec();
        let around = std::mem::take(&mut self.out);
        self.out.push('(');
        for (position, binder) in binders.iter().enumerate() {
            if position > 0 {
                self.out.push_str(", ");
            }
            self.binder(*binder, depth, Some(frame), None);
        }
        self.out.push(')');
        let inside = std::mem::replace(&mut self.out, around);
        self.unbind(binders.len());
        let used = self.tuples.pop().is_some_and(|tuple| tuple.used);
        if let Some(class) = class {
            let _ = write!(self.out, "{} ", class.as_str());
        }
        self.out.push_str("tuple ");
        if used {
            let _ = write!(self.out, "{name} ");
        }
        self.out.push_str(&inside);
    }

    /// A tuple value. The type is not written: the source writes the fields
    /// only, and leaves an implicit one out.
    fn tuple(&mut self, ty: TermId, fields: Range<TermId>, depth: u32) {
        let binders = self
            .tuple_binders(ty, 0)
            .and_then(|id| self.store.telescope(id))
            .unwrap_or(&[])
            .to_vec();
        self.out.push('(');
        let mut written = 0;
        for (position, field) in self.store.terms(fields).to_vec().into_iter().enumerate() {
            let implicit = binders.get(position).is_some_and(|binder| binder.implicit);
            if implicit && !self.options.implicits {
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
        self.out.push_str("{ ");
        let text = self.fresh(data.name);
        let _ = write!(self.out, "{text}: ");
        // A binding carries no mark in the source, so the one the usage pass
        // inferred is written in front of its type (`lang.md` 1.2).
        if let Some(mark) = self.marks.let_mark(id) {
            let _ = write!(self.out, "{} ", inferred_text(mark));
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
        for (position, binder) in binders.iter().enumerate() {
            if position > 0 {
                self.out.push_str(", ");
            }
            self.binder(*binder, depth, None, inferred.get(position).copied());
        }
        self.out.push(')');
        binders.len()
    }

    /// One binder, `1 name: T`. Its type is under the binders before it, so it
    /// is written before the name is pushed. `field_of` says which tuple type
    /// it is a field of, when it is one, and `inferred` is the mark a pass
    /// found for a binder the source writes none on.
    fn binder(
        &mut self,
        binder: Binder,
        depth: u32,
        field_of: Option<u32>,
        inferred: Option<Mark>,
    ) {
        if let Some(mark) = inferred {
            let _ = write!(self.out, "{} ", inferred_text(mark));
        } else {
            let mark = binder.mark_shim().as_str();
            if !mark.is_empty() {
                let _ = write!(self.out, "{mark} ");
            }
        }
        // A field is reached through the self name of its tuple, so it never
        // hides an outer name and no outer name hides it.
        let text = match field_of {
            Some(_) => (self.names)(binder.name),
            None => self.fresh(binder.name),
        };
        let _ = write!(self.out, "{text}: ");
        if binder.key {
            self.out.push_str("const ");
        }
        self.term(binder.ty, Place::Top, depth);
        if let Some(default) = binder.default {
            self.out.push_str(" = ");
            self.term(default, Place::Top, depth);
        }
        let telescope = self.parameters_of(binder.ty);
        self.scope.push(Entry {
            text,
            telescope,
            field_of,
        });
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
            .map(|entry| (entry.text.clone(), entry.field_of));
        let Some((text, field_of)) = found else {
            // A term printed on its own may mention binders that are not here.
            let _ = write!(self.out, "#{}", ix.0);
            return;
        };
        // A field of a tuple type is written through the self name of that
        // tuple, which is what makes the printed type valid Luminus.
        if let Some(frame) = field_of
            && let Some(tuple) = self.tuples.get_mut(frame as usize)
        {
            tuple.used = true;
            let name = tuple.name.clone();
            let _ = write!(self.out, "{name}.{text}");
            return;
        }
        self.out.push_str(&text);
    }

    fn global_name(&mut self, id: GlobalId) {
        match self.signature.global(id) {
            Some(decl) => {
                let text = (self.names)(decl.name);
                self.out.push_str(&text);
            }
            None => {
                let _ = write!(self.out, "<global #{}>", id.index());
            }
        }
    }

    fn type_con_name(&mut self, id: TypeConId) {
        match self.signature.type_con(id) {
            Some(decl) => {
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
        // A field of a tuple type is only ever written after a self name, so
        // it is out of this race in both directions.
        let taken = |text: &str| {
            self.scope
                .iter()
                .any(|entry| entry.field_of.is_none() && entry.text == text)
        };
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

/// A length as a `u32`. A term never nests more tuple types than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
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
