//! A builder that makes core terms by hand, so that a test reads like the
//! program it stands for. It is behind the `testing` feature and never
//! compiled into the compiler.
//!
//! It holds a store, a signature and a table of names, gives every term it
//! makes the checker origin, and prints with the names it interned.

use std::collections::HashMap;

use num_bigint::BigUint;

use crate::eval::Cx;
use crate::ids::{CtorId, FixId, GlobalId, Ix, LetId, LevelId, Mark};
use crate::ids::{MatchId, MetaId, Name, Origin, TelescopeId, TermId, TypeConId};
use crate::meta::MetaStore;
use crate::print::{PrintOptions, print_term_with};
use crate::signature::{CtorDecl, GlobalDecl, GlobalKind, Signature, TypeConDecl};
use crate::store::TermStore;
use crate::term::{Binder, BranchData, FixData, FixKind, LetData, MatchData, Range, Term, Unfold};

/// One branch of a `match` a test writes.
pub struct Arm<'a> {
    /// The constructor it takes, or `None` for the branch of a tuple.
    pub ctor: Option<CtorId>,
    /// The name it gives each field. An empty list leaves the printer to use
    /// the names the constructor declares.
    pub names: &'a [&'a str],
    /// The body, under every field.
    pub body: TermId,
}

/// Makes terms, declarations and names for a test.
#[derive(Default)]
pub struct Builder {
    /// The terms the builder made.
    pub store: TermStore,
    /// What the builder declared.
    pub signature: Signature,
    texts: Vec<String>,
    names: HashMap<String, Name>,
    levels: u32,
}

impl Builder {
    /// A builder that holds nothing.
    pub fn new() -> Self {
        Builder::default()
    }

    // ---- names -------------------------------------------------------------

    /// The name of `text`, the same one on every call with the same text.
    pub fn name(&mut self, text: &str) -> Name {
        if let Some(&name) = self.names.get(text) {
            return name;
        }
        let name = Name(u32::try_from(self.texts.len()).unwrap_or(u32::MAX));
        self.texts.push(text.to_string());
        self.names.insert(text.to_string(), name);
        name
    }

    /// The text of a name. A name from another builder gives `?`.
    pub fn text(&self, name: Name) -> String {
        self.texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "?".to_string())
    }

    /// The next universe level. There is no level graph before M2.3, and a
    /// printed `Sort` shows no level, so the numbers only have to differ.
    pub fn level(&mut self) -> LevelId {
        let id = LevelId::new(self.levels);
        self.levels = self.levels.saturating_add(1);
        id
    }

    // ---- printing ----------------------------------------------------------

    /// The term in the surface syntax, with the names this builder interned.
    pub fn print(&self, term: TermId) -> String {
        self.print_with(term, PrintOptions::default())
    }

    /// The same, showing as much as `options` asks for.
    pub fn print_with(&self, term: TermId, options: PrintOptions) -> String {
        print_term_with(
            &self.store,
            &self.signature,
            &|name| self.text(name),
            term,
            options,
        )
    }

    // ---- terms -------------------------------------------------------------

    /// Adds a node with the checker origin.
    pub fn add(&mut self, term: Term) -> TermId {
        self.store.add(term, Origin::CHECKER)
    }

    /// Adds a node that stands at `origin` in the source.
    pub fn add_at(&mut self, term: Term, origin: Origin) -> TermId {
        self.store.add(term, origin)
    }

    /// A local variable, by de Bruijn index.
    pub fn var(&mut self, ix: u32) -> TermId {
        self.add(Term::Var(Ix(ix)))
    }

    /// A definition, an `extern` or an `axiom`.
    pub fn global(&mut self, id: GlobalId) -> TermId {
        self.add(Term::Global(id))
    }

    /// An inductive type former.
    pub fn type_con(&mut self, id: TypeConId) -> TermId {
        self.add(Term::TypeCon(id))
    }

    /// A constructor.
    pub fn ctor(&mut self, id: CtorId) -> TermId {
        self.add(Term::Ctor(id))
    }

    /// An unknown, by its number.
    pub fn meta(&mut self, number: u32) -> TermId {
        self.add(Term::Meta(MetaId::new(number)))
    }

    /// `Type`, at a level of its own.
    pub fn sort(&mut self) -> TermId {
        let level = self.level();
        self.add(Term::Sort(level))
    }

    /// One binder of a telescope.
    pub fn binder(&mut self, mark: Mark, name: &str, ty: TermId) -> Binder {
        Binder {
            mark,
            name: self.name(name),
            implicit: false,
            ty,
        }
    }

    /// One binder that a caller leaves out and the checker infers.
    pub fn implicit(&mut self, mark: Mark, name: &str, ty: TermId) -> Binder {
        Binder {
            implicit: true,
            ..self.binder(mark, name, ty)
        }
    }

    /// An erased binder, which is what most of the library writes.
    pub fn erased(&mut self, name: &str, ty: TermId) -> Binder {
        self.binder(Mark::Erased, name, ty)
    }

    /// A list of binders.
    pub fn telescope(&mut self, binders: &[Binder]) -> TelescopeId {
        self.store.add_telescope(binders)
    }

    /// A function type. The result is under all the binders.
    pub fn pi(&mut self, binders: &[Binder], result: TermId) -> TermId {
        let telescope = self.telescope(binders);
        self.add(Term::Pi(telescope, result))
    }

    /// A function. The body is under all the binders.
    pub fn lam(&mut self, binders: &[Binder], body: TermId) -> TermId {
        let telescope = self.telescope(binders);
        self.add(Term::Lam(telescope, body))
    }

    /// A call with every argument, the implicit ones too.
    pub fn app(&mut self, fun: TermId, args: &[TermId]) -> TermId {
        let range = self.store.add_terms(args);
        self.add(Term::App(fun, range))
    }

    /// A transparent local binding. The body is under it.
    pub fn let_in(&mut self, name: &str, ty: TermId, value: TermId, body: TermId) -> TermId {
        let name = self.name(name);
        let id = self.store.add_let(LetData {
            name,
            ty,
            value,
            body,
        });
        self.add(Term::Let(id))
    }

    /// A tuple type with no self name.
    pub fn tuple_ty(&mut self, binders: &[Binder]) -> TermId {
        let telescope = self.telescope(binders);
        self.add(Term::TupleTy(telescope, None))
    }

    /// A tuple type that names itself, as `tuple out (...)` does.
    pub fn tuple_ty_named(&mut self, self_name: &str, binders: &[Binder]) -> TermId {
        let self_name = self.name(self_name);
        let telescope = self.telescope(binders);
        self.add(Term::TupleTy(telescope, Some(self_name)))
    }

    /// A tuple value: its type, then every field.
    pub fn tuple(&mut self, ty: TermId, fields: &[TermId]) -> TermId {
        let range = self.store.add_terms(fields);
        self.add(Term::Tuple(ty, range))
    }

    /// The field of a tuple or of a one-constructor value, by its number and
    /// the name the source wrote.
    pub fn proj(&mut self, base: TermId, field: u32, name: &str) -> TermId {
        let name = self.name(name);
        self.add(Term::Proj(base, field, name))
    }

    /// A `match` on a constructor, with no catch-all and the field names the
    /// constructors declare. The motive is under one binder, the scrutinee.
    pub fn match_on(
        &mut self,
        scrutinee: TermId,
        type_con: TypeConId,
        motive: TermId,
        branches: &[(CtorId, TermId)],
    ) -> TermId {
        let arms: Vec<Arm<'_>> = branches
            .iter()
            .map(|&(ctor, body)| Arm {
                ctor: Some(ctor),
                names: &[],
                body,
            })
            .collect();
        self.match_full(scrutinee, Some(type_con), "scrutinee", motive, &arms, None)
    }

    /// A `match` with everything it can carry: a tuple scrutinee
    /// (`type_con` of `None`), the name of the motive's binder, the names each
    /// branch gives its fields, and a catch-all.
    pub fn match_full(
        &mut self,
        scrutinee: TermId,
        type_con: Option<TypeConId>,
        motive_name: &str,
        motive: TermId,
        arms: &[Arm<'_>],
        default: Option<TermId>,
    ) -> TermId {
        let motive_name = self.name(motive_name);
        let branches: Vec<BranchData> = arms
            .iter()
            .map(|arm| {
                let names: Vec<Name> = arm.names.iter().map(|text| self.name(text)).collect();
                BranchData {
                    ctor: arm.ctor,
                    names: self.store.add_names(&names),
                    body: arm.body,
                }
            })
            .collect();
        let range = self.store.add_branches(&branches);
        let id = self.store.add_match(MatchData {
            scrutinee,
            type_con,
            motive_name,
            motive,
            branches: range,
            default,
        });
        self.add(Term::Match(id))
    }

    /// A local function that may call itself. The telescope and the result
    /// stand where the `Fix` does; the body stands under the binders and then
    /// under the function itself, so in the body the function is index 0, the
    /// last binder is index 1, and the first binder is index `n` (m2.md A3).
    pub fn fix(
        &mut self,
        name: &str,
        binders: &[Binder],
        result: TermId,
        body: TermId,
        unfold: Unfold,
    ) -> TermId {
        self.fix_of_kind(name, FixKind::Function, binders, result, body, unfold)
    }

    /// The same, saying whether a `function` or a `loop` made it.
    pub fn fix_of_kind(
        &mut self,
        name: &str,
        kind: FixKind,
        binders: &[Binder],
        result: TermId,
        body: TermId,
        unfold: Unfold,
    ) -> TermId {
        let name = self.name(name);
        let telescope = self.telescope(binders);
        let id = self.store.add_fix(FixData {
            name,
            kind,
            telescope,
            result,
            body,
            unfold,
        });
        self.add(Term::Fix(id))
    }

    /// A closed natural number.
    pub fn nat_lit(&mut self, value: u64) -> TermId {
        self.big_nat_lit(BigUint::from(value))
    }

    /// A closed natural number that may be past `2^64`.
    pub fn big_nat_lit(&mut self, value: BigUint) -> TermId {
        let id = self.store.add_nat(value);
        self.add(Term::Nat(id))
    }

    /// A machine integer literal.
    pub fn u64_lit(&mut self, value: u64) -> TermId {
        self.add(Term::U64(value))
    }

    /// A string literal.
    pub fn str_lit(&mut self, text: &str) -> TermId {
        let id = self.store.add_str(text.as_bytes());
        self.add(Term::Str(id))
    }

    // ---- declarations ------------------------------------------------------

    /// Declares a definition with a body.
    pub fn define(&mut self, name: &str, ty: TermId, body: TermId) -> GlobalId {
        self.declare_global(name, ty, Some(body), Unfold::Transparent, GlobalKind::Def)
    }

    /// Declares an `axiom`: a type with no body, stuck when it is applied.
    pub fn axiom(&mut self, name: &str, ty: TermId) -> GlobalId {
        self.declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Axiom)
    }

    /// Declares a global of any kind.
    pub fn declare_global(
        &mut self,
        name: &str,
        ty: TermId,
        body: Option<TermId>,
        unfold: Unfold,
        kind: GlobalKind,
    ) -> GlobalId {
        let name = self.name(name);
        self.signature.add_global(GlobalDecl {
            name,
            ty,
            body,
            unfold,
            kind,
        })
    }

    /// Declares an inductive type former with no constructor yet.
    pub fn declare_type(&mut self, name: &str, params: &[Binder], indices: &[Binder]) -> TypeConId {
        let name = self.name(name);
        let params = self.telescope(params);
        let indices = self.telescope(indices);
        let level = self.level();
        self.signature.add_type_con(TypeConDecl {
            name,
            params,
            indices,
            level,
            ctors: Vec::new(),
        })
    }

    /// Declares the next constructor of a type former. A type the signature
    /// does not hold gives the id `0`, which prints as `<ctor #0>`.
    pub fn declare_ctor(
        &mut self,
        type_con: TypeConId,
        name: &str,
        fields: &[Binder],
        result_indices: &[TermId],
    ) -> CtorId {
        let name = self.name(name);
        let fields = self.telescope(fields);
        let result_indices = self.store.add_terms(result_indices);
        self.signature
            .add_ctor(CtorDecl {
                name,
                type_con,
                fields,
                result_indices,
                number: 0,
            })
            .unwrap_or(CtorId::new(0))
    }

    // ---- evaluation --------------------------------------------------------

    /// Moves the store and the signature into a context for evaluation, with
    /// no metavariable yet. The builder keeps its names, so a term of that
    /// context is printed with `print_in`. It makes no more terms afterwards:
    /// a test adds them through `Cx::store_mut`.
    pub fn take_cx(&mut self) -> Cx {
        let store = std::mem::take(&mut self.store);
        let signature = std::mem::take(&mut self.signature);
        Cx::new(store, signature, MetaStore::new())
    }

    /// A term of a context the builder handed out, in the surface syntax.
    pub fn print_in(&self, cx: &Cx, term: TermId) -> String {
        self.print_in_with(cx, term, PrintOptions::default())
    }

    /// The same, showing as much as `options` asks for.
    pub fn print_in_with(&self, cx: &Cx, term: TermId, options: PrintOptions) -> String {
        print_term_with(
            cx.store(),
            cx.signature(),
            &|name| self.text(name),
            term,
            options,
        )
    }

    // ---- ids that no declaration made --------------------------------------

    /// The id of a `Let` that was added to the store on its own.
    pub fn let_id(index: u32) -> LetId {
        LetId::new(index)
    }

    /// The id of a `match` that was added to the store on its own.
    pub fn match_id(index: u32) -> MatchId {
        MatchId::new(index)
    }

    /// The id of a `Fix` that was added to the store on its own.
    pub fn fix_id(index: u32) -> FixId {
        FixId::new(index)
    }

    /// An empty run, for a field that a test does not fill.
    pub fn no_terms() -> Range<TermId> {
        Range::empty()
    }
}
