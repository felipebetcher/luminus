//! A builder that makes core terms by hand, so that a test reads like the
//! program it stands for. It is behind the `testing` feature and never
//! compiled into the compiler.
//!
//! It holds a store, a signature and a table of names, gives every term it
//! makes the checker origin, and prints with the names it interned.

use std::collections::HashMap;

use num_bigint::BigUint;

use crate::eval::Cx;
use crate::ids::{Class, CtorId, FixId, GlobalId, Ix, LetId, LevelId, Mark};
use crate::ids::{MatchId, MetaId, Name, Origin, PlaceId, TelescopeId, TermId, TypeConId};
use crate::level::LevelGraph;
use crate::meta::MetaStore;
use crate::print::{PrintOptions, print_term_with};
use crate::signature::{CtorDecl, GlobalDecl, GlobalKind, Signature, TypeConDecl};
use crate::store::TermStore;
use crate::term::{
    Binder, BranchData, DecidedData, FixData, FixKind, LendKind, LetData, MatchData, PiClass,
    Place, Range, SortClass, Term, Unfold, Written,
};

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
        self.reserve_no_name();
        if let Some(&name) = self.names.get(text) {
            return name;
        }
        let name = Name(u32::try_from(self.texts.len()).unwrap_or(u32::MAX));
        self.texts.push(text.to_string());
        self.names.insert(text.to_string(), name);
        name
    }

    /// The name the checker gives what it makes and the source never writes,
    /// which prints as `_`.
    pub fn no_name(&mut self) -> Name {
        self.reserve_no_name();
        Name(0)
    }

    /// Keeps the first name for the checker's own, so that a binder the
    /// checker made and one the program wrote never share one.
    fn reserve_no_name(&mut self) {
        if self.texts.is_empty() {
            self.texts.push("_".to_string());
            self.names.insert("_".to_string(), Name(0));
        }
    }

    /// The text of a name. A name from another builder gives `?`.
    pub fn text(&self, name: Name) -> String {
        self.texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "?".to_string())
    }

    /// The next universe level. This builder builds no level graph, and a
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
        self.sort_of(SortClass::Any)
    }

    /// `Type` with a class, `* Type` for `SortClass::Many`, at a level of its
    /// own.
    pub fn sort_of(&mut self, class: SortClass) -> TermId {
        let level = self.level();
        self.add(Term::Sort(level, class))
    }

    /// One binder of a telescope, counted at `mark`.
    pub fn binder(&mut self, mark: Mark, name: &str, ty: TermId) -> Binder {
        self.written(Written::from_mark(mark), name, ty)
    }

    /// One binder of a telescope with this mark written at the head of its
    /// type.
    pub fn written(&mut self, written: Written, name: &str, ty: TermId) -> Binder {
        let name = self.name(name);
        Binder::new(name, ty, written, false)
    }

    /// One binder that owns its value out of the program: `tracked T`
    /// (`lang.md` 1.2).
    pub fn tracked(&mut self, name: &str, ty: TermId) -> Binder {
        self.written(Written::Tracked, name, ty)
    }

    /// One binder that a caller leaves out and the checker infers.
    pub fn implicit(&mut self, mark: Mark, name: &str, ty: TermId) -> Binder {
        let name = self.name(name);
        Binder::new(name, ty, Written::from_mark(mark), true)
    }

    /// A binder the checker made: it has no name the source writes, and it is
    /// counted at `mark`.
    pub fn made(&mut self, mark: Mark, ty: TermId) -> Binder {
        let name = self.no_name();
        Binder::new(name, ty, Written::from_mark(mark), false)
    }

    /// An erased binder, which is what most of the library writes.
    pub fn erased(&mut self, name: &str, ty: TermId) -> Binder {
        self.binder(Mark::Erased, name, ty)
    }

    /// A list of binders.
    pub fn telescope(&mut self, binders: &[Binder]) -> TelescopeId {
        self.store.add_telescope(binders)
    }

    /// A function type whose class comes from its result. The result is
    /// under all the binders.
    pub fn pi(&mut self, binders: &[Binder], result: TermId) -> TermId {
        self.pi_of(binders, result, PiClass::Computed)
    }

    /// A function type with the class it is given: `PiClass::Zero` is
    /// `0 function`.
    pub fn pi_of(&mut self, binders: &[Binder], result: TermId, class: PiClass) -> TermId {
        let telescope = self.telescope(binders);
        self.add(Term::Pi(telescope, result, class))
    }

    /// The type of a tracked function: it takes tokens and gives tokens,
    /// and emits no code (`lang.md` 2.5).
    pub fn tracked_pi(&mut self, binders: &[Binder], result: TermId) -> TermId {
        self.pi_of(binders, result, PiClass::Tracked)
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
        self.let_written(Written::None, name, ty, value, body)
    }

    /// A local binding with a mark written at the head of its type:
    /// `name: 0 T = value;`, `name: tracked T = value;` (`lang.md` 2.7).
    pub fn let_written(
        &mut self,
        written: Written,
        name: &str,
        ty: TermId,
        value: TermId,
        body: TermId,
    ) -> TermId {
        let name = self.name(name);
        let id = self.store.add_let(LetData {
            name,
            ty,
            written,
            twin_of: None,
            value,
            body,
        });
        self.add(Term::Let(id))
    }

    /// A binding that is the twin of `place`: the content of that cell from
    /// here on. The body is under it.
    pub fn twin_let(&mut self, place: Place, ty: TermId, value: TermId, body: TermId) -> TermId {
        let name = self.name("twin");
        let id = self.store.add_let(LetData {
            name,
            ty,
            written: Written::Ghost,
            twin_of: Some(place),
            value,
            body,
        });
        self.add(Term::Let(id))
    }

    /// An erased binder that is the twin of `place`.
    pub fn twin(&mut self, name: &str, ty: TermId, place: Place) -> Binder {
        Binder {
            twin_of: Some(place),
            ..self.written(Written::Ghost, name, ty)
        }
    }

    // ---- places and the memory terms -------------------------------------

    /// A place, stored so that a term or a larger place can name it.
    pub fn place(&mut self, place: Place) -> PlaceId {
        self.store.add_place(place)
    }

    /// The cell of the local or parameter at `ix`.
    pub fn cell(&mut self, ix: u32) -> PlaceId {
        self.place(Place::Cell(Ix(ix)))
    }

    /// The abstract place the variable at `ix` of type `Place` stands for.
    pub fn abstract_place(&mut self, ix: u32) -> PlaceId {
        self.place(Place::Abstract(Ix(ix)))
    }

    /// The cell the pointer in `pointer` points to.
    pub fn val_place(&mut self, pointer: PlaceId) -> PlaceId {
        self.place(Place::Val(pointer))
    }

    /// The field of that number of the record in `base`.
    pub fn proj_place(&mut self, base: PlaceId, field: u32, name: &str) -> PlaceId {
        let name = self.name(name);
        self.place(Place::Proj(base, field, name))
    }

    /// The cell at `index` of the array in `base`.
    pub fn index_place(&mut self, base: PlaceId, index: TermId) -> PlaceId {
        self.place(Place::Index(base, index))
    }

    /// The concrete place `place` as a term of `Place`.
    pub fn place_term(&mut self, place: PlaceId) -> TermId {
        self.add(Term::Place(place))
    }

    /// `[elem; len]` as a type.
    pub fn array(&mut self, elem: TermId, len: TermId) -> TermId {
        self.add(Term::Array(elem, len))
    }

    /// `ref ty` over the cell at `place`.
    pub fn ref_ty(&mut self, ty: TermId, place: PlaceId) -> TermId {
        self.add(Term::Ref(ty, place))
    }

    /// `mut ty` over the cell at `place`.
    pub fn mut_ty(&mut self, ty: TermId, place: PlaceId) -> TermId {
        self.add(Term::Mut(ty, place))
    }

    /// `ref place` or `mut place` as a value.
    pub fn lend(&mut self, kind: LendKind, place: PlaceId) -> TermId {
        self.add(Term::Lend(kind, place))
    }

    /// A runtime read of the cell at `place`.
    pub fn read(&mut self, place: PlaceId) -> TermId {
        self.add(Term::Read(place))
    }

    /// A write of `value` into the cell at `place`.
    pub fn write(&mut self, place: PlaceId, value: TermId) -> TermId {
        self.add(Term::Write(place, value))
    }

    /// The content of the cell the pointer in `pointer` points to.
    pub fn val(&mut self, pointer: PlaceId) -> TermId {
        self.add(Term::Val(pointer))
    }

    /// `[items]` with elements of type `elem`.
    pub fn list(&mut self, elem: TermId, items: &[TermId]) -> TermId {
        let range = self.store.add_terms(items);
        self.add(Term::List(elem, range))
    }

    /// `[item; count]` with elements of type `elem`.
    pub fn repeat(&mut self, elem: TermId, item: TermId, count: TermId) -> TermId {
        self.add(Term::Repeat(elem, item, count))
    }

    /// `const written`, with the value form it computes to.
    pub fn const_of(&mut self, written: TermId, value: TermId) -> TermId {
        self.add(Term::Const(written, value))
    }

    /// A tuple type whose class comes from its fields.
    pub fn tuple_ty(&mut self, binders: &[Binder]) -> TermId {
        self.tuple_ty_of(binders, None)
    }

    /// A tuple type with the class written in front of it, when one is.
    pub fn tuple_ty_of(&mut self, binders: &[Binder], class: Option<Class>) -> TermId {
        let telescope = self.telescope(binders);
        self.add(Term::TupleTy(telescope, class))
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
                    hypotheses: self.store.add_telescope(&[]),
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

    /// The same `match` with one branch given hypotheses: erased binders in
    /// scope in its body after the fields, so the body stands under them
    /// too. A term that is not a `match`, or a branch that is not there,
    /// comes back as it was.
    pub fn with_hypotheses(&mut self, term: TermId, branch: usize, binders: &[Binder]) -> TermId {
        let Some(Term::Match(id)) = self.store.term(term) else {
            return term;
        };
        let Some(data) = self.store.match_data(id) else {
            return term;
        };
        let mut branches = self.store.branches(data.branches).to_vec();
        let hypotheses = self.telescope(binders);
        match branches.get_mut(branch) {
            Some(found) => found.hypotheses = hypotheses,
            None => return term,
        }
        let range = self.store.add_branches(&branches);
        let made = self.store.add_match(MatchData {
            branches: range,
            ..data
        });
        self.add(Term::Match(made))
    }

    /// A local function that may call itself. The telescope and the result
    /// stand where the `Fix` does; the body stands under the binders and then
    /// under the function itself, so in the body the function is index 0, the
    /// last binder is index 1, and the first binder is index `n`.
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

    /// A hole the checker decided, with no certificate behind it, as
    /// `OpenHoles` makes one. The goal has to be a closed type.
    pub fn decided(&mut self, goal: TermId) -> TermId {
        let id = self.store.add_decided(DecidedData {
            goal,
            hypotheses: Range::empty(),
            certificate: None,
        });
        self.add(Term::Decided(id))
    }

    // ---- declarations ------------------------------------------------------

    /// Declares a definition with a body.
    pub fn define(&mut self, name: &str, ty: TermId, body: TermId) -> GlobalId {
        self.declare_global(name, ty, Some(body), Unfold::Transparent, GlobalKind::Def)
    }

    /// Declares an `extern`: a type with no body, stuck when it is applied.
    pub fn declare(&mut self, name: &str, ty: TermId) -> GlobalId {
        self.declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Extern)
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

    /// Declares an inductive type former with no constructor yet, whose
    /// class comes from its fields.
    pub fn declare_type(&mut self, name: &str, params: &[Binder], indices: &[Binder]) -> TypeConId {
        self.declare_type_of(name, params, indices, None)
    }

    /// The same, with the class written in front of `type`, when one is.
    pub fn declare_type_of(
        &mut self,
        name: &str,
        params: &[Binder],
        indices: &[Binder],
        class: Option<Class>,
    ) -> TypeConId {
        let name = self.name(name);
        let params = self.telescope(params);
        let indices = self.telescope(indices);
        let level = self.level();
        self.signature.add_type_con(TypeConDecl {
            name,
            params,
            indices,
            level,
            class,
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

    // ---- levels ------------------------------------------------------------

    /// A level graph that holds every level this builder has handed out, in
    /// the same order, so that the `LevelId` of a `Sort` it made is one the
    /// graph knows. Call it after the last term, since a level made later is
    /// not in it.
    pub fn level_graph(&self) -> LevelGraph {
        let mut graph = LevelGraph::new();
        for _ in 0..self.levels {
            graph.fresh();
        }
        graph
    }
}

// ---- a fixture --------------------------------------------------------------

/// The pieces of `prelude.lus` that the tests of the core are written
/// against: `Nat` with `zero` and `succ`, `add`, and a `Pair` with one
/// constructor, on which a field path is allowed (`lang.md` 2.10).
///
/// With `binary` the checker knows them by name, so the rules of `lang.md`
/// 2.11 fire; without it they are ordinary definitions and the same programs
/// compute on `zero` and `succ`.
pub struct Prelude {
    /// The builder that made them. It makes more terms, and it prints.
    pub b: Builder,
    /// `Nat`.
    pub nat: TypeConId,
    /// The term `Nat`, to write a type with.
    pub nat_ty: TermId,
    /// `zero`.
    pub zero: CtorId,
    /// `succ`.
    pub succ: CtorId,
    /// `add`, a global whose value is a local function that calls itself.
    pub add: GlobalId,
    /// `Pair(A, B)`.
    pub pair: TypeConId,
    /// `pair(first, second)`, the one constructor of `Pair`.
    pub pair_of: CtorId,
}

impl Prelude {
    /// The fixture, with the builtins set when `binary` asks for it.
    pub fn new(binary: bool) -> Prelude {
        let mut b = Builder::new();

        // Nat = type Nat { zero; succ(* pred: Nat); };
        let nat = b.declare_type("Nat", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let pred = b.binder(Mark::Many, "pred", nat_ty);
        let succ = b.declare_ctor(nat, "succ", &[pred], &[]);

        let add = define_add(&mut b, nat, zero, succ, nat_ty);

        // Pair = type Pair(A: Type, B: Type) { pair(first: A, second: B); };
        let sort = b.sort();
        let a_param = b.erased("A", sort);
        let sort = b.sort();
        let b_param = b.erased("B", sort);
        let pair = b.declare_type("Pair", &[a_param, b_param], &[]);
        // The fields stand under the parameters: `A` is index 1 under [A, B],
        // and `B` is index 1 again under [A, B, first].
        let a_var = b.var(1);
        let first = b.binder(Mark::Many, "first", a_var);
        let b_var = b.var(1);
        let second = b.binder(Mark::Many, "second", b_var);
        let pair_of = b.declare_ctor(pair, "pair", &[first, second], &[]);

        if binary {
            let builtins = b.signature.builtins_mut();
            builtins.nat = Some(nat);
            builtins.zero = Some(zero);
            builtins.succ = Some(succ);
            builtins.add = Some(add);
        }

        Prelude {
            b,
            nat,
            nat_ty,
            zero,
            succ,
            add,
            pair,
            pair_of,
        }
    }

    /// `succ(succ(...zero))`, the number written out.
    pub fn unary(&mut self, value: u64) -> TermId {
        let mut term = self.b.ctor(self.zero);
        for _ in 0..value {
            let head = self.b.ctor(self.succ);
            term = self.b.app(head, &[term]);
        }
        term
    }

    /// A call of a global with every argument.
    pub fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        let head = self.b.global(global);
        self.b.app(head, args)
    }

    /// `succ(term)`.
    pub fn successor(&mut self, term: TermId) -> TermId {
        let head = self.b.ctor(self.succ);
        self.b.app(head, &[term])
    }
}

/// `add` as `prelude.lus` writes it: a global whose value is a local function
/// that calls itself. The de Bruijn indices only make sense read together.
fn define_add(
    b: &mut Builder,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    nat_ty: TermId,
) -> GlobalId {
    let a = b.binder(Mark::Many, "a", nat_ty);
    let second = b.binder(Mark::Many, "b", nat_ty);
    let ty = b.pi(&[a, second], nat_ty);
    // Inside the body the scope is [a, b, add]: the body stands under the
    // binders and then the function, which is index 0.
    let scrutinee = b.var(2);
    let zero_body = b.var(1);
    // succ(a1) => succ(add(a1, b)); the scope is [a, b, add, a1].
    let itself = b.var(1);
    let a1 = b.var(0);
    let b_in_branch = b.var(2);
    let recursive = b.app(itself, &[a1, b_in_branch]);
    let head = b.ctor(succ);
    let succ_body = b.app(head, &[recursive]);
    let body = b.match_on(
        scrutinee,
        nat,
        nat_ty,
        &[(zero, zero_body), (succ, succ_body)],
    );
    let value = b.fix("add", &[a, second], nat_ty, body, Unfold::Transparent);
    b.define("add", ty, value)
}

/// The declarations of `prelude.lus` and `memory.lus` that the memory terms
/// are read against, each known to the checker by its name: `Nat`, `u64: *
/// Type`, `Heap: 1 Type`, `Region` with `heap` and `static`, `Whole` with
/// `whole`, `Place`, `Ptr(T, id, whole, alloc)` with its allocation as a
/// fourth parameter, `Str`, `List(T)`, `Content(T)`, and `replicate` and
/// `contents` as externs, so that a call of either stays as it is written.
pub struct Memory {
    /// The builder the declarations live in.
    pub b: Builder,
    /// `Nat`, applied to nothing.
    pub nat_ty: TermId,
    /// `u64`, of class `*`.
    pub u64_ty: TermId,
    /// `Heap`, of class `1`.
    pub heap_ty: TermId,
    /// `Region`.
    pub region_ty: TermId,
    /// The region `heap`.
    pub heap: GlobalId,
    /// The region `static`.
    pub static_region: GlobalId,
    /// `whole`, the one value of `Whole` a test writes.
    pub whole: GlobalId,
    /// `Place`, the type of an allocation or a lent cell.
    pub place_ty: TermId,
    /// `Ptr`.
    pub ptr: GlobalId,
    /// `Str`.
    pub str_type: GlobalId,
    /// `List`.
    pub list: TypeConId,
    /// `.Nil`.
    pub nil: CtorId,
    /// `.Cons(head, tail)`.
    pub cons: CtorId,
    /// `Content`.
    pub cell: TypeConId,
    /// `.Uninit`.
    pub uninit: CtorId,
    /// `.Init(value)`.
    pub init: CtorId,
    /// `replicate(T, count, item)`.
    pub replicate: GlobalId,
    /// `contents(T, items)`.
    pub cells: GlobalId,
}

impl Default for Memory {
    fn default() -> Self {
        Memory::new()
    }
}

impl Memory {
    /// The fixture, with every builtin set.
    pub fn new() -> Memory {
        let mut b = Builder::new();
        // Nat = type Nat { Zero; Succ(pred: Nat); };
        let nat = b.declare_type("Nat", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "Zero", &[], &[]);
        let pred = b.binder(Mark::Many, "pred", nat_ty);
        let succ = b.declare_ctor(nat, "Succ", &[pred], &[]);

        let many = b.sort_of(SortClass::Many);
        let u64_id = b.declare_global("u64", many, None, Unfold::Transparent, GlobalKind::Extern);
        let u64_ty = b.global(u64_id);
        let one = b.sort_of(SortClass::One);
        let heap_id = b.declare("Heap", one);
        let heap_ty = b.global(heap_id);
        let zero_sort = b.sort_of(SortClass::Zero);
        let region_id = b.declare("Region", zero_sort);
        let region_ty = b.global(region_id);
        let heap = b.declare("heap", region_ty);
        let static_region = b.declare("static", region_ty);
        let zero_sort = b.sort_of(SortClass::Zero);
        let whole_id = b.declare("Whole", zero_sort);
        let whole_ty = b.global(whole_id);
        let whole = b.declare("whole", whole_ty);
        let zero_sort = b.sort_of(SortClass::Zero);
        let place_id = b.declare("Place", zero_sort);
        let place_ty = b.global(place_id);

        // Ptr: function (T: 1 Type, id: Region, whole: Whole, alloc: Place) -> 1 Type
        let item = b.sort_of(SortClass::One);
        let t = b.erased("T", item);
        let id = b.erased("id", region_ty);
        let w = b.erased("whole", whole_ty);
        let no_name = b.no_name();
        let alloc = Binder::new(no_name, place_ty, Written::Ghost, true);
        let owned = b.sort_of(SortClass::One);
        let ptr_ty = b.pi(&[t, id, w, alloc], owned);
        let ptr = b.declare_global("Ptr", ptr_ty, None, Unfold::Transparent, GlobalKind::Extern);
        let many = b.sort_of(SortClass::Many);
        let str_type = b.declare_global("Str", many, None, Unfold::Transparent, GlobalKind::Extern);

        // List = 0 type (T: Type) { Nil; Cons(head: T, tail: List(T)); };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let list = b.declare_type("List", &[t], &[]);
        let nil = b.declare_ctor(list, "Nil", &[], &[]);
        let head_ty = b.var(0);
        let head = b.binder(Mark::Many, "head", head_ty);
        let list_head = b.type_con(list);
        let elem = b.var(1);
        let tail_ty = b.app(list_head, &[elem]);
        let tail = b.binder(Mark::Many, "tail", tail_ty);
        let cons = b.declare_ctor(list, "Cons", &[head, tail], &[]);

        // Cell = 0 type (T: Type) { Uninit; Init(value: T); };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let cell = b.declare_type("Content", &[t], &[]);
        let uninit = b.declare_ctor(cell, "Uninit", &[], &[]);
        let value_ty = b.var(0);
        let value = b.binder(Mark::Many, "value", value_ty);
        let init = b.declare_ctor(cell, "Init", &[value], &[]);

        // replicate: function (T: Type, count: Nat, item: T) -> List(T)
        let sort = b.sort();
        let t = b.implicit(Mark::Erased, "T", sort);
        let count = b.binder(Mark::Many, "count", nat_ty);
        let item_ty = b.var(1);
        let item = b.binder(Mark::Many, "item", item_ty);
        let list_head = b.type_con(list);
        let elem = b.var(2);
        let result = b.app(list_head, &[elem]);
        let replicate_ty = b.pi(&[t, count, item], result);
        let replicate = b.declare("replicate", replicate_ty);

        // cells: function (T: Type, items: List(T)) -> List(Content(T))
        let sort = b.sort();
        let t = b.implicit(Mark::Erased, "T", sort);
        let list_head = b.type_con(list);
        let elem = b.var(0);
        let items_ty = b.app(list_head, &[elem]);
        let items = b.binder(Mark::Many, "items", items_ty);
        let cell_head = b.type_con(cell);
        let elem = b.var(1);
        let cell_of = b.app(cell_head, &[elem]);
        let list_head = b.type_con(list);
        let result = b.app(list_head, &[cell_of]);
        let cells_ty = b.pi(&[t, items], result);
        let cells = b.declare("cells", cells_ty);

        let builtins = b.signature.builtins_mut();
        builtins.nat = Some(nat);
        builtins.zero = Some(zero);
        builtins.succ = Some(succ);
        builtins.u64_type = Some(u64_id);
        builtins.ptr = Some(ptr);
        builtins.static_region = Some(static_region);
        builtins.heap = Some(heap);
        builtins.place = Some(place_id);
        builtins.str_type = Some(str_type);
        builtins.list = Some(list);
        builtins.nil = Some(nil);
        builtins.cons = Some(cons);
        builtins.content = Some(cell);
        builtins.uninit = Some(uninit);
        builtins.init = Some(init);
        builtins.replicate = Some(replicate);
        builtins.contents = Some(cells);

        Memory {
            b,
            nat_ty,
            u64_ty,
            heap_ty,
            region_ty,
            heap,
            static_region,
            whole,
            place_ty,
            ptr,
            str_type,
            list,
            nil,
            cons,
            cell,
            uninit,
            init,
            replicate,
            cells,
        }
    }

    /// `Ptr(elem, region, whole, alloc)`: a pointer into `region` of the
    /// allocation `alloc`, a term of type `Place`.
    pub fn ptr_of(&mut self, elem: TermId, region: GlobalId, alloc: TermId) -> TermId {
        let head = self.b.global(self.ptr);
        let region = self.b.global(region);
        let whole = self.b.global(self.whole);
        self.b.app(head, &[elem, region, whole, alloc])
    }

    /// `Content(elem)`.
    pub fn cell_of(&mut self, elem: TermId) -> TermId {
        let head = self.b.type_con(self.cell);
        self.b.app(head, &[elem])
    }

    /// `List(elem)`.
    pub fn list_of(&mut self, elem: TermId) -> TermId {
        let head = self.b.type_con(self.list);
        self.b.app(head, &[elem])
    }

    /// `.Init(value)` at `Content(elem)`.
    pub fn init_of(&mut self, elem: TermId, value: TermId) -> TermId {
        let head = self.b.ctor(self.init);
        self.b.app(head, &[elem, value])
    }

    /// `.Uninit` at `Content(elem)`.
    pub fn uninit_of(&mut self, elem: TermId) -> TermId {
        let head = self.b.ctor(self.uninit);
        self.b.app(head, &[elem])
    }

    /// The list of `items` at `List(elem)`, written with its constructors.
    pub fn list_ctors(&mut self, elem: TermId, items: &[TermId]) -> TermId {
        let nil = self.b.ctor(self.nil);
        let mut list = self.b.app(nil, &[elem]);
        for item in items.iter().rev() {
            let cons = self.b.ctor(self.cons);
            list = self.b.app(cons, &[elem, *item, list]);
        }
        list
    }

    /// `replicate(elem, count, item)`.
    pub fn replicate_of(&mut self, elem: TermId, count: TermId, item: TermId) -> TermId {
        let head = self.b.global(self.replicate);
        self.b.app(head, &[elem, count, item])
    }

    /// `contents(elem, items)`.
    pub fn cells_of(&mut self, elem: TermId, items: TermId) -> TermId {
        let head = self.b.global(self.cells);
        self.b.app(head, &[elem, items])
    }
}

/// The declarations the tests of the four classes are written against
/// (`lang.md` 1.1): a type of each class, the types that hold them, and
/// functions of each kind.
pub struct Tokens {
    /// The builder the declarations live in.
    pub b: Builder,
    /// `u64`, declared `* Type`.
    pub u64_ty: TermId,
    /// `Thread`, declared `1 Type`: a resource.
    pub thread_ty: TermId,
    /// `Heap`, declared `tracked Type`: a token.
    pub heap_ty: TermId,
    /// `Fact`, declared `0 Type`.
    pub fact_ty: TermId,
    /// `Option = type (T: Type) { None, Some(value: T) }`: two constructors
    /// that a tag tells apart.
    pub option: TypeConId,
    /// `.None`.
    pub none: CtorId,
    /// `.Some(value)`.
    pub some: CtorId,
    /// `List = 0 type (T: Type) { Nil, Cons(head: T, tail: List(T)) }`.
    pub list: TypeConId,
    /// `.Nil`.
    pub nil: CtorId,
    /// `.Cons(head, tail)`.
    pub cons: CtorId,
    /// `Entry = type { Entry(at: u64, access: Heap) }`: bytes and a token,
    /// of class `1`.
    pub entry: TypeConId,
    /// `.Entry(at, access)`.
    pub entry_of: CtorId,
    /// `Entry`, applied to nothing.
    pub entry_ty: TermId,
    /// `Holds = type { Holds(access: Heap, fact: Fact) }`: a token and a
    /// fact under one constructor, of class `tracked`.
    pub holds: TypeConId,
    /// `.Holds(access, fact)`.
    pub holds_of: CtorId,
    /// `Holds`, applied to nothing.
    pub holds_ty: TermId,
    /// `extern spend: function (heap: Heap) -> u64`: it runs and takes a
    /// token.
    pub spend: GlobalId,
    /// `extern renew: tracked function (heap: Heap, at: u64) -> Heap`: it
    /// takes a token and gives one, and only mentions `at`.
    pub renew: GlobalId,
    /// `extern join: tracked function (left: Heap, right: Heap) -> Heap`.
    pub join: GlobalId,
    /// `extern plus: function (a: u64, b: u64) -> u64`.
    pub plus: GlobalId,
}

impl Default for Tokens {
    fn default() -> Self {
        Tokens::new()
    }
}

impl Tokens {
    /// The fixture.
    pub fn new() -> Tokens {
        let mut b = Builder::new();
        let many = b.sort_of(SortClass::Many);
        let u64_id = b.declare("u64", many);
        let u64_ty = b.global(u64_id);
        b.signature.builtins_mut().u64_type = Some(u64_id);
        let one = b.sort_of(SortClass::One);
        let thread_id = b.declare("Thread", one);
        let thread_ty = b.global(thread_id);
        let tracked = b.sort_of(SortClass::Tracked);
        let heap_id = b.declare("Heap", tracked);
        let heap_ty = b.global(heap_id);
        let zero = b.sort_of(SortClass::Zero);
        let fact_id = b.declare("Fact", zero);
        let fact_ty = b.global(fact_id);

        // Option = type (T: Type) { None, Some(value: T) };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let option = b.declare_type("Option", &[t], &[]);
        let none = b.declare_ctor(option, "None", &[], &[]);
        let t_var = b.var(0);
        let value = b.written(Written::None, "value", t_var);
        let some = b.declare_ctor(option, "Some", &[value], &[]);

        // List = 0 type (T: Type) { Nil, Cons(head: T, tail: List(T)) };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let list = b.declare_type_of("List", &[t], &[], Some(Class::Zero));
        let nil = b.declare_ctor(list, "Nil", &[], &[]);
        let head_ty = b.var(0);
        let head = b.written(Written::None, "head", head_ty);
        let list_head = b.type_con(list);
        let elem = b.var(1);
        let tail_ty = b.app(list_head, &[elem]);
        let tail = b.written(Written::None, "tail", tail_ty);
        let cons = b.declare_ctor(list, "Cons", &[head, tail], &[]);

        // Entry = type { Entry(at: u64, access: Heap) };
        let entry = b.declare_type("Entry", &[], &[]);
        let entry_ty = b.type_con(entry);
        let at = b.written(Written::None, "at", u64_ty);
        let access = b.written(Written::None, "access", heap_ty);
        let entry_of = b.declare_ctor(entry, "Entry", &[at, access], &[]);

        // Holds = type { Holds(access: Heap, fact: Fact) };
        let holds = b.declare_type("Holds", &[], &[]);
        let holds_ty = b.type_con(holds);
        let access = b.written(Written::None, "access", heap_ty);
        let fact = b.written(Written::None, "fact", fact_ty);
        let holds_of = b.declare_ctor(holds, "Holds", &[access, fact], &[]);

        let heap = b.written(Written::None, "heap", heap_ty);
        let ty = b.pi(&[heap], u64_ty);
        let spend = b.declare("spend", ty);

        let heap = b.written(Written::None, "heap", heap_ty);
        let at = b.written(Written::None, "at", u64_ty);
        let ty = b.tracked_pi(&[heap, at], heap_ty);
        let renew = b.declare("renew", ty);

        let left = b.written(Written::None, "left", heap_ty);
        let right = b.written(Written::None, "right", heap_ty);
        let ty = b.tracked_pi(&[left, right], heap_ty);
        let join = b.declare("join", ty);

        let left = b.written(Written::None, "a", u64_ty);
        let right = b.written(Written::None, "b", u64_ty);
        let ty = b.pi(&[left, right], u64_ty);
        let plus = b.declare("plus", ty);

        Tokens {
            b,
            u64_ty,
            thread_ty,
            heap_ty,
            fact_ty,
            option,
            none,
            some,
            list,
            nil,
            cons,
            entry,
            entry_of,
            entry_ty,
            holds,
            holds_of,
            holds_ty,
            spend,
            renew,
            join,
            plus,
        }
    }

    /// `Option(elem)`.
    pub fn option_of(&mut self, elem: TermId) -> TermId {
        let head = self.b.type_con(self.option);
        self.b.app(head, &[elem])
    }

    /// `List(elem)`.
    pub fn list_of(&mut self, elem: TermId) -> TermId {
        let head = self.b.type_con(self.list);
        self.b.app(head, &[elem])
    }

    /// A call of a global with every argument.
    pub fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        let head = self.b.global(global);
        self.b.app(head, args)
    }
}
