//! A builder that makes core terms by hand, so that a test reads like the
//! program it stands for. It is behind the `testing` feature and never
//! compiled into the compiler.
//!
//! It holds a store, a signature and a table of names, gives every term it
//! makes the checker origin, and prints with the names it interned.

use num_bigint::BigUint;

use crate::count;
use crate::eval::Cx;
use crate::level::LevelGraph;
use crate::meta::MetaStore;
use crate::print::{PrintOptions, print_term_with};
use crate::region::Region;
use lus_term::ids::{Class, CtorId, FixId, GlobalId, IdMap, Ix, LetId, LevelId, Mark};
use lus_term::ids::{MatchId, MetaId, Name, Origin, TelescopeId, TermId, TypeConId};
use lus_term::integer::IntegerType;
use lus_term::library::Found;
use lus_term::library::Known;
use lus_term::signature::{CtorDecl, GlobalDecl, GlobalKind, Signature, TypeConDecl};
use lus_term::store::TermStore;
use lus_term::term::{
    Binder, BranchData, DecidedData, FixData, FixKind, Form, LetData, MatchData, PiClass, Range,
    SortClass, Step, Term, Unfold, Written,
};

/// The map of ids of one run into itself: each id stands for itself.
pub struct Same;

impl lus_term::ids::Relocate for Same {
    fn global(&mut self, id: GlobalId) -> Option<GlobalId> {
        Some(id)
    }
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
        Some(id)
    }
    fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
        Some(id)
    }
    fn level(&mut self, id: LevelId) -> Option<LevelId> {
        Some(id)
    }
    fn term(&mut self, id: TermId) -> Option<TermId> {
        Some(id)
    }
    fn telescope(&mut self, id: TelescopeId) -> Option<TelescopeId> {
        Some(id)
    }
    fn let_id(&mut self, id: LetId) -> Option<LetId> {
        Some(id)
    }
    fn match_id(&mut self, id: MatchId) -> Option<MatchId> {
        Some(id)
    }
    fn fix(&mut self, id: FixId) -> Option<FixId> {
        Some(id)
    }
    fn decided(&mut self, id: lus_term::ids::DecidedId) -> Option<lus_term::ids::DecidedId> {
        Some(id)
    }
}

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
    names: IdMap<String, Name>,
    levels: u32,
}

impl Builder {
    /// A builder that holds nothing but the name of the value of a
    /// some-type, which the core tells one by (`lang.md` 2.13).
    pub fn new() -> Self {
        let mut builder = Builder::default();
        let value = builder.name(lus_term::term::SOME_VALUE);
        builder.signature.set_some_value(value);
        builder
    }

    // ---- names -------------------------------------------------------------

    /// The name of `text`, the same one on every call with the same text.
    pub fn name(&mut self, text: &str) -> Name {
        self.reserve_no_name();
        if let Some(&name) = self.names.get(text) {
            return name;
        }
        let name = Name(count(self.texts.len()));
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

    /// A definition, an `external` or an `axiom`.
    pub fn global(&mut self, id: GlobalId) -> TermId {
        self.add(Term::own_global(id))
    }

    /// An inductive type former.
    pub fn type_con(&mut self, id: TypeConId) -> TermId {
        self.add(Term::own_type_con(id))
    }

    /// A constructor.
    pub fn ctor(&mut self, id: CtorId) -> TermId {
        self.add(Term::own_ctor(id))
    }

    /// An unknown, by its number.
    pub fn meta(&mut self, number: u32) -> TermId {
        self.add(Term::Meta(MetaId::new(number)))
    }

    /// `Type`, at a level of its own.
    pub fn sort(&mut self) -> TermId {
        self.sort_of(SortClass::Any)
    }

    /// `Type` with a class, `free Type` for `SortClass::Many`, at a level of its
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
    /// `ghost function`.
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
    /// `name: ghost T = value;`, `name: tracked T = value;` (`lang.md` 2.7).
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
            value,
            body,
        });
        self.add(Term::Let(id))
    }

    // ---- arrays and the built-in forms of memory -------------------------

    /// `[elem; count]` as a type.
    pub fn array(&mut self, elem: TermId, len: TermId) -> TermId {
        self.add(Term::Array(elem, len))
    }

    // ---- the built-in forms of memory ----------------------------------------

    /// A built-in form of memory (`lang.md` 2.10).
    pub fn form(&mut self, form: Form) -> TermId {
        let id = self.store.add_form(form);
        self.add(Term::Form(id))
    }

    /// The part `numerator/denominator`: its spelling, after
    /// [`Builder::parts`].
    pub fn part(&mut self, numerator: u64, denominator: u64) -> TermId {
        let builtins = *self.signature.builtins();
        crate::part::literal(
            &mut self.store,
            &builtins,
            &BigUint::from(numerator),
            &BigUint::from(denominator),
            Origin::CHECKER,
        )
        .unwrap_or_else(|| panic!("the part {numerator}/{denominator} needs `parts` first"))
    }

    /// `Part` and `Above` of `memory.lus`, as data over `natural`
    /// (`lang.md` 2.10), with the builtins of their constructors set:
    ///
    /// ```text
    /// Above = ghost type { Last(n: Natural), More(n: Natural, rest: Self) };
    /// Part = ghost type { Whole(n: Natural), Fraction(whole: Natural, rest: Above) };
    /// ```
    pub fn parts(&mut self, nat: TermId) -> TypeConId {
        let above = self.declare_type_of("Above", &[], &[], Some(Class::Zero));
        let n = self.written(Written::None, "n", nat);
        let last = self.declare_ctor(above, "Last", &[n], &[]);
        let above_ty = self.type_con(above);
        let n = self.written(Written::None, "n", nat);
        let rest = self.written(Written::None, "rest", above_ty);
        let more = self.declare_ctor(above, "More", &[n, rest], &[]);
        let part = self.declare_type_of("Part", &[], &[], Some(Class::Zero));
        let n = self.written(Written::None, "n", nat);
        let whole = self.declare_ctor(part, "Whole", &[n], &[]);
        let w = self.written(Written::None, "whole", nat);
        let rest = self.written(Written::None, "rest", above_ty);
        let frac = self.declare_ctor(part, "Fraction", &[w, rest], &[]);
        let builtins = self.signature.builtins_mut();
        builtins.set(Known::MemoryPart, Found::Type(part));
        builtins.set(Known::MemoryPartWhole, Found::Ctor(whole));
        builtins.set(Known::MemoryPartFraction, Found::Ctor(frac));
        builtins.set(Known::MemoryAbove, Found::Type(above));
        builtins.set(Known::MemoryAboveLast, Found::Ctor(last));
        builtins.set(Known::MemoryAboveMore, Found::Ctor(more));
        part
    }

    /// The part 1, the whole.
    pub fn whole(&mut self) -> TermId {
        self.part(1, 1)
    }

    /// The cell of a local of type `ty`: what a binding binds to have the
    /// address, the access and the frame mark of the cell in its body.
    pub fn cell_of(&mut self, ty: TermId) -> TermId {
        self.form(Form::Cell(ty))
    }

    /// The type of the frame mark of the cell at `at`.
    pub fn frame_ty(&mut self, at: TermId) -> TermId {
        self.form(Form::Frame(at))
    }

    /// The end of a cell: its frame mark and the access to it.
    pub fn end(&mut self, frame: TermId, access: TermId) -> TermId {
        self.form(Form::End(frame, access))
    }

    /// The address of the field of that number of the record at `at`.
    pub fn field_ref(&mut self, at: TermId, field: u32, name: &str) -> TermId {
        let name = self.name(name);
        self.form(Form::Field(at, field, name))
    }

    /// The cut by field of an access to a record.
    pub fn cut(&mut self, access: TermId) -> TermId {
        self.form(Form::Cut(access))
    }

    /// The mend of an access to a record that holds `content`, from its
    /// shell and what stands for each field that is not erased.
    pub fn mend(&mut self, content: TermId, shell: TermId, fields: &[TermId]) -> TermId {
        let mut parts = vec![shell];
        parts.extend_from_slice(fields);
        let parts = self.store.add_terms(&parts);
        self.form(Form::Mend(content, parts))
    }

    /// The bytes of a string literal, a `Text`.
    pub fn str_bytes(&mut self, text: &str) -> TermId {
        let id = self.store.add_str(text.as_bytes());
        self.form(Form::Bytes(id))
    }

    /// The fact `Frozen` that holds of a string literal.
    pub fn str_frozen(&mut self, text: &str) -> TermId {
        let id = self.store.add_str(text.as_bytes());
        self.form(Form::Frozen(id))
    }

    /// `.pointer` of the constant `global`: the address of its value in static
    /// data.
    pub fn constant_ref(&mut self, global: GlobalId) -> TermId {
        self.form(Form::ConstantRef(global))
    }

    /// The fact `Frozen` that holds of the address of the constant `global`.
    pub fn constant_frozen(&mut self, global: GlobalId) -> TermId {
        self.form(Form::ConstantFrozen(global))
    }

    /// `.pointer` of a closed value of type `ty`: its address in read-only
    /// static data.
    pub fn value_ref(&mut self, ty: TermId, value: TermId) -> TermId {
        self.form(Form::ValueRef(ty, value))
    }

    /// The fact `Frozen` that holds of the address of a closed value of
    /// type `ty`.
    pub fn value_frozen(&mut self, ty: TermId, value: TermId) -> TermId {
        self.form(Form::ValueFrozen(ty, value))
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

    /// `constant written`, with the value form it computes to.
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
                    trace: lus_term::term::Range::empty(),
                    ctor: arm.ctor,
                    names: self.store.add_names(&names),
                    hypotheses: self.store.add_telescope(&[]),
                    body: arm.body,
                }
            })
            .collect();
        let range = self.store.add_branches(&branches);
        let id = self.store.add_match(MatchData {
            omitted: lus_term::term::Range::empty(),
            scrutinee,
            type_con,
            motive_name,
            motive,
            branches: range,
            default,
            place: None,
            of: None,
            respects: None,
        });
        self.add(Term::Match(id))
    }

    /// The same `match` keeping `of` as the type its scrutinee was checked
    /// at, as the elaborator keeps it for a claim and for a type of one
    /// constructor with no field (`lang.md` 1.5, 2.3). A term that is not a
    /// `match` comes back as it was.
    pub fn with_of(&mut self, term: TermId, of: TermId) -> TermId {
        let Some(Term::Match(id)) = self.store.term(term) else {
            return term;
        };
        let Some(data) = self.store.match_data(id) else {
            return term;
        };
        let made = self.store.add_match(MatchData {
            of: Some(of),
            ..data
        });
        self.add(Term::Match(made))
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

    /// The same `match` with the trace of index unification of its branch at
    /// `branch` replaced by `steps` (`lang.md` 2.6), which the kernel
    /// replays.
    pub fn with_trace(&mut self, term: TermId, branch: usize, steps: &[Step]) -> TermId {
        let Some(Term::Match(id)) = self.store.term(term) else {
            return term;
        };
        let Some(data) = self.store.match_data(id) else {
            return term;
        };
        let mut branches = self.store.branches(data.branches).to_vec();
        let trace = self.store.add_steps(steps);
        match branches.get_mut(branch) {
            Some(found) => found.trace = trace,
            None => return term,
        }
        let range = self.store.add_branches(&branches);
        let made = self.store.add_match(MatchData {
            branches: range,
            ..data
        });
        self.add(Term::Match(made))
    }

    /// The same `match` with the run of its omitted constructors replaced by
    /// `steps`: `Step::Omits` and the trace of each (`lang.md` 2.6).
    pub fn with_omitted(&mut self, term: TermId, steps: &[Step]) -> TermId {
        let Some(Term::Match(id)) = self.store.term(term) else {
            return term;
        };
        let Some(data) = self.store.match_data(id) else {
            return term;
        };
        let omitted = self.store.add_steps(steps);
        let made = self.store.add_match(MatchData { omitted, ..data });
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

    /// A literal of `u64`.
    pub fn u64_lit(&mut self, value: u64) -> TermId {
        self.add(Term::Integer(IntegerType::U64, value))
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

    /// The integer types as `fixed_integers.lus` declares them, with the builtins
    /// that name them set: `Sign`, `Width`, the former `FixedInteger`, and `u64`
    /// its definition (`lang.md` 2.11). Gives `u64`.
    pub fn integers(&mut self) -> GlobalId {
        // Sign = ghost type { Unsigned, Signed };
        // Width = ghost type { Bits8, Bits16, Bits32, Bits64 };
        let sign = self.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let [unsigned, signed] =
            ["Unsigned", "Signed"].map(|name| self.declare_ctor(sign, name, &[], &[]));
        let width = self.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let widths = ["Bits8", "Bits16", "Bits32", "Bits64"]
            .map(|name| self.declare_ctor(width, name, &[], &[]));
        // extern Integer: function (sign: Sign, width: Width) -> free Type;
        let sign_ty = self.type_con(sign);
        let sign_of = self.written(Written::None, "sign", sign_ty);
        let width_ty = self.type_con(width);
        let width_of = self.written(Written::None, "width", width_ty);
        let many = self.sort_of(SortClass::Many);
        let ty = self.pi(&[sign_of, width_of], many);
        let integer = self.declare("FixedInteger", ty);
        // u64 = FixedInteger(.Unsigned, .Bits64);
        let head = self.global(integer);
        let (key_sign, key_width) = (self.ctor(unsigned), self.ctor(widths[3]));
        let body = self.app(head, &[key_sign, key_width]);
        let many = self.sort_of(SortClass::Many);
        let u64_id = self.define("u64", many, body);
        let builtins = self.signature.builtins_mut();
        builtins.set(Known::FixedIntegersFixedInteger, Found::Global(integer));
        builtins.set(Known::FixedIntegersSign, Found::Type(sign));
        builtins.set(Known::FixedIntegersSignUnsigned, Found::Ctor(unsigned));
        builtins.set(Known::FixedIntegersSignSigned, Found::Ctor(signed));
        builtins.set(Known::FixedIntegersWidth, Found::Type(width));
        builtins.set_all(Known::WIDTHS, widths.map(Found::Ctor));
        u64_id
    }

    /// `natural` as `fixed_integers.lus` declares it, after [`Builder::integers`]:
    /// `external natural: function (width: Width, x: FixedInteger(.Unsigned, width))
    /// -> Natural;`, with `nat` the type of its result. The builtin that names
    /// it is left to the caller.
    pub fn nat_of_integers(&mut self, nat: TermId) -> GlobalId {
        let builtins = *self.signature.builtins();
        let (Some(integer), Some(unsigned), Some(width)) = (
            builtins.global(Known::FixedIntegersFixedInteger),
            builtins.ctor(Known::FixedIntegersSignUnsigned),
            builtins.type_con(Known::FixedIntegersWidth),
        ) else {
            panic!("`natural` is declared after the integers");
        };
        let width_ty = self.type_con(width);
        let width_of = self.written(Written::None, "width", width_ty);
        let head = self.global(integer);
        let unsigned = self.ctor(unsigned);
        let width_var = self.var(0);
        let integer_ty = self.app(head, &[unsigned, width_var]);
        let x = self.binder(Mark::Many, "x", integer_ty);
        let ty = self.pi(&[width_of, x], nat);
        self.declare("natural", ty)
    }

    /// The bound of a `u64` as a lemma, after [`Builder::nat_of_integers`]:
    /// `external unsigned_value_is_below_power_of_two: function (width:
    /// Width, x: FixedInteger(.Unsigned, width)) -> NaturalLessOrEqual(natural(width,
    /// x), 2^64 - 1)`, with `le` the order. The bound is that of 64 bits at
    /// every width, which a test that reads only `u64` does not tell apart.
    /// The builtin that names it is left to the caller.
    pub fn unsigned_bound_of_integers(&mut self, nat: GlobalId, le: GlobalId) -> GlobalId {
        let builtins = *self.signature.builtins();
        let (Some(integer), Some(unsigned), Some(width)) = (
            builtins.global(Known::FixedIntegersFixedInteger),
            builtins.ctor(Known::FixedIntegersSignUnsigned),
            builtins.type_con(Known::FixedIntegersWidth),
        ) else {
            panic!("the bound is declared after the integers");
        };
        let width_ty = self.type_con(width);
        let width_of = self.written(Written::None, "width", width_ty);
        let head = self.global(integer);
        let unsigned = self.ctor(unsigned);
        let width_var = self.var(0);
        let integer_ty = self.app(head, &[unsigned, width_var]);
        let x = self.binder(Mark::Many, "x", integer_ty);
        let natural = self.global(nat);
        let width_var = self.var(1);
        let x_var = self.var(0);
        let value = self.app(natural, &[width_var, x_var]);
        let top = self.nat_lit(u64::MAX);
        let order = self.global(le);
        let said = self.app(order, &[value, top]);
        let ty = self.pi(&[width_of, x], said);
        self.declare("unsigned_value_is_below_power_of_two", ty)
    }

    /// `natural(.Bits64, x)`: the call of `natural` of `fixed_integers.lus` on a `u64`.
    pub fn nat_of(&mut self, nat: GlobalId, x: TermId) -> TermId {
        let Some(w64) = self
            .signature
            .builtins()
            .ctor(Known::FixedIntegersWidthBits64)
        else {
            panic!("`.Bits64` is declared with the integers");
        };
        let head = self.global(nat);
        let w64 = self.ctor(w64);
        self.app(head, &[w64, x])
    }

    /// Declares a definition with a body.
    pub fn define(&mut self, name: &str, ty: TermId, body: TermId) -> GlobalId {
        self.declare_global(name, ty, Some(body), Unfold::Transparent, GlobalKind::Def)
    }

    /// Says that the global `id` is the name of the table of the library
    /// that `qualified`, `file.name` with the file under the root `std`,
    /// writes. A text that names none says nothing.
    pub fn note_known(&mut self, id: GlobalId, qualified: &str) {
        let known = qualified
            .split_once('.')
            .and_then(|(module, name)| lus_term::library::Known::of(module, name));
        if let Some(known) = known {
            self.signature
                .builtins_mut()
                .set(known, lus_term::library::Found::Global(id));
        }
    }

    /// Declares an `external`: a type with no body, stuck when it is applied.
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
        self.signature
            .add_global(GlobalDecl::new(name, ty, body, unfold, kind))
    }

    /// The `Host` of `lang.md` 4.2 and the trace it is indexed by: `List`,
    /// its `.Nil` known to the checker, an `Event` with no constructor, and
    /// `external Host: function (done: List(Event)) -> tracked Type`. It gives
    /// the `Host`, `List(Event)`, `.Nil` of it and `Host(.Nil)`, the type
    /// `main` takes.
    ///
    /// # Cost
    ///
    /// Constant: two type formers, one constructor, one global and a few
    /// terms.
    pub fn declare_host(&mut self) -> (GlobalId, TermId, TermId, TermId) {
        let sort = self.sort();
        let item = self.erased("T", sort);
        let list = self.declare_type_of("List", &[item], &[], Some(Class::Zero));
        let nil = self.declare_ctor(list, "Nil", &[], &[]);
        let event = self.declare_type_of("Event", &[], &[], Some(Class::Zero));
        let event_ty = self.type_con(event);
        let list_head = self.type_con(list);
        let events = self.app(list_head, &[event_ty]);
        let done = self.written(Written::None, "done", events);
        let tracked = self.sort_of(SortClass::Tracked);
        let ty = self.pi(&[done], tracked);
        let host = self.declare("Host", ty);
        let builtins = self.signature.builtins_mut();
        builtins.set(Known::PreludeList, Found::Type(list));
        builtins.set(Known::PreludeListNil, Found::Ctor(nil));
        builtins.set(Known::EffectsHost, Found::Global(host));
        let nil_head = self.ctor(nil);
        let at_nil = self.app(nil_head, &[event_ty]);
        let head = self.global(host);
        let at_start = self.app(head, &[at_nil]);
        (host, events, at_nil, at_start)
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
            tags: Vec::new(),
            name,
            own_params: params,
            own_indices: indices,
            own_level: level,
            class,
            ctors: Vec::new(),
            claim: false,
            tagged: None,
        })
    }

    /// Declares the next constructor of a type former. A type the signature
    /// does not hold gives the id `ghost`, which prints as `<ctor #0>`.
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
        let ctor = self
            .signature
            .add_ctor(CtorDecl {
                name,
                type_con,
                own_fields: fields,
                own_result_indices: result_indices,
                number: 0,
                visible: lus_term::signature::Visible::Everywhere,
            })
            .unwrap_or(CtorId::new(0));
        self.fill_tags(type_con);
        ctor
    }

    /// Fills the table of the pairs of constructors of `type_con` as the
    /// checker does at a declaration (`lang.md` 3.3), so that a type built
    /// by hand reads as one the checker made. A table it cannot find is
    /// left empty, which the kernel refuses.
    pub fn fill_tags(&mut self, type_con: TypeConId) {
        let region = Region::new();
        let mut levels = self.level_graph();
        let mut cx = self.take_cx(&region);
        let found =
            crate::index_unify::pair_traces(&mut cx, &mut levels, lus_term::ids::Lvl(0), type_con);
        self.store = std::mem::take(cx.store_mut());
        self.signature = std::mem::take(cx.signature_mut());
        if let Ok(tags) = found {
            let _ = self.signature.set_type_con_tags(type_con, tags);
        }
    }

    // ---- evaluation --------------------------------------------------------

    /// Moves the store and the signature into a context for evaluation, with
    /// no metavariable yet. The builder keeps its names, so a term of that
    /// context is printed with `print_in`. It makes no more terms afterwards:
    /// a test adds them through `Cx::store_mut`.
    pub fn take_cx<'r>(&mut self, region: &'r Region) -> Cx<'r> {
        let store = std::mem::take(&mut self.store);
        let signature = std::mem::take(&mut self.signature);
        Cx::new(region, store, signature, MetaStore::new())
    }

    /// A term of a context the builder handed out, in the surface syntax.
    pub fn print_in<'r>(&self, cx: &Cx<'r>, term: TermId) -> String {
        self.print_in_with(cx, term, PrintOptions::default())
    }

    /// The same, showing as much as `options` asks for.
    pub fn print_in_with<'r>(&self, cx: &Cx<'r>, term: TermId, options: PrintOptions) -> String {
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
/// against: `Natural` with `zero` and `successor`, `natural_sum`, and a `Pair` with one
/// constructor, on which a field path is allowed (`lang.md` 2.10).
///
/// With `binary` the checker knows them by name, so the rules of `lang.md`
/// 2.11 fire; without it they are ordinary definitions and the same programs
/// compute on `zero` and `successor`.
pub struct Prelude {
    /// The builder that made them. It makes more terms, and it prints.
    pub b: Builder,
    /// `Natural`.
    pub nat: TypeConId,
    /// The term `Natural`, to write a type with.
    pub nat_ty: TermId,
    /// `zero`.
    pub zero: CtorId,
    /// `successor`.
    pub succ: CtorId,
    /// `natural_sum`, a global whose value is a local function that calls itself.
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

        // Natural = type Natural { zero; succ(free pred: Natural); };
        let nat = b.declare_type("Natural", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let pred = b.binder(Mark::Many, "predecessor", nat_ty);
        let succ = b.declare_ctor(nat, "successor", &[pred], &[]);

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
            builtins.set(Known::PreludeNatural, Found::Type(nat));
            builtins.set(Known::PreludeNaturalZero, Found::Ctor(zero));
            builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(succ));
            builtins.set(Known::PreludeNaturalSum, Found::Global(add));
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

    /// `successor(successor(...zero))`, the number written out.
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

    /// `successor(term)`.
    pub fn successor(&mut self, term: TermId) -> TermId {
        let head = self.b.ctor(self.succ);
        self.b.app(head, &[term])
    }
}

/// `natural_sum` as `prelude.lus` writes it: a global whose value is a local function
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
    let value = b.fix(
        "natural_sum",
        &[a, second],
        nat_ty,
        body,
        Unfold::Transparent,
    );
    b.define("natural_sum", ty, value)
}

/// The declarations of `prelude.lus` and `memory.lus` that arrays and lists
/// are read against, each known to the checker by its name: `Natural`, `u64: *
/// Type`, `Heap: linear Type`, `Text`, `List(T)`, `Content(T)`, and `replicate` and
/// `contents` as externs, so that a call of either stays as it is written.
pub struct Memory {
    /// The builder the declarations live in.
    pub b: Builder,
    /// `Natural`, applied to nothing.
    pub nat_ty: TermId,
    /// `u64`, of class `free`.
    pub u64_ty: TermId,
    /// `Heap`, of class `linear`.
    pub heap_ty: TermId,
    /// `Text`.
    pub str_type: GlobalId,
    /// `List`.
    pub list: TypeConId,
    /// `.Nil`.
    pub nil: CtorId,
    /// `.Prepend(head, tail)`.
    pub cons: CtorId,
    /// `Content`.
    pub cell: TypeConId,
    /// `.Uninitialized`.
    pub uninit: CtorId,
    /// `.Initialized(value)`.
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
        // Natural = type Natural { Zero; Successor(pred: Natural); };
        let nat = b.declare_type("Natural", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "Zero", &[], &[]);
        let pred = b.binder(Mark::Many, "predecessor", nat_ty);
        let succ = b.declare_ctor(nat, "Successor", &[pred], &[]);

        let u64_id = b.integers();
        let u64_ty = b.global(u64_id);
        let one = b.sort_of(SortClass::One);
        let heap_id = b.declare("Heap", one);
        let heap_ty = b.global(heap_id);
        let many = b.sort_of(SortClass::Many);
        let str_type =
            b.declare_global("Text", many, None, Unfold::Transparent, GlobalKind::Extern);

        // List = ghost type (T: Type) { Nil; Prepend(head: T, tail: List(T)); };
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
        let cons = b.declare_ctor(list, "Prepend", &[head, tail], &[]);

        // Cell = ghost type (T: Type) { Uninitialized; Initialized(value: T); };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let cell = b.declare_type("Content", &[t], &[]);
        let uninit = b.declare_ctor(cell, "Uninitialized", &[], &[]);
        let value_ty = b.var(0);
        let value = b.binder(Mark::Many, "value", value_ty);
        let init = b.declare_ctor(cell, "Initialized", &[value], &[]);

        // replicate: function (T: Type, count: Natural, item: T) -> List(T)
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
        builtins.set(Known::PreludeNatural, Found::Type(nat));
        builtins.set(Known::PreludeNaturalZero, Found::Ctor(zero));
        builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(succ));
        builtins.set(Known::EffectsText, Found::Global(str_type));
        builtins.set(Known::PreludeList, Found::Type(list));
        builtins.set(Known::PreludeListNil, Found::Ctor(nil));
        builtins.set(Known::PreludeListPrepend, Found::Ctor(cons));
        builtins.set(Known::PreludeContent, Found::Type(cell));
        builtins.set(Known::PreludeContentUninitialized, Found::Ctor(uninit));
        builtins.set(Known::PreludeContentInitialized, Found::Ctor(init));
        builtins.set(Known::PreludeReplicate, Found::Global(replicate));
        builtins.set(Known::PreludeContents, Found::Global(cells));

        Memory {
            b,
            nat_ty,
            u64_ty,
            heap_ty,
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

    /// `.Initialized(value)` at `Content(elem)`.
    pub fn init_of(&mut self, elem: TermId, value: TermId) -> TermId {
        let head = self.b.ctor(self.init);
        self.b.app(head, &[elem, value])
    }

    /// `.Uninitialized` at `Content(elem)`.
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
    /// `u64 = FixedInteger(.Unsigned, .Bits64)`, of class `free`, as `fixed_integers.lus`
    /// defines it.
    pub u64: GlobalId,
    /// `u64`, as a term.
    pub u64_ty: TermId,
    /// `Thread`, declared `linear Type`, the type of the table: a resource.
    pub thread_ty: TermId,
    /// `Heap`, declared `tracked Type`: a token.
    pub heap_ty: TermId,
    /// `Fact`, declared `ghost Type`.
    pub fact_ty: TermId,
    /// `Option = type (T: Type) { None, Some(value: T) }`: two constructors
    /// that a tag tells apart.
    pub option: TypeConId,
    /// `.None`.
    pub none: CtorId,
    /// `.Some(value)`.
    pub some: CtorId,
    /// `List = ghost type (T: Type) { Nil, Prepend(head: T, tail: List(T)) }`.
    pub list: TypeConId,
    /// `.Nil`.
    pub nil: CtorId,
    /// `.Prepend(head, tail)`.
    pub cons: CtorId,
    /// `Entry = type { Entry(at: u64, access: Heap) }`: bytes and a token,
    /// of class `linear`.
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
    /// `external spend: function (heap: Heap) -> u64`: it runs and takes a
    /// token.
    pub spend: GlobalId,
    /// `external renew: tracked function (heap: Heap, at: u64) -> Heap`: it
    /// takes a token and gives one, and only mentions `at`.
    pub renew: GlobalId,
    /// `external join: tracked function (left: Heap, right: Heap) -> Heap`.
    pub join: GlobalId,
    /// `external plus: function (a: u64, b: u64) -> u64`.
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
        let u64_id = b.integers();
        let u64_ty = b.global(u64_id);
        let one = b.sort_of(SortClass::One);
        let thread_id = b.declare("Thread", one);
        let thread_ty = b.global(thread_id);
        // A declared `linear Type` is a type of the backend's table (`lang.md`
        // 2.2): `Thread` is one.
        b.signature
            .builtins_mut()
            .set(Known::ThreadsThread, Found::Global(thread_id));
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

        // List = ghost type (T: Type) { Nil, Prepend(head: T, tail: List(T)) };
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
        let cons = b.declare_ctor(list, "Prepend", &[head, tail], &[]);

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
            u64: u64_id,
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

/// The binders a term stands under, by name, so that a test writes a
/// variable by its name and never counts an index.
#[derive(Clone, Default)]
pub struct Scope {
    names: Vec<String>,
}

impl Scope {
    /// A scope with no binder.
    pub fn new() -> Scope {
        Scope::default()
    }

    /// How many binders are in scope.
    pub fn len(&self) -> usize {
        self.names.len()
    }

    /// True when no binder is in scope.
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// Goes under one more binder.
    pub fn push(&mut self, name: &str) {
        self.names.push(name.to_string());
    }

    /// Goes under each of these binders, in order.
    pub fn push_all(&mut self, names: &[&str]) {
        for name in names {
            self.push(name);
        }
    }

    /// Leaves every binder past the first `count`.
    pub fn truncate(&mut self, len: usize) {
        self.names.truncate(len);
    }

    /// The variable of that name, the innermost one when two share it.
    pub fn var(&self, b: &mut Builder, name: &str) -> TermId {
        match self.names.iter().rev().position(|found| found == name) {
            Some(ix) => b.var(u32::try_from(ix).unwrap_or(u32::MAX)),
            None => panic!("`{name}` is not in scope"),
        }
    }
}

/// A telescope written binder by binder, each type under the names of the
/// binders before it.
struct Binders {
    scope: Scope,
    binders: Vec<Binder>,
}

impl Binders {
    fn new() -> Binders {
        Binders {
            scope: Scope::new(),
            binders: Vec::new(),
        }
    }

    fn var(&self, b: &mut Builder, name: &str) -> TermId {
        self.scope.var(b, name)
    }

    fn bind(&mut self, b: &mut Builder, name: &str, ty: TermId) {
        self.bind_written(b, Written::None, name, ty);
    }

    fn bind_written(&mut self, b: &mut Builder, written: Written, name: &str, ty: TermId) {
        self.binders.push(b.written(written, name, ty));
        self.scope.push(name);
    }
}

/// The declarations of `prelude.lus`, `fixed_integers.lus` and `memory.lus` that
/// the built-in forms of memory are read against (`lang.md` 2.10), each
/// known to the checker by its name: an address is a `Pointer(T)`, and the right
/// to use it an `Access(T, at, content, part)`. Every argument is written,
/// the ones a call of the source leaves out too.
pub struct Cells {
    /// The builder the declarations live in.
    pub b: Builder,
    /// `u64 = FixedInteger(.Unsigned, .Bits64)`, of class `free`, as `fixed_integers.lus`
    /// defines it over its one declared former.
    pub u64: GlobalId,
    /// `u64`, as a term.
    pub u64_ty: TermId,
    /// `external FixedInteger: function (sign: Sign, width: Width) -> free Type`.
    pub integer: GlobalId,
    /// `Sign = ghost type { Unsigned, Signed }`.
    pub sign: TypeConId,
    /// `.Unsigned` and `.Signed`.
    pub signs: [CtorId; 2],
    /// `Width = ghost type { Bits8, Bits16, Bits32, Bits64 }`.
    pub width: TypeConId,
    /// `.Bits8`, `.Bits16`, `.Bits32` and `.Bits64`.
    pub widths: [CtorId; 4],
    /// `Text`, of class `free`.
    pub str_ty: TermId,
    /// `Part`, of class `ghost`.
    pub part_ty: TermId,
    /// `Unit`.
    pub unit: TypeConId,
    /// `Unit`, applied to nothing.
    pub unit_ty: TermId,
    /// `.Unit`.
    pub unit_of: CtorId,
    /// `Equal = type (T: Type, left: T, right: T) { Reflexivity: Self(left, left) }`.
    pub eq: TypeConId,
    /// `.Reflexivity`.
    pub refl: CtorId,
    /// `Content = ghost type (T: Type) { Uninitialized, Initialized(value: T) }`.
    pub content: TypeConId,
    /// `.Uninitialized`.
    pub uninit: CtorId,
    /// `.Initialized(value)`.
    pub init: CtorId,
    /// `Full = ghost type (T: Type, content: Content(T)) { Full(value: T):
    /// Self(.Initialized(value)) }`.
    pub full: TypeConId,
    /// `.Full(value)`.
    pub full_of: CtorId,
    /// `external Splits: function (T: Type) -> ghost Type`.
    pub splits: GlobalId,
    /// `external Pointer: function (T: Type) -> free Type`.
    pub ref_type: GlobalId,
    /// `external part_sum: function (p: Part, q: Part) -> Part`.
    pub part_sum: GlobalId,
    /// `external part_product: function (outer: Part, inner: Part) -> Part`.
    pub part_of: GlobalId,
    /// `external Access: function (T: Type, at: Pointer(T), content: Content(T),
    /// part: Part) -> tracked Type`.
    pub access: GlobalId,
    /// `external Shell`, of the type of `Access`, `taken: List(Piece)` and
    /// `kept: Option(Natural)`.
    pub shell: GlobalId,
    /// `Natural`.
    pub nat: TypeConId,
    /// `.None` of `Option`.
    pub option_none: CtorId,
    /// `List = ghost type (T: Type) { Nil, Prepend(head: T, tail: List(T)) }`.
    pub list: TypeConId,
    /// `.Nil` of `List`.
    pub nil: CtorId,
    /// `.Prepend` of `List`.
    pub cons: CtorId,
    /// `Piece = ghost type { Piece(T: tracked Type, token: ghost T) }`, a
    /// token a cut gave out as its shell names it (`lang.md` 2.10).
    pub piece: TypeConId,
    /// `.Piece` of `Piece`.
    pub piece_of: CtorId,
    /// `external Region: ghost Type`, applied to nothing.
    pub region_ty: TermId,
    /// `external heap: Region`.
    pub heap: GlobalId,
    /// `external Allocation: function (T: Type, at: Pointer(T), by: Region, part:
    /// Part) -> tracked Type`.
    pub alloc: GlobalId,
    /// `external Frozen: function (T: Type, at: Pointer(T), content: Content(T))
    /// -> ghost Type`.
    pub frozen: GlobalId,
    /// `external read: function (T: free Type, at: Pointer(T), content: Content(T),
    /// part: Part, full: Full(content), access: Access(at, content, part))
    /// -> (got: T, same: Eq(.Initialized(got), content), access)`.
    pub read: GlobalId,
    /// `external move_out: function (T: linear Type, at: Pointer(T), content:
    /// Content(T), full: Full(content), access: Access(at, content)) ->
    /// (got: T, same: Eq(.Initialized(got), content), access: Access(at,
    /// .Uninitialized))`.
    pub move_out: GlobalId,
    /// `external write: function (T: linear Type, at: Pointer(T), access: Access(at,
    /// .Uninitialized), value: T) -> (access: Access(at, value))`.
    pub write: GlobalId,
    /// `external forget: tracked function (T: free Type, at: Pointer(T), content:
    /// Content(T), access: Access(at, content)) -> (access: Access(at,
    /// .Uninitialized))`.
    pub forget: GlobalId,
    /// `external thaw: tracked function (T: Type, at: Pointer(T), content:
    /// Content(T), splits: Splits(T), frozen: Frozen(at, content)) ->
    /// (part: Part, access: Access(at, content, part))`.
    pub thaw: GlobalId,
}

impl Default for Cells {
    fn default() -> Self {
        Cells::new()
    }
}

impl Cells {
    /// The fixture, with every name the checker knows set.
    pub fn new() -> Cells {
        let mut b = Builder::new();
        let u64_id = b.integers();
        let u64_ty = b.global(u64_id);
        let many = b.sort_of(SortClass::Many);
        let str_id = b.declare("Text", many);
        let str_ty = b.global(str_id);

        // Unit = free type { Unit };
        let unit = b.declare_type_of("Unit", &[], &[], Some(Class::Many));
        let unit_of = b.declare_ctor(unit, "Unit", &[], &[]);
        let unit_ty = b.type_con(unit);

        // Eq = type (T: Type, left: T, right: T) { Reflexivity: Self(left, left) };
        let sort = b.sort();
        let param = b.erased("T", sort);
        let under_t = b.var(0);
        let left = b.written(Written::None, "left", under_t);
        let under_left = b.var(1);
        let right = b.written(Written::None, "right", under_left);
        let eq = b.declare_type("Equal", &[param, left], &[right]);
        let same = b.var(0);
        let refl = b.declare_ctor(eq, "Reflexivity", &[], &[same]);

        // Content = ghost type (T: Type) { Uninitialized, Initialized(value: T) };
        let sort = b.sort();
        let param = b.erased("T", sort);
        let content = b.declare_type_of("Content", &[param], &[], Some(Class::Zero));
        let uninit = b.declare_ctor(content, "Uninitialized", &[], &[]);
        let value_ty = b.var(0);
        let value = b.written(Written::None, "value", value_ty);
        let init = b.declare_ctor(content, "Initialized", &[value], &[]);
        let content_of = |b: &mut Builder, ty: TermId| {
            let head = b.type_con(content);
            b.app(head, &[ty])
        };
        let init_of = |b: &mut Builder, ty: TermId, value: TermId| {
            let head = b.ctor(init);
            b.app(head, &[ty, value])
        };
        let uninit_of = |b: &mut Builder, ty: TermId| {
            let head = b.ctor(uninit);
            b.app(head, &[ty])
        };

        // List = ghost type (T: Type) { Nil, Prepend(head: T, tail: List(T)) };
        let sort = b.sort();
        let item = b.erased("T", sort);
        let list = b.declare_type_of("List", &[item], &[], Some(Class::Zero));
        let nil = b.declare_ctor(list, "Nil", &[], &[]);
        let head_ty = b.var(0);
        let head = b.written(Written::None, "head", head_ty);
        let list_head = b.type_con(list);
        let elem = b.var(1);
        let tail_ty = b.app(list_head, &[elem]);
        let tail = b.written(Written::None, "tail", tail_ty);
        let cons = b.declare_ctor(list, "Prepend", &[head, tail], &[]);

        // Piece = ghost type { Piece(T: tracked Type, token: ghost T) };
        let piece = b.declare_type_of("Piece", &[], &[], Some(Class::Zero));
        let tracked = b.sort_of(SortClass::Tracked);
        let t = b.erased("T", tracked);
        let token_ty = b.var(0);
        let token = b.erased("token", token_ty);
        let piece_of = b.declare_ctor(piece, "Piece", &[t, token], &[]);

        // Full = ghost type (T: Type, content: Content(T)) {
        //     Full(value: T): Self(.Initialized(value)),
        // };
        let sort = b.sort();
        let param = b.erased("T", sort);
        let under_t = b.var(0);
        let index_ty = content_of(&mut b, under_t);
        let index = b.written(Written::None, "content", index_ty);
        let full = b.declare_type_of("Full", &[param], &[index], Some(Class::Zero));
        let value_ty = b.var(0);
        let value = b.written(Written::None, "value", value_ty);
        // The result index stands under the parameter and the field.
        let (under_t, under_value) = (b.var(1), b.var(0));
        let held = init_of(&mut b, under_t, under_value);
        let full_of = b.declare_ctor(full, "Full", &[value], &[held]);

        // extern Splits: function (T: Type) -> ghost Type;
        let sort = b.sort();
        let param = b.written(Written::None, "T", sort);
        let zero = b.sort_of(SortClass::Zero);
        let ty = b.pi(&[param], zero);
        let splits = b.declare("Splits", ty);

        // extern Pointer: function (T: Type) -> free Type;
        let sort = b.sort();
        let param = b.written(Written::None, "T", sort);
        let many = b.sort_of(SortClass::Many);
        let ty = b.pi(&[param], many);
        let ref_type = b.declare("Pointer", ty);
        let ref_of = |b: &mut Builder, ty: TermId| {
            let head = b.global(ref_type);
            b.app(head, &[ty])
        };

        // Natural, Part as data over it, and the product of two parts.
        let nat = b.declare_type("Natural", &[], &[]);
        let nat_zero = b.declare_ctor(nat, "Zero", &[], &[]);
        let nat_ty = b.type_con(nat);
        let pred = b.written(Written::None, "predecessor", nat_ty);
        let nat_succ = b.declare_ctor(nat, "Successor", &[pred], &[]);
        {
            let builtins = b.signature.builtins_mut();
            builtins.set(Known::PreludeNatural, Found::Type(nat));
            builtins.set(Known::PreludeNaturalZero, Found::Ctor(nat_zero));
            builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(nat_succ));
        }
        // Option = type (T: Type) { None, Some(value: T) }, which writes the
        // constructor a shell keeps (`lang.md` 2.10).
        let sort = b.sort();
        let item = b.erased("T", sort);
        let option = b.declare_type("Option", &[item], &[]);
        let option_none = b.declare_ctor(option, "None", &[], &[]);
        let value_ty = b.var(0);
        let value = b.written(Written::None, "value", value_ty);
        let option_some = b.declare_ctor(option, "Some", &[value], &[]);
        {
            let builtins = b.signature.builtins_mut();
            builtins.set(Known::PreludeOption, Found::Type(option));
            builtins.set(Known::PreludeOptionNone, Found::Ctor(option_none));
            builtins.set(Known::PreludeOptionSome, Found::Ctor(option_some));
        }
        let part = b.parts(nat_ty);
        let part_ty = b.type_con(part);
        let p = b.written(Written::None, "p", part_ty);
        let q = b.written(Written::None, "q", part_ty);
        let ty = b.pi(&[p, q], part_ty);
        let part_sum = b.declare("part_sum", ty);
        let outer = b.written(Written::None, "outer", part_ty);
        let inner = b.written(Written::None, "inner", part_ty);
        let ty = b.pi(&[outer, inner], part_ty);
        let part_of = b.declare("part_product", ty);

        // A token of a cell: its type, its address, its content, its part.
        let token = |b: &mut Builder, name: &str| {
            let mut t = Binders::new();
            let sort = b.sort();
            t.bind(b, "T", sort);
            let cell = t.var(b, "T");
            let at = ref_of(b, cell);
            t.bind(b, "at", at);
            let cell = t.var(b, "T");
            let held = content_of(b, cell);
            t.bind(b, "content", held);
            t.bind(b, "part", part_ty);
            let tracked = b.sort_of(SortClass::Tracked);
            let ty = b.pi(&t.binders, tracked);
            b.declare(name, ty)
        };
        let access = token(&mut b, "Access");
        // Shell takes what its cut gave out too (`lang.md` 2.10).
        let shell = {
            let mut t = Binders::new();
            let sort = b.sort();
            t.bind(&mut b, "T", sort);
            let cell = t.var(&mut b, "T");
            let at = ref_of(&mut b, cell);
            t.bind(&mut b, "at", at);
            let cell = t.var(&mut b, "T");
            let held = content_of(&mut b, cell);
            t.bind(&mut b, "content", held);
            t.bind(&mut b, "part", part_ty);
            let pieces = {
                let head = b.type_con(list);
                let piece = b.type_con(piece);
                b.app(head, &[piece])
            };
            t.bind(&mut b, "taken", pieces);
            let kept = {
                let head = b.type_con(option);
                let nat = b.type_con(nat);
                b.app(head, &[nat])
            };
            t.bind(&mut b, "kept", kept);
            let tracked = b.sort_of(SortClass::Tracked);
            let ty = b.pi(&t.binders, tracked);
            b.declare("Shell", ty)
        };
        let access_of = |b: &mut Builder, parts: [TermId; 4]| {
            let head = b.global(access);
            b.app(head, &parts)
        };

        let zero = b.sort_of(SortClass::Zero);
        let region = b.declare("Region", zero);
        let region_ty = b.global(region);
        let heap = b.declare("heap", region_ty);
        let mut t = Binders::new();
        let sort = b.sort();
        t.bind(&mut b, "T", sort);
        let cell = t.var(&mut b, "T");
        let at = ref_of(&mut b, cell);
        t.bind(&mut b, "at", at);
        t.bind(&mut b, "by", region_ty);
        t.bind(&mut b, "part", part_ty);
        let tracked = b.sort_of(SortClass::Tracked);
        let ty = b.pi(&t.binders, tracked);
        let alloc = b.declare("Allocation", ty);

        let mut t = Binders::new();
        let sort = b.sort();
        t.bind(&mut b, "T", sort);
        let cell = t.var(&mut b, "T");
        let at = ref_of(&mut b, cell);
        t.bind(&mut b, "at", at);
        let cell = t.var(&mut b, "T");
        let held = content_of(&mut b, cell);
        t.bind(&mut b, "content", held);
        let zero = b.sort_of(SortClass::Zero);
        let ty = b.pi(&t.binders, zero);
        let frozen = b.declare("Frozen", ty);

        // The binders every instruction on a cell starts with: the type of
        // the cell, of that sort, and its address.
        let cell_at = |b: &mut Builder, sort: SortClass| {
            let mut t = Binders::new();
            let sort = b.sort_of(sort);
            t.bind(b, "T", sort);
            let cell = t.var(b, "T");
            let at = ref_of(b, cell);
            t.bind(b, "at", at);
            t
        };
        // `content: Content(T)`, after them.
        let with_content = |b: &mut Builder, t: &mut Binders| {
            let cell = t.var(b, "T");
            let held = content_of(b, cell);
            t.bind(b, "content", held);
        };
        // `Access(T, at, content, part)` over names in scope, with the
        // whole for a part that is not named.
        let access_in = |b: &mut Builder, t: &Binders, held: TermId, part: Option<&str>| {
            let (cell, at) = (t.var(b, "T"), t.var(b, "at"));
            let part = match part {
                Some(name) => t.var(b, name),
                None => b.whole(),
            };
            access_of(b, [cell, at, held, part])
        };
        // `full: Full(T, content)`.
        let with_full = |b: &mut Builder, t: &mut Binders| {
            let (cell, held) = (t.var(b, "T"), t.var(b, "content"));
            let head = b.type_con(full);
            let ty = b.app(head, &[cell, held]);
            t.bind(b, "full", ty);
        };
        // `got: T`, then `same: Equal(Content(T), .Initialized(got), content)`: what
        // a read gives before its access.
        let with_got = |b: &mut Builder, t: &mut Binders| {
            let cell = t.var(b, "T");
            t.bind(b, "got", cell);
            let (cell, got, held) = (t.var(b, "T"), t.var(b, "got"), t.var(b, "content"));
            let of = content_of(b, cell);
            let cell = t.var(b, "T");
            let read = init_of(b, cell, got);
            let head = b.type_con(eq);
            let ty = b.app(head, &[of, read, held]);
            t.bind(b, "same", ty);
        };
        // The function type of the binders up to `params`, to the tuple of
        // the ones after them.
        let function = |b: &mut Builder, t: &Binders, params: usize, class: PiClass| {
            let (taken, given) = t.binders.split_at(params);
            let result = b.tuple_ty(given);
            b.pi_of(taken, result, class)
        };

        // read
        let mut t = cell_at(&mut b, SortClass::Many);
        with_content(&mut b, &mut t);
        t.bind(&mut b, "part", part_ty);
        with_full(&mut b, &mut t);
        let held = t.var(&mut b, "content");
        let taken = access_in(&mut b, &t, held, Some("part"));
        t.bind(&mut b, "access", taken);
        let params = t.binders.len();
        with_got(&mut b, &mut t);
        let held = t.var(&mut b, "content");
        let given = access_in(&mut b, &t, held, Some("part"));
        t.bind(&mut b, "access", given);
        let ty = function(&mut b, &t, params, PiClass::Computed);
        let read = b.declare("read", ty);

        // move_out
        let mut t = cell_at(&mut b, SortClass::One);
        with_content(&mut b, &mut t);
        with_full(&mut b, &mut t);
        let held = t.var(&mut b, "content");
        let taken = access_in(&mut b, &t, held, None);
        t.bind(&mut b, "access", taken);
        let params = t.binders.len();
        with_got(&mut b, &mut t);
        let cell = t.var(&mut b, "T");
        let empty = uninit_of(&mut b, cell);
        let given = access_in(&mut b, &t, empty, None);
        t.bind(&mut b, "access", given);
        let ty = function(&mut b, &t, params, PiClass::Computed);
        let move_out = b.declare("move_out", ty);

        // write
        let mut t = cell_at(&mut b, SortClass::One);
        let cell = t.var(&mut b, "T");
        let empty = uninit_of(&mut b, cell);
        let taken = access_in(&mut b, &t, empty, None);
        t.bind(&mut b, "access", taken);
        let cell = t.var(&mut b, "T");
        t.bind(&mut b, "value", cell);
        let params = t.binders.len();
        let (cell, value) = (t.var(&mut b, "T"), t.var(&mut b, "value"));
        let written = init_of(&mut b, cell, value);
        let given = access_in(&mut b, &t, written, None);
        t.bind(&mut b, "access", given);
        let ty = function(&mut b, &t, params, PiClass::Computed);
        let write = b.declare("write", ty);

        // forget
        let mut t = cell_at(&mut b, SortClass::Many);
        with_content(&mut b, &mut t);
        let held = t.var(&mut b, "content");
        let taken = access_in(&mut b, &t, held, None);
        t.bind(&mut b, "access", taken);
        let params = t.binders.len();
        let cell = t.var(&mut b, "T");
        let empty = uninit_of(&mut b, cell);
        let given = access_in(&mut b, &t, empty, None);
        t.bind(&mut b, "access", given);
        let ty = function(&mut b, &t, params, PiClass::Tracked);
        let forget = b.declare("forget", ty);

        // thaw
        let mut t = cell_at(&mut b, SortClass::Any);
        with_content(&mut b, &mut t);
        let cell = t.var(&mut b, "T");
        let head = b.global(splits);
        let ty = b.app(head, &[cell]);
        t.bind(&mut b, "splits", ty);
        let (cell, at, held) = (
            t.var(&mut b, "T"),
            t.var(&mut b, "at"),
            t.var(&mut b, "content"),
        );
        let head = b.global(frozen);
        let ty = b.app(head, &[cell, at, held]);
        t.bind(&mut b, "frozen", ty);
        let params = t.binders.len();
        t.bind(&mut b, "part", part_ty);
        let held = t.var(&mut b, "content");
        let given = access_in(&mut b, &t, held, Some("part"));
        t.bind(&mut b, "access", given);
        let ty = function(&mut b, &t, params, PiClass::Tracked);
        let thaw = b.declare("thaw", ty);

        let builtins = b.signature.builtins_mut();
        builtins.set(Known::EffectsText, Found::Global(str_id));
        builtins.set(Known::PreludeUnit, Found::Type(unit));
        builtins.set(Known::PreludeEqual, Found::Type(eq));
        builtins.set(Known::PreludeContent, Found::Type(content));
        builtins.set(Known::PreludeContentUninitialized, Found::Ctor(uninit));
        builtins.set(Known::PreludeContentInitialized, Found::Ctor(init));
        builtins.set(Known::PreludeFull, Found::Type(full));
        builtins.set(Known::PreludeFullFull, Found::Ctor(full_of));
        builtins.set(Known::PreludeSplits, Found::Global(splits));
        builtins.set(Known::MemoryPointer, Found::Global(ref_type));
        builtins.set(Known::MemoryPartSum, Found::Global(part_sum));
        builtins.set(Known::MemoryPartProduct, Found::Global(part_of));
        builtins.set(Known::MemoryAccess, Found::Global(access));
        builtins.set(Known::MemoryShell, Found::Global(shell));
        builtins.set(Known::PreludeList, Found::Type(list));
        builtins.set(Known::PreludeListNil, Found::Ctor(nil));
        builtins.set(Known::PreludeListPrepend, Found::Ctor(cons));
        builtins.set(Known::MemoryPiece, Found::Type(piece));
        builtins.set(Known::MemoryPiecePiece, Found::Ctor(piece_of));
        builtins.set(Known::MemoryAllocation, Found::Global(alloc));
        builtins.set(Known::MemoryFrozen, Found::Global(frozen));
        builtins.set(Known::MemoryRead, Found::Global(read));
        builtins.set(Known::MemoryMoveOut, Found::Global(move_out));
        builtins.set(Known::MemoryWrite, Found::Global(write));
        builtins.set(Known::MemoryForget, Found::Global(forget));
        builtins.set(Known::MemoryThaw, Found::Global(thaw));

        let known = *b.signature.builtins();
        let missing = "`integers` sets every name of the integer types";
        Cells {
            b,
            u64: u64_id,
            u64_ty,
            integer: known
                .global(Known::FixedIntegersFixedInteger)
                .expect(missing),
            sign: known.type_con(Known::FixedIntegersSign).expect(missing),
            signs: [
                known.ctor(Known::FixedIntegersSignUnsigned),
                known.ctor(Known::FixedIntegersSignSigned),
            ]
            .map(|ctor| ctor.expect(missing)),
            width: known.type_con(Known::FixedIntegersWidth).expect(missing),
            widths: known.ctors(Known::WIDTHS).map(|ctor| ctor.expect(missing)),
            str_ty,
            part_ty,
            unit,
            unit_ty,
            unit_of,
            eq,
            refl,
            content,
            uninit,
            init,
            full,
            full_of,
            splits,
            ref_type,
            part_sum,
            part_of,
            access,
            shell,
            nat,
            option_none,
            list,
            nil,
            cons,
            piece,
            piece_of,
            region_ty,
            heap,
            alloc,
            frozen,
            read,
            move_out,
            write,
            forget,
            thaw,
        }
    }

    /// A call of a global with every argument.
    pub fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        let head = self.b.global(global);
        self.b.app(head, args)
    }

    /// `Pointer(ty)`.
    pub fn ref_of(&mut self, ty: TermId) -> TermId {
        self.call(self.ref_type, &[ty])
    }

    /// `Content(ty)`.
    pub fn content_of(&mut self, ty: TermId) -> TermId {
        let head = self.b.type_con(self.content);
        self.b.app(head, &[ty])
    }

    /// `.Initialized(value)` at `Content(ty)`.
    pub fn init_of(&mut self, ty: TermId, value: TermId) -> TermId {
        let head = self.b.ctor(self.init);
        self.b.app(head, &[ty, value])
    }

    /// `.Uninitialized` at `Content(ty)`.
    pub fn uninit_of(&mut self, ty: TermId) -> TermId {
        let head = self.b.ctor(self.uninit);
        self.b.app(head, &[ty])
    }

    /// `Access(ty, at, content, part)`.
    pub fn access_of(&mut self, ty: TermId, at: TermId, content: TermId, part: TermId) -> TermId {
        self.call(self.access, &[ty, at, content, part])
    }

    /// `Shell(ty, at, content, part, taken)`, keeping no constructor beside
    /// its content.
    pub fn shell_of(
        &mut self,
        ty: TermId,
        at: TermId,
        content: TermId,
        part: TermId,
        taken: TermId,
    ) -> TermId {
        let none = self.b.ctor(self.option_none);
        let nat = self.b.type_con(self.nat);
        let kept = self.b.app(none, &[nat]);
        self.call(self.shell, &[ty, at, content, part, taken, kept])
    }

    /// `taken` of a shell: the `List` of `.Piece(T, token)` for each pair, in
    /// order, which is `.Nil` alone for none (`lang.md` 2.10).
    pub fn taken(&mut self, pieces: &[(TermId, TermId)]) -> TermId {
        let piece = self.b.type_con(self.piece);
        let nil = self.b.ctor(self.nil);
        let mut list = self.b.app(nil, &[piece]);
        for (ty, token) in pieces.iter().rev() {
            let one = self.b.ctor(self.piece_of);
            let head = self.b.app(one, &[*ty, *token]);
            let cons = self.b.ctor(self.cons);
            list = self.b.app(cons, &[piece, head, list]);
        }
        list
    }

    /// `Full(ty, content)`, the type.
    pub fn full_ty(&mut self, ty: TermId, content: TermId) -> TermId {
        let head = self.b.type_con(self.full);
        self.b.app(head, &[ty, content])
    }

    /// `.Full(value)`, the proof that `.Initialized(value)` is full.
    pub fn full_proof(&mut self, ty: TermId, value: TermId) -> TermId {
        let head = self.b.ctor(self.full_of);
        self.b.app(head, &[ty, value])
    }
}
