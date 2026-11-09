//! The program the tests of the built-in forms of memory start from
//! (`lang.md` 0, 2.10, 2.11): the declarations of the prelude and of
//! `memory.lus` that the forms are read against, a few records, and the
//! programs the tests ask the kernel about. Each program is written once,
//! with the rule kept, and takes the one change that breaks a rule.
//!
//! A term is written with names here and turned into the core where it is
//! used, so that no test counts an index. The term a test breaks a rule with
//! stands at `HERE`.

use std::collections::BTreeMap;

use lus_core::testing::{Arm, Cells, Scope};
use lus_kernel::{Refusal, Why, check_program};
use lus_term::arith::certificate::{Certificate, EndAt, FactRef};
use lus_term::check::{CheckInfo, Kind};
use lus_term::ids::{Class, CtorId, GlobalId, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::store::Evidence;
use lus_term::term::{Binder, DecidedData, PiClass, SortClass, Written};

/// The place of the one term a test breaks a rule with.
pub const HERE: Origin = Origin(7);

/// A term written with names.
#[derive(Clone, Debug)]
pub enum E {
    /// A variable in scope, by its name.
    Var(String),
    /// A term of the store that mentions no variable.
    Closed(TermId),
    Global(GlobalId),
    Ctor(CtorId),
    Con(TypeConId),
    App(Box<E>, Vec<E>),
    Proj(Box<E>, u32),
    Lit(u64),
    /// The part `m/n`.
    Part(u64, u64),
    /// A tuple type: each binder with what is written at the head of its
    /// type, under the names of the ones before it.
    TupleTy(Vec<(String, Written, E)>),
    /// A tuple: its type, then its fields.
    Tuple(Box<E>, Vec<E>),
    /// `name: ty = value; body`.
    Let(String, Box<E>, Box<E>, Box<E>),
    /// A function type: its binders, each as a binder of a tuple type is
    /// written, and its result under them.
    Pi(Vec<(String, Written, E)>, Box<E>),
    /// A function: its binders and its body under them.
    Lam(Vec<(String, Written, E)>, Box<E>),
    /// A `match` on a value of a declared type: the scrutinee and its type,
    /// the motive, and for each constructor, which has no field, what the
    /// scrutinee is in its branch and the body. The body stands under the
    /// hypothesis of its branch, that the scrutinee is that value
    /// (`lang.md` 2.6).
    Match(Box<E>, Box<E>, TypeConId, Box<E>, Vec<(CtorId, E, E)>),
    /// A `match` on a tuple: the scrutinee, the motive, the name of each
    /// field, and the body under them.
    Fields(Box<E>, Box<E>, Vec<String>, Box<E>),
    /// The cell of a local of that type.
    Cell(Box<E>),
    /// The type of the frame mark of the cell at that address.
    Frame(Box<E>),
    /// The end of a cell: its frame mark and its access.
    End(Box<E>, Box<E>),
    /// The address of the field of that number of the record at that
    /// address.
    Field(Box<E>, u32),
    /// The cut by field of that access.
    Cut(Box<E>),
    /// The mend to that content, from the shell and the pieces.
    Mend(Box<E>, Box<E>, Vec<E>),
    /// A string literal: the address of its bytes.
    Str(String),
    /// The bytes of a string literal.
    Bytes(String),
    /// The fact `Frozen` that holds of a string literal.
    Frozen(String),
    /// `.pointer` of a constant: the address of its value in static data.
    ConstantRef(GlobalId),
    /// The fact `Frozen` that holds of the address of a constant.
    ConstantFrozen(GlobalId),
    /// `.pointer` of a key or of a local constant: the address of that closed
    /// value in static data, with the type of the constant, then the value.
    ValueRef(Box<E>, Box<E>),
    /// The fact `Frozen` that holds of the address of such a value: the
    /// type and the value.
    ValueFrozen(Box<E>, Box<E>),
    /// The term, at `HERE`.
    Here(Box<E>),
}

/// The variable of that name.
pub fn v(name: &str) -> E {
    E::Var(name.to_string())
}

pub fn lit(value: u64) -> E {
    E::Lit(value)
}

/// The part 1, the whole.
pub fn whole() -> E {
    E::Part(1, 1)
}

pub fn half() -> E {
    E::Part(1, 2)
}

/// A call with every argument.
pub fn call(head: E, args: &[E]) -> E {
    E::App(Box::new(head), args.to_vec())
}

pub fn proj(base: E, field: u32) -> E {
    E::Proj(Box::new(base), field)
}

/// The field of that number of the variable of that name.
pub fn of(name: &str, field: u32) -> E {
    proj(v(name), field)
}

/// A tuple type whose binders write nothing at the head of their types.
pub fn tuple_ty(binders: &[(&str, E)]) -> E {
    E::TupleTy(
        binders
            .iter()
            .map(|(name, ty)| (name.to_string(), Written::None, ty.clone()))
            .collect(),
    )
}

pub fn tuple(ty: E, fields: &[E]) -> E {
    E::Tuple(Box::new(ty), fields.to_vec())
}

/// The bindings, in order, and then the result.
pub fn block(bindings: &[(&str, E, E)], result: E) -> E {
    bindings
        .iter()
        .rev()
        .fold(result, |body, (name, ty, value)| {
            E::Let(
                name.to_string(),
                Box::new(ty.clone()),
                Box::new(value.clone()),
                Box::new(body),
            )
        })
}

/// `match scrutinee { (names) { body } }`, of the type `motive`.
pub fn fields(scrutinee: E, motive: E, names: &[&str], body: E) -> E {
    let names = names.iter().map(|name| (*name).to_string()).collect();
    E::Fields(Box::new(scrutinee), Box::new(motive), names, Box::new(body))
}

pub fn cell(ty: E) -> E {
    E::Cell(Box::new(ty))
}

pub fn frame(at: E) -> E {
    E::Frame(Box::new(at))
}

pub fn end(frame: E, access: E) -> E {
    E::End(Box::new(frame), Box::new(access))
}

pub fn field(at: E, number: u32) -> E {
    E::Field(Box::new(at), number)
}

pub fn cut(access: E) -> E {
    E::Cut(Box::new(access))
}

pub fn mend(content: E, shell: E, pieces: &[E]) -> E {
    E::Mend(Box::new(content), Box::new(shell), pieces.to_vec())
}

pub fn here(term: E) -> E {
    E::Here(Box::new(term))
}

/// A binder of a function or a field of a record: its name, what is written
/// at the head of its type, and its type.
pub type Param<'a> = (&'a str, Written, E);

/// A binder with nothing written.
pub fn plain(name: &str, ty: E) -> Param<'_> {
    (name, Written::None, ty)
}

/// A binder written `ghost T`.
pub fn ghost(name: &str, ty: E) -> Param<'_> {
    (name, Written::Ghost, ty)
}

/// A certificate with no problem beside it yet: [`Fm::decided_from`]
/// writes the one the kernel reads.
pub fn unread(certificate: lus_term::arith::certificate::Certificate) -> Evidence {
    Evidence::Refuted(Box::new(lus_term::store::Refutation {
        atoms: Vec::new(),
        sources: Vec::new(),
        certificate,
    }))
}

/// The fixture, and the answers of the checker a test gives with it.
pub struct Fm {
    /// The declarations the forms are read against.
    pub c: Cells,
    /// `external part_sum: function (p: Part, q: Part) -> Part`.
    pub part_sum: GlobalId,
    /// `external split_part: tracked function (T: Type, at: Pointer(T), content:
    /// Content(T), p: Part, q: Part, splits: Splits(T), access: Access(at,
    /// content, part_sum(p, q))) -> (left: Access(at, content, p), right:
    /// Access(at, content, q))`.
    pub split_part: GlobalId,
    /// `external halve: tracked function (T: Type, at: Pointer(T), content:
    /// Content(T), access: Access(at, content)) -> (left: Access(at,
    /// content, 1/2), right: Access(at, content, 1/2))`: `split_part` at two
    /// halves, stated of the whole access, since `part_sum(1/2, 1/2)` is
    /// `linear` only by the definition of `memory.lus`, which the fixture does
    /// not have.
    pub halve: GlobalId,
    /// `Res = linear type { Res }`: a resource of no size.
    pub res: GlobalId,
    /// `external Heap: tracked Type`: a token with no part.
    pub heap_token: GlobalId,
    /// `external Stake: function (name: Name, part: Part) -> tracked Type`:
    /// a token with a part, of `external name: Name` with `external Name: 0
    /// Type`.
    pub stake: GlobalId,
    pub name: GlobalId,
    /// `Point = type { Point(x: u64, y: u64) }`.
    pub point: TypeConId,
    pub point_of: CtorId,
    /// `Rows = free type (n: u64) { Rows }`.
    pub rows: GlobalId,
    /// `Buf = type { Buf(capacity: u64, data: Rows(capacity)) }`: the type of `data`
    /// mentions `capacity`.
    pub buf: TypeConId,
    pub buf_of: CtorId,
    /// `Keeper = type { Keeper(n: u64, heap: Heap) }`: it holds a token
    /// with no part.
    pub keeper: TypeConId,
    pub keeper_of: CtorId,
    /// `Staked = type { Staked(n: u64, stake: Stake(name, 1)) }`: it holds a
    /// token with a part that is no `Access`.
    pub staked: TypeConId,
    pub staked_of: CtorId,
    /// `Held = type (at: Pointer(u64)) { Held(n: u64, value: ghost u64, access:
    /// Access(at, value)) }`: it holds an erased field and a token with a
    /// part.
    pub held: TypeConId,
    pub held_of: CtorId,
    /// `Tag = free type (n: u64) { Tag }`.
    pub tag: GlobalId,
    /// `Stack = type (items: u64) { Stack(top: u64, tag: Tag(items)) }`: the
    /// type of `tag` mentions the parameter.
    pub stack: TypeConId,
    pub stack_of: CtorId,
    /// `Tagged = type { Tagged(n: u64, same: ghost Equal(n, n)) }`: its erased field
    /// has a type that mentions the other.
    pub tagged: TypeConId,
    pub tagged_of: CtorId,
    kinds: BTreeMap<GlobalId, Kind>,
}

impl Fm {
    /// The fixture, with the table of actions as the declarations make it:
    /// each function that takes or gives a token is one.
    pub fn new() -> Fm {
        let c = Cells::new();
        let unset = GlobalId::new(0);
        let (no_type, no_ctor) = (TypeConId::new(0), CtorId::new(0));
        let mut fm = Fm {
            c,
            part_sum: unset,
            split_part: unset,
            halve: unset,
            res: unset,
            heap_token: unset,
            stake: unset,
            name: unset,
            point: no_type,
            point_of: no_ctor,
            rows: unset,
            buf: no_type,
            buf_of: no_ctor,
            keeper: no_type,
            keeper_of: no_ctor,
            staked: no_type,
            staked_of: no_ctor,
            held: no_type,
            held_of: no_ctor,
            tag: unset,
            stack: no_type,
            stack_of: no_ctor,
            tagged: no_type,
            tagged_of: no_ctor,
            kinds: BTreeMap::new(),
        };
        // `u64` is the definition of a type, erased by its type (`lang.md`
        // 1.2): the table of kinds says so, as the checker's does.
        fm.kinds.insert(fm.c.u64, Kind::Erased);
        let part = E::Closed(fm.c.part_ty);
        fm.part_sum = fm.c.part_sum;

        let sort = E::Closed(fm.c.b.sort());
        let summed = call(E::Global(fm.part_sum), &[v("p"), v("q")]);
        let taken = fm.access(v("T"), v("at"), v("content"), summed);
        let given = tuple_ty(&[
            ("#left", fm.access(v("T"), v("at"), v("content"), v("p"))),
            ("#right", fm.access(v("T"), v("at"), v("content"), v("q"))),
        ]);
        fm.split_part = fm.declare(
            "split_part",
            &[
                plain("T", sort),
                plain("at", fm.ref_of(v("T"))),
                plain("content", fm.content(v("T"))),
                plain("p", part.clone()),
                plain("q", part),
                plain("splits", call(E::Global(fm.c.splits), &[v("T")])),
                plain("access", taken),
            ],
            given,
            PiClass::Tracked,
        );

        let sort = E::Closed(fm.c.b.sort());
        let halves = tuple_ty(&[
            ("#left", fm.access(v("T"), v("at"), v("content"), half())),
            ("#right", fm.access(v("T"), v("at"), v("content"), half())),
        ]);
        fm.halve = fm.declare(
            "halve",
            &[
                plain("T", sort),
                plain("at", fm.ref_of(v("T"))),
                plain("content", fm.content(v("T"))),
                plain("access", fm.access(v("T"), v("at"), v("content"), whole())),
            ],
            halves,
            PiClass::Tracked,
        );

        fm.res = fm.family("Res", &[], SortClass::One);
        let tracked = fm.c.b.sort_of(SortClass::Tracked);
        fm.heap_token = fm.c.b.declare("Heap", tracked);
        let zero = fm.c.b.sort_of(SortClass::Zero);
        let name_ty = fm.c.b.declare("Name", zero);
        let name_ty = fm.c.b.global(name_ty);
        fm.name = fm.c.b.declare("name", name_ty);
        let tracked = E::Closed(fm.c.b.sort_of(SortClass::Tracked));
        let part = E::Closed(fm.c.part_ty);
        fm.stake = fm.declare(
            "Stake",
            &[plain("name", E::Closed(name_ty)), plain("part", part)],
            tracked,
            PiClass::Computed,
        );
        fm.kinds.insert(fm.stake, Kind::Erased);
        fm.c.b
            .signature
            .builtins_mut()
            .set(Known::InvariantStake, Found::Global(fm.stake));
        let u64_ty = fm.u64();

        (fm.point, fm.point_of) = fm.record(
            "Point",
            &[],
            &[plain("x", u64_ty.clone()), plain("y", u64_ty.clone())],
        );
        fm.rows = fm.family("Rows", &[plain("n", u64_ty.clone())], SortClass::Many);
        (fm.buf, fm.buf_of) = fm.record(
            "Buf",
            &[],
            &[
                plain("capacity", u64_ty.clone()),
                plain("data", call(E::Global(fm.rows), &[v("capacity")])),
            ],
        );
        (fm.keeper, fm.keeper_of) = fm.record(
            "Keeper",
            &[],
            &[
                plain("n", u64_ty.clone()),
                plain("heap", E::Global(fm.heap_token)),
            ],
        );
        let stake = call(E::Global(fm.stake), &[E::Global(fm.name), whole()]);
        (fm.staked, fm.staked_of) = fm.record(
            "Staked",
            &[],
            &[plain("n", u64_ty.clone()), plain("stake", stake)],
        );
        let inside = fm.access(
            u64_ty.clone(),
            v("at"),
            fm.init(u64_ty.clone(), v("value")),
            whole(),
        );
        (fm.held, fm.held_of) = fm.record(
            "Held",
            &[ghost("at", fm.ref_of(u64_ty.clone()))],
            &[
                plain("n", u64_ty.clone()),
                ghost("value", u64_ty.clone()),
                plain("access", inside),
            ],
        );
        fm.tag = fm.family("Tag", &[plain("n", u64_ty.clone())], SortClass::Many);
        (fm.stack, fm.stack_of) = fm.record(
            "Stack",
            &[ghost("items", u64_ty.clone())],
            &[
                plain("top", u64_ty.clone()),
                plain("tag", call(E::Global(fm.tag), &[v("items")])),
            ],
        );
        let same = fm.eq(u64_ty.clone(), v("n"), v("n"));
        (fm.tagged, fm.tagged_of) =
            fm.record("Tagged", &[], &[plain("n", u64_ty), ghost("same", same)]);

        let actions = [
            fm.c.read,
            fm.c.move_out,
            fm.c.write,
            fm.c.forget,
            fm.c.thaw,
            fm.split_part,
            fm.halve,
        ];
        for id in actions {
            fm.action(id);
        }
        fm
    }

    // ---- terms -------------------------------------------------------------

    /// The term `e` in the core, under the binders of `scope`.
    pub fn term(&mut self, scope: &mut Scope, e: &E) -> TermId {
        let b = &mut self.c.b;
        match e {
            E::Var(name) => scope.var(b, name),
            E::Closed(term) => *term,
            E::Global(id) => b.global(*id),
            E::Ctor(id) => b.ctor(*id),
            E::Con(id) => b.type_con(*id),
            E::Lit(value) => b.u64_lit(*value),
            E::Part(numerator, denominator) => b.part(*numerator, *denominator),
            E::App(head, args) => {
                let head = self.term(scope, head);
                let args: Vec<TermId> = args.iter().map(|arg| self.term(scope, arg)).collect();
                self.c.b.app(head, &args)
            }
            E::Proj(base, number) => {
                let base = self.term(scope, base);
                self.c.b.proj(base, *number, "field")
            }
            E::TupleTy(list) => {
                let depth = scope.len();
                let list: Vec<Param> = list
                    .iter()
                    .map(|(name, written, ty)| (name.as_str(), *written, ty.clone()))
                    .collect();
                let binders = self.binders(scope, &list);
                scope.truncate(depth);
                self.c.b.tuple_ty(&binders)
            }
            E::Tuple(ty, fields) => {
                let ty = self.term(scope, ty);
                let fields: Vec<TermId> =
                    fields.iter().map(|field| self.term(scope, field)).collect();
                self.c.b.tuple(ty, &fields)
            }
            E::Let(name, ty, value, body) => {
                let ty = self.term(scope, ty);
                let value = self.term(scope, value);
                scope.push(name);
                let body = self.term(scope, body);
                scope.truncate(scope.len() - 1);
                self.c.b.let_in(name, ty, value, body)
            }
            E::Pi(list, result) | E::Lam(list, result) => {
                let depth = scope.len();
                let list: Vec<Param> = list
                    .iter()
                    .map(|(name, written, ty)| (name.as_str(), *written, ty.clone()))
                    .collect();
                let binders = self.binders(scope, &list);
                let under = self.term(scope, result);
                scope.truncate(depth);
                match e {
                    E::Pi(..) => self.c.b.pi(&binders, under),
                    _ => self.c.b.lam(&binders, under),
                }
            }
            E::Match(scrutinee, ty, type_con, motive, branches) => {
                let scrutinee_term = self.term(scope, scrutinee);
                // The motive stands under the scrutinee, which it does not
                // name here.
                scope.push("#scrutinee");
                let motive = self.term(scope, motive);
                scope.truncate(scope.len() - 1);
                let mut bodies = Vec::with_capacity(branches.len());
                let mut facts = Vec::with_capacity(branches.len());
                for (ctor, taken, body) in branches {
                    let fact = self.eq((**ty).clone(), (**scrutinee).clone(), taken.clone());
                    facts.push(self.term(scope, &fact));
                    scope.push("#same");
                    bodies.push((*ctor, self.term(scope, body)));
                    scope.truncate(scope.len() - 1);
                }
                let mut matched = self
                    .c
                    .b
                    .match_on(scrutinee_term, *type_con, motive, &bodies);
                for (number, fact) in facts.into_iter().enumerate() {
                    let same = self.c.b.erased("#same", fact);
                    matched = self.c.b.with_hypotheses(matched, number, &[same]);
                }
                let ty = self.term(scope, ty);
                crate::fixture::traced(&mut self.c.b, matched, ty)
            }
            E::Fields(scrutinee, motive, names, body) => {
                let scrutinee = self.term(scope, scrutinee);
                scope.push("#scrutinee");
                let motive = self.term(scope, motive);
                scope.truncate(scope.len() - 1);
                for name in names {
                    scope.push(name);
                }
                let body = self.term(scope, body);
                scope.truncate(scope.len() - names.len());
                let names: Vec<&str> = names.iter().map(String::as_str).collect();
                let arm = Arm {
                    ctor: None,
                    names: &names,
                    body,
                };
                self.c
                    .b
                    .match_full(scrutinee, None, "#scrutinee", motive, &[arm], None)
            }
            E::Cell(ty) => {
                let ty = self.term(scope, ty);
                self.c.b.cell_of(ty)
            }
            E::Frame(at) => {
                let at = self.term(scope, at);
                self.c.b.frame_ty(at)
            }
            E::End(frame, access) => {
                let frame = self.term(scope, frame);
                let access = self.term(scope, access);
                self.c.b.end(frame, access)
            }
            E::Field(at, number) => {
                let at = self.term(scope, at);
                self.c.b.field_ref(at, *number, "field")
            }
            E::Cut(access) => {
                let access = self.term(scope, access);
                self.c.b.cut(access)
            }
            E::Mend(content, shell, pieces) => {
                let content = self.term(scope, content);
                let shell = self.term(scope, shell);
                let pieces: Vec<TermId> =
                    pieces.iter().map(|piece| self.term(scope, piece)).collect();
                self.c.b.mend(content, shell, &pieces)
            }
            E::Str(text) => b.str_lit(text),
            E::Bytes(text) => b.str_bytes(text),
            E::Frozen(text) => b.str_frozen(text),
            E::ConstantRef(global) => b.constant_ref(*global),
            E::ConstantFrozen(global) => b.constant_frozen(*global),
            E::ValueRef(ty, value) => {
                let ty = self.term(scope, ty);
                let value = self.term(scope, value);
                self.c.b.value_ref(ty, value)
            }
            E::ValueFrozen(ty, value) => {
                let ty = self.term(scope, ty);
                let value = self.term(scope, value);
                self.c.b.value_frozen(ty, value)
            }
            E::Here(inner) => {
                let term = self.term(scope, inner);
                let Some(node) = self.c.b.store.term(term) else {
                    panic!("the store does not hold that term");
                };
                self.c.b.add_at(node, HERE)
            }
        }
    }

    /// The binders of a telescope, each type under the names of the ones
    /// before it. The names stay in `scope`.
    fn binders(&mut self, scope: &mut Scope, list: &[Param]) -> Vec<Binder> {
        let mut binders = Vec::with_capacity(list.len());
        for (name, written, ty) in list {
            let ty = self.term(scope, ty);
            binders.push(self.c.b.written(*written, name, ty));
            scope.push(name);
        }
        binders
    }

    /// `u64`.
    pub fn u64(&self) -> E {
        E::Closed(self.c.u64_ty)
    }

    /// `Unit`.
    pub fn unit(&self) -> E {
        E::Con(self.c.unit)
    }

    /// `Pointer(ty)`.
    pub fn ref_of(&self, ty: E) -> E {
        call(E::Global(self.c.ref_type), &[ty])
    }

    /// `Content(ty)`.
    pub fn content(&self, ty: E) -> E {
        call(E::Con(self.c.content), &[ty])
    }

    /// `.Initialized(value)` at `Content(ty)`.
    pub fn init(&self, ty: E, value: E) -> E {
        call(E::Ctor(self.c.init), &[ty, value])
    }

    /// `.Uninitialized` at `Content(ty)`.
    pub fn uninit(&self, ty: E) -> E {
        call(E::Ctor(self.c.uninit), &[ty])
    }

    /// `Access(ty, at, content, part)`.
    pub fn access(&self, ty: E, at: E, content: E, part: E) -> E {
        call(E::Global(self.c.access), &[ty, at, content, part])
    }

    /// `Shell(ty, at, content, part, taken, .None)`, with `taken` the `List`
    /// of `.Piece(T, x)` of each pair `(T, x)` in order, keeping no
    /// constructor beside its content.
    pub fn shell(&self, ty: E, at: E, content: E, part: E, taken: &[(E, E)]) -> E {
        let piece = E::Con(self.c.piece);
        let nil = call(E::Ctor(self.c.nil), std::slice::from_ref(&piece));
        let taken = taken.iter().rev().fold(nil, |rest, (token_ty, token)| {
            let head = call(E::Ctor(self.c.piece_of), &[token_ty.clone(), token.clone()]);
            call(E::Ctor(self.c.cons), &[piece.clone(), head, rest])
        });
        let kept = call(E::Ctor(self.c.option_none), &[E::Con(self.c.nat)]);
        call(
            E::Global(self.c.shell),
            &[ty, at, content, part, taken, kept],
        )
    }

    /// `Equal(ty, left, right)`.
    pub fn eq(&self, ty: E, left: E, right: E) -> E {
        call(E::Con(self.c.eq), &[ty, left, right])
    }

    /// `.Reflexivity`, of `Equal(ty, value, value)`.
    pub fn refl(&self, ty: E, value: E) -> E {
        call(E::Ctor(self.c.refl), &[ty, value])
    }

    /// `.Full(value)`, the proof that `.Initialized(value)` is full.
    pub fn full(&self, ty: E, value: E) -> E {
        call(E::Ctor(self.c.full_of), &[ty, value])
    }

    /// What the cell of a local of type `ty` gives: its address, its whole
    /// access, empty, and its frame mark.
    pub fn cell_ty(&self, ty: E) -> E {
        let empty = self.access(ty.clone(), v("#at"), self.uninit(ty.clone()), whole());
        tuple_ty(&[
            ("#at", self.ref_of(ty)),
            ("#access", empty),
            ("#frame", frame(v("#at"))),
        ])
    }

    /// `write(ty, at, access, value)`, over `.Uninitialized`.
    pub fn write(&self, ty: E, at: E, access: E, value: E) -> E {
        call(E::Global(self.c.write), &[ty, at, access, value])
    }

    /// `forget(ty, at, content, access)`, of a content of class `free`. A
    /// write over such a content is `forget` then `write` (`lang.md` 2.10).
    pub fn forget(&self, ty: E, at: E, content: E, access: E) -> E {
        call(E::Global(self.c.forget), &[ty, at, content, access])
    }

    /// What a `forget` gives: the access to the cell, empty.
    pub fn forgotten(&self, ty: E, at: E) -> E {
        let empty = self.uninit(ty.clone());
        tuple_ty(&[("#access", self.access(ty, at, empty, whole()))])
    }

    /// What a write of `value` gives: the access to the cell, full.
    pub fn written(&self, ty: E, at: E, value: E) -> E {
        let full = self.init(ty.clone(), value);
        tuple_ty(&[("#access", self.access(ty, at, full, whole()))])
    }

    /// `read(ty, at, .Initialized(value), part, .Full(value), access)`.
    pub fn read(&self, ty: E, at: E, value: E, part: E, access: E) -> E {
        let content = self.init(ty.clone(), value.clone());
        let full = self.full(ty.clone(), value);
        call(
            E::Global(self.c.read),
            &[ty, at, content, part, full, access],
        )
    }

    /// What a read of a cell that holds `value` gives: the value, the
    /// equation between it and the content, and the access as it was.
    pub fn read_gives(&self, ty: E, at: E, value: E, part: E) -> E {
        let content = self.init(ty.clone(), value);
        let got = self.init(ty.clone(), v("#got"));
        let same = self.eq(self.content(ty.clone()), got, content.clone());
        tuple_ty(&[
            ("#got", ty.clone()),
            ("#same", same),
            ("#access", self.access(ty, at, content, part)),
        ])
    }

    /// `move_out(ty, at, .Initialized(value), .Full(value), access)`.
    pub fn move_out(&self, ty: E, at: E, value: E, access: E) -> E {
        let content = self.init(ty.clone(), value.clone());
        let full = self.full(ty.clone(), value);
        call(E::Global(self.c.move_out), &[ty, at, content, full, access])
    }

    /// What a move out of a cell that holds `value` gives: the value, the
    /// equation, and the access to the cell, empty.
    pub fn move_out_gives(&self, ty: E, at: E, value: E) -> E {
        let content = self.init(ty.clone(), value);
        let got = self.init(ty.clone(), v("#got"));
        let same = self.eq(self.content(ty.clone()), got, content);
        let empty = self.uninit(ty.clone());
        tuple_ty(&[
            ("#got", ty.clone()),
            ("#same", same),
            ("#access", self.access(ty, at, empty, whole())),
        ])
    }

    /// A hole decided to hold `Splits(ty)` by looking at `ty`, a closed
    /// type.
    pub fn splits(&mut self, ty: E, origin: Option<Origin>) -> E {
        let goal = call(E::Global(self.c.splits), &[ty]);
        self.decided(&[], goal, Evidence::Splits, origin)
    }

    /// A hole decided to hold `goal` under `locals` by that evidence: a
    /// function of the locals, which a term applies to them.
    pub fn decided(
        &mut self,
        locals: &[Param],
        goal: E,
        evidence: Evidence,
        origin: Option<Origin>,
    ) -> E {
        self.decided_from(locals, &[], goal, evidence, origin)
    }

    /// The same, of a hole that read those hypotheses: each a term under
    /// the locals, whose type is the fact.
    pub fn decided_from(
        &mut self,
        locals: &[Param],
        hypotheses: &[E],
        goal: E,
        evidence: Evidence,
        origin: Option<Origin>,
    ) -> E {
        let mut scope = Scope::new();
        let binders = self.binders(&mut scope, locals);
        let hypotheses: Vec<TermId> = hypotheses
            .iter()
            .map(|hypothesis| self.term(&mut scope, hypothesis))
            .collect();
        let goal = self.term(&mut scope, &goal);
        let goal = match binders.as_slice() {
            [] => goal,
            binders => self.c.b.pi(binders, goal),
        };
        // Each certificate gets the atoms and the sources the checker reads.
        let evidence =
            super::fixture::read_with_checker(&mut self.c.b, goal, &hypotheses, evidence);
        let hypotheses = self.c.b.store.add_terms(&hypotheses);
        let certificate = Some(self.c.b.store.add_evidence(evidence));
        let id = self.c.b.store.add_decided(DecidedData {
            goal,
            hypotheses,
            certificate,
        });
        let node = lus_term::term::Term::Decided(id);
        E::Closed(match origin {
            Some(origin) => self.c.b.add_at(node, origin),
            None => self.c.b.add(node),
        })
    }

    // ---- declarations --------------------------------------------------------

    /// `external name: function (binders) -> result`, of that class.
    pub fn declare(
        &mut self,
        name: &str,
        binders: &[Param],
        result: E,
        class: PiClass,
    ) -> GlobalId {
        let mut scope = Scope::new();
        let binders = self.binders(&mut scope, binders);
        let result = self.term(&mut scope, &result);
        let ty = self.c.b.pi_of(&binders, result, class);
        self.c.b.declare(name, ty)
    }

    /// `name = c type (params) { name }`: a type of the class `sort` gives
    /// whose one constructor has no field, so it has no size. The global is
    /// the definition the type is the value of.
    pub fn family(&mut self, name: &str, params: &[Param], sort: SortClass) -> GlobalId {
        let class = match sort {
            SortClass::One => Class::One,
            SortClass::Many => Class::Many,
            _ => panic!("a family here is of class `linear` or `free`"),
        };
        let mut scope = Scope::new();
        let binders = self.binders(&mut scope, params);
        let type_con = self.c.b.declare_type_of(name, &binders, &[], Some(class));
        let _ = self.c.b.declare_ctor(type_con, name, &[], &[]);
        let sort = self.c.b.sort_of(sort);
        let id = if binders.is_empty() {
            let body = self.c.b.type_con(type_con);
            self.c.b.define(name, sort, body)
        } else {
            let args: Vec<E> = params.iter().map(|param| v(param.0)).collect();
            let applied = self.term(&mut scope, &E::App(Box::new(E::Con(type_con)), args));
            let ty = self.c.b.pi_of(&binders, sort, PiClass::Computed);
            let body = self.c.b.lam(&binders, applied);
            self.c.b.define(name, ty, body)
        };
        self.kinds.insert(id, Kind::Erased);
        id
    }

    /// `name = type (params) { name(fields) }`: a record, with the class its
    /// fields give.
    pub fn record(
        &mut self,
        name: &str,
        params: &[Param],
        fields: &[Param],
    ) -> (TypeConId, CtorId) {
        let mut scope = Scope::new();
        let params = self.binders(&mut scope, params);
        let type_con = self.c.b.declare_type(name, &params, &[]);
        let fields = self.binders(&mut scope, fields);
        let ctor = self.c.b.declare_ctor(type_con, name, &fields, &[]);
        (type_con, ctor)
    }

    /// `name = function (binders) -> result { body };`, which runs.
    pub fn function(&mut self, name: &str, binders: &[Param], result: E, body: E) -> GlobalId {
        let mut scope = Scope::new();
        let binders = self.binders(&mut scope, binders);
        let result = self.term(&mut scope, &result);
        let body = self.term(&mut scope, &body);
        let ty = self.c.b.pi_of(&binders, result, PiClass::Computed);
        let value = self.c.b.lam(&binders, body);
        let id = self.c.b.define(name, ty, value);
        self.kinds.insert(id, Kind::Runs);
        id
    }

    /// `name: ty = body;`, a value in the program.
    pub fn value(&mut self, name: &str, ty: E, body: E) -> GlobalId {
        let id = self.fact(name, ty, body);
        self.kinds.insert(id, Kind::Runs);
        id
    }

    /// `name: ty = body;`, an erased definition.
    pub fn fact(&mut self, name: &str, ty: E, body: E) -> GlobalId {
        let mut scope = Scope::new();
        let ty = self.term(&mut scope, &ty);
        let body = self.term(&mut scope, &body);
        let id = self.c.b.define(name, ty, body);
        self.kinds.insert(id, Kind::Erased);
        id
    }

    /// `name = function (binders) -> result { body };`, an erased function.
    pub fn lemma(&mut self, name: &str, binders: &[Param], result: E, body: E) -> GlobalId {
        let id = self.function(name, binders, result, body);
        self.kinds.insert(id, Kind::Erased);
        id
    }

    /// `name = tracked function (binders) -> result { body };`: it emits no
    /// code and counts its tokens, and it is an action.
    pub fn tracked(&mut self, name: &str, binders: &[Param], result: E, body: E) -> GlobalId {
        let mut scope = Scope::new();
        let binders = self.binders(&mut scope, binders);
        let result = self.term(&mut scope, &result);
        let body = self.term(&mut scope, &body);
        let ty = self.c.b.pi_of(&binders, result, PiClass::Tracked);
        let value = self.c.b.lam(&binders, body);
        let id = self.c.b.define(name, ty, value);
        self.kinds.insert(id, Kind::Tracked);
        self.action(id);
        id
    }

    /// `external PartLessOrEqual: function (p: Part, q: Part) -> ghost Type`, the order of
    /// parts, known to the checker by its name (`lang.md` 2.10).
    pub fn part_le(&mut self) -> GlobalId {
        let part = E::Closed(self.c.part_ty);
        let zero = E::Closed(self.c.b.sort_of(SortClass::Zero));
        let binders = [plain("p", part.clone()), plain("q", part)];
        let id = self.declare("PartLessOrEqual", &binders, zero, PiClass::Computed);
        self.c
            .b
            .signature
            .builtins_mut()
            .set(Known::MemoryPartLessOrEqual, Found::Global(id));
        id
    }

    /// ```text
    /// cast = function (T: Type, from: ghost T, to: ghost T, Family: function (x: T) -> Type,
    ///                  value: Family(from), eq: ghost Eq(from, to)) -> Family(to) {
    ///     match eq { .Reflexivity { value } }
    /// };
    /// ```
    /// Transport along a proof of an equation (`lang.md` section 3).
    pub fn cast(&mut self) -> GlobalId {
        let sort = E::Closed(self.c.b.sort());
        let any = E::Closed(self.c.b.sort());
        let family = E::Pi(
            vec![("x".to_string(), Written::None, v("T"))],
            Box::new(any),
        );
        let params = [
            plain("T", sort),
            ghost("from", v("T")),
            ghost("to", v("T")),
            plain("Family", family),
            plain("value", call(v("Family"), &[v("from")])),
            ghost("equal", self.eq(v("T"), v("from"), v("to"))),
        ];
        let result = call(v("Family"), &[v("to")]);
        let proved = self.eq(v("T"), v("from"), v("to"));
        let body = E::Match(
            Box::new(v("equal")),
            Box::new(proved),
            self.c.eq,
            Box::new(result.clone()),
            vec![(self.c.refl, self.refl(v("T"), v("from")), v("value"))],
        );
        self.function("cast", &params, result, body)
    }

    /// `external NoSize: function (T: Type) -> ghost Type`, known to the checker
    /// by its name (`lang.md` 3.3).
    pub fn no_size(&mut self) -> GlobalId {
        let sort = E::Closed(self.c.b.sort());
        let zero = E::Closed(self.c.b.sort_of(SortClass::Zero));
        let id = self.declare("NoSize", &[plain("T", sort)], zero, PiClass::Computed);
        self.c
            .b
            .signature
            .builtins_mut()
            .set(Known::PreludeNoSize, Found::Global(id));
        id
    }

    /// The same function, said to be an action in the table of actions: it
    /// takes or gives a token, or binds the cell of a local.
    pub fn acting(&mut self, name: &str, binders: &[Param], result: E, body: E) -> GlobalId {
        let id = self.function(name, binders, result, body);
        self.action(id);
        id
    }

    /// Says the global is an action in the table of actions.
    pub fn action(&mut self, id: GlobalId) {
        if self.c.b.signature.set_action(id).is_err() {
            panic!("the signature does not hold that global");
        }
    }

    // ---- the answers of the checker ------------------------------------------

    /// The answers a test gives: every definition one that runs, and no
    /// parameter marked positive.
    pub fn info(&self) -> CheckInfo {
        let store = &self.c.b.store;
        let signature = &self.c.b.signature;
        let globals = signature.global_count();
        let kind = |index| {
            self.kinds
                .get(&GlobalId::new(index))
                .copied()
                .unwrap_or_default()
        };
        let positive_params = (0..signature.type_con_count())
            .map(|index| {
                let params = signature
                    .type_con(TypeConId::new(index))
                    .map_or(0, |decl| store.telescope_len(decl.own_params));
                vec![false; params as usize]
            })
            .collect();
        CheckInfo {
            erased: (0..globals).map(kind).collect(),
            may_not_end: vec![false; globals as usize],
            positive_params,
            ..CheckInfo::default()
        }
    }

    /// Says that the table of kinds holds `kind` for the global `id`.
    pub fn set_kind(&mut self, id: GlobalId, kind: Kind) {
        self.kinds.insert(id, kind);
    }

    /// What the kernel says of the whole program, declarations included, in
    /// the order they were declared.
    pub fn run(&self) -> Result<(), Vec<Refusal>> {
        let globals: Vec<GlobalId> = (0..self.c.b.signature.global_count())
            .map(GlobalId::new)
            .collect();
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| self.c.b.text(name) == "self";
        // The definition named `main` is `main` (`lang.md` 4.2).
        let mains: Vec<GlobalId> = globals
            .iter()
            .copied()
            .filter(|id| {
                let decl = self.c.b.signature.global(*id);
                decl.is_some_and(|decl| self.c.b.text(decl.name) == "main")
            })
            .collect();
        // The error the writer is shown is what the refusal says; these
        // tests read where and why the kernel stopped.
        check_program(
            &self.c.b.store,
            &self.c.b.signature,
            &self.info(),
            &globals,
            &some_value,
            &mains,
        )
        .map_err(|refusals| {
            refusals
                .into_iter()
                .map(|refusal| Refusal {
                    error: None,
                    ..refusal
                })
                .collect()
        })
    }

    /// The kernel says yes.
    pub fn accepted(&self) {
        assert_eq!(self.run(), Ok(()));
    }

    /// The kernel refuses `global`, at `HERE`, for that reason, and nothing
    /// else.
    pub fn refused(&self, global: GlobalId, why: Why) {
        let expected = Refusal {
            origin: HERE,
            global,
            why,
            error: None,
        };
        assert_eq!(self.run(), Err(vec![expected]));
    }

    /// The kernel refuses `global` for that reason, at whatever place, and
    /// nothing else.
    pub fn refused_for(&self, global: GlobalId, why: Why) {
        let found = self.run().map_err(|refusals| {
            refusals
                .iter()
                .map(|refusal| (refusal.global, refusal.why))
                .collect::<Vec<_>>()
        });
        assert_eq!(found, Err(vec![(global, why)]));
    }
}

// ---- the programs ------------------------------------------------------------

/// What a local program does with its cell beside writing it and ending it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Local {
    /// Written, read and ended.
    Kept,
    /// Read before it is written, through the access of the empty cell.
    ReadEmpty,
    /// The access the write gave is given to a second read.
    AccessUsedAgain,
    /// The cell is ended with a half of its access.
    EndedBelowWhole,
    /// The frame mark is bound to a name.
    MarkOutsideAnEnd,
    /// The cell is ended twice, each time with a whole access.
    MarkUsedTwice,
    /// The cell is never ended: its access is given away.
    MarkDropped,
}

/// ```text
/// local = function () -> u64 {
///     x = cell(u64);
///     w = write(x.at, x.access, 7);
///     r = read(x.at, w.access);
///     done = end(x.frame, r.access);
///     r.got
/// };
/// ```
pub fn local(how: Local) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let seven = lit(7);
    let at = of("x", 0);
    let full = fm.init(u.clone(), seven.clone());
    let read_gives = fm.read_gives(u.clone(), at.clone(), seven.clone(), whole());
    let whole_access = fm.access(u.clone(), at.clone(), full.clone(), whole());
    // `sink` takes an access and gives nothing, and `forge` makes one: what
    // a broken program needs to use the mark alone twice, or never.
    let sort = E::Closed(fm.c.b.sort());
    let any = fm.access(v("T"), v("at"), v("content"), v("part"));
    let token = [
        plain("T", sort),
        plain("at", fm.ref_of(v("T"))),
        plain("content", fm.content(v("T"))),
        plain("part", E::Closed(fm.c.part_ty)),
    ];
    let mut taken = token.to_vec();
    taken.push(plain("access", any.clone()));
    let sink = fm.declare("sink", &taken, fm.unit(), PiClass::Tracked);
    let forge = fm.declare("forge", &token, any, PiClass::Tracked);
    fm.action(sink);
    fm.action(forge);
    let sink = |part: E, access: E| {
        call(
            E::Global(sink),
            &[u.clone(), at.clone(), full.clone(), part, access],
        )
    };

    let mut bindings = vec![
        ("x", fm.cell_ty(u.clone()), cell(u.clone())),
        (
            "w",
            fm.written(u.clone(), at.clone(), seven.clone()),
            fm.write(u.clone(), at.clone(), of("x", 1), seven.clone()),
        ),
        (
            "r",
            read_gives.clone(),
            fm.read(u.clone(), at.clone(), seven.clone(), whole(), of("w", 0)),
        ),
    ];
    let ended = ("done", fm.unit(), end(of("x", 2), of("r", 2)));
    match how {
        Local::Kept => bindings.push(ended),
        Local::ReadEmpty => {
            let early = fm.read(
                u.clone(),
                at.clone(),
                seven.clone(),
                whole(),
                here(of("x", 1)),
            );
            bindings.truncate(1);
            bindings.push(("r", read_gives, early));
            bindings.push(ended);
        }
        Local::AccessUsedAgain => {
            let again = fm.read(
                u.clone(),
                at.clone(),
                seven.clone(),
                whole(),
                here(of("w", 0)),
            );
            bindings.push(("again", read_gives, again));
            bindings.push(("kept", fm.unit(), sink(whole(), of("again", 2))));
            bindings.push(ended);
        }
        Local::EndedBelowWhole => {
            let a_half = fm.access(u.clone(), at.clone(), full.clone(), half());
            let halves = tuple_ty(&[("#left", a_half.clone()), ("#right", a_half)]);
            let split = call(
                E::Global(fm.halve),
                &[u.clone(), at.clone(), full.clone(), of("r", 2)],
            );
            bindings.push(("halves", halves, split));
            bindings.push(("kept", fm.unit(), sink(half(), of("halves", 1))));
            bindings.push(("done", fm.unit(), end(of("x", 2), here(of("halves", 0)))));
        }
        Local::MarkOutsideAnEnd => {
            bindings.push(("mark", frame(at.clone()), here(of("x", 2))));
            bindings.push(("done", fm.unit(), end(v("mark"), of("r", 2))));
        }
        Local::MarkUsedTwice => {
            let forged = call(
                E::Global(forge),
                &[u.clone(), at.clone(), full.clone(), whole()],
            );
            bindings.push(ended);
            bindings.push(("other", whole_access, forged));
            bindings.push(("twice", fm.unit(), end(here(of("x", 2)), v("other"))));
        }
        Local::MarkDropped => bindings.push(("done", fm.unit(), sink(whole(), of("r", 2)))),
    }
    let body = block(&bindings, of("r", 0));
    let id = fm.acting("local", &[], u.clone(), body);
    (fm, id)
}

/// How a resource leaves its cell before the cell ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Resource {
    /// Moved out, so the cell ends empty.
    MovedOut,
    /// Left in the cell, which ends full.
    Left,
}

/// ```text
/// keep = function (r: Res) -> Res {
///     x = cell(Res);
///     w = write(x.at, x.access, r);
///     m = move_out(x.at, w.access);
///     done = end(x.frame, m.access);
///     m.got
/// };
/// ```
/// With the resource left in the cell, the end takes `w.access` and the
/// function gives nothing back.
pub fn resource(how: Resource) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let res = E::Global(fm.res);
    let at = of("x", 0);
    let mut bindings = vec![
        ("x", fm.cell_ty(res.clone()), cell(res.clone())),
        (
            "w",
            fm.written(res.clone(), at.clone(), v("r")),
            fm.write(res.clone(), at.clone(), of("x", 1), v("r")),
        ),
    ];
    let (result, value) = match how {
        Resource::MovedOut => {
            bindings.push((
                "m",
                fm.move_out_gives(res.clone(), at.clone(), v("r")),
                fm.move_out(res.clone(), at.clone(), v("r"), of("w", 0)),
            ));
            bindings.push(("done", fm.unit(), end(of("x", 2), of("m", 2))));
            (res.clone(), of("m", 0))
        }
        Resource::Left => {
            bindings.push(("done", fm.unit(), end(of("x", 2), here(of("w", 0)))));
            (fm.unit(), v("done"))
        }
    };
    let body = block(&bindings, value);
    let id = fm.acting("keep", &[plain("r", res)], result, body);
    (fm, id)
}

/// Which frame mark the end of the second cell of [`two_cells`] takes, and
/// which access the end of the first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TwoCells {
    /// Each end takes the mark and the access of its own cell.
    Kept,
    /// The end of the first cell takes the access of the second.
    AccessOfTheOther,
    /// The end of the first cell takes the frame mark of the second.
    MarkOfTheOther,
}

/// ```text
/// two = function () -> Unit {
///     x = cell(u64);
///     y = cell(u64);
///     first = end(x.frame, x.access);
///     end(y.frame, y.access)
/// };
/// ```
pub fn two_cells(how: TwoCells) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let first = match how {
        TwoCells::Kept => end(of("x", 2), of("x", 1)),
        TwoCells::AccessOfTheOther => end(of("x", 2), here(of("y", 1))),
        TwoCells::MarkOfTheOther => end(of("y", 2), here(of("x", 1))),
    };
    let second = match how {
        TwoCells::Kept => end(of("y", 2), of("y", 1)),
        TwoCells::AccessOfTheOther => end(of("y", 2), of("x", 1)),
        TwoCells::MarkOfTheOther => end(of("x", 2), of("y", 1)),
    };
    let bindings = [
        ("x", fm.cell_ty(u.clone()), cell(u.clone())),
        ("y", fm.cell_ty(u.clone()), cell(u)),
        ("first", fm.unit(), first),
    ];
    let body = block(&bindings, second);
    let id = fm.acting("two", &[], fm.unit(), body);
    (fm, id)
}

/// What a program that cuts a `Point` and mends it does in between.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Point {
    /// Nothing is written: the mend gives back the content of the shell.
    Same,
    /// The field `x` is written, and the mend names the new content.
    Written,
    /// The two pieces are given to the mend in the other order.
    PiecesSwapped,
    /// The access of `y` stands for both fields.
    OneFieldTwice,
    /// The mend takes, for `x`, an access at another part than the shell.
    AnotherPart,
    /// The mend takes, for `x`, an access that holds another value than the
    /// content it names.
    AnotherContent,
    /// The mend names another content than the shell has, and its fields
    /// hold it.
    AnotherWhole,
}

/// ```text
/// point = function (p: Pointer(Point), old: ghost Point, other: ghost u64, q: ghost Part,
///                   access: Access(p, old, part),
///                   spare: Access(p.x, <a value>, <a part>))
///     -> Access(p, <the content>, part) {
///     c = cut(access);
///     mend(<the content>, c.shell, c.x, c.y)
/// };
/// ```
/// `spare` is the access a broken program gives the mend in the place of
/// the one the cut gave; a program that keeps the rules does not take it.
pub fn point(part: E, how: Point) -> (Fm, GlobalId) {
    point_as(part, how, false)
}

/// [`point`], written `tracked function` when `tracked` says so: a cut and
/// a mend run no code.
pub fn point_as(part: E, how: Point, tracked: bool) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.point);
    let old = fm.init(ty.clone(), v("old"));
    let x_at = field(v("p"), 0);
    let y_at = field(v("p"), 1);
    let x_access = |fm: &Fm, value: E, part: E| {
        fm.access(u.clone(), x_at.clone(), fm.init(u.clone(), value), part)
    };
    let pieces = tuple_ty(&[
        ("#x", x_access(&fm, of("old", 0), part.clone())),
        (
            "#y",
            fm.access(
                u.clone(),
                y_at,
                fm.init(u.clone(), of("old", 1)),
                part.clone(),
            ),
        ),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), part.clone(), &[]),
        ),
    ]);
    let changed = call(E::Ctor(fm.point_of), &[v("other"), of("old", 1)]);
    let changed = fm.init(ty.clone(), changed);
    let mut params = vec![
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty.clone()),
        ghost("other", u.clone()),
        ghost("q", E::Closed(fm.c.part_ty)),
        plain(
            "access",
            fm.access(ty.clone(), v("p"), old.clone(), part.clone()),
        ),
    ];
    let mut bindings = vec![("c", pieces, cut(v("access")))];
    let (content, given) = match how {
        Point::Same => (old, vec![of("c", 0), of("c", 1)]),
        Point::Written => {
            let nine = lit(9);
            bindings.push((
                "f",
                fm.forgotten(u.clone(), x_at.clone()),
                fm.forget(
                    u.clone(),
                    x_at.clone(),
                    fm.init(u.clone(), of("old", 0)),
                    of("c", 0),
                ),
            ));
            bindings.push((
                "w",
                fm.written(u.clone(), x_at.clone(), nine.clone()),
                fm.write(u.clone(), x_at.clone(), of("f", 0), nine.clone()),
            ));
            let written = call(E::Ctor(fm.point_of), &[nine, of("old", 1)]);
            (fm.init(ty.clone(), written), vec![of("w", 0), of("c", 1)])
        }
        Point::PiecesSwapped => (old, vec![here(of("c", 1)), of("c", 0)]),
        Point::OneFieldTwice => (old, vec![here(of("c", 1)), of("c", 1)]),
        Point::AnotherPart => {
            params.push(plain("spare", x_access(&fm, of("old", 0), E::Part(1, 3))));
            (old, vec![here(v("spare")), of("c", 1)])
        }
        Point::AnotherContent => {
            params.push(plain("spare", x_access(&fm, v("other"), part.clone())));
            (old, vec![here(v("spare")), of("c", 1)])
        }
        Point::AnotherWhole => {
            params.push(plain("spare", x_access(&fm, v("other"), part.clone())));
            (changed, vec![v("spare"), of("c", 1)])
        }
    };
    let result = fm.access(ty, v("p"), content.clone(), part);
    let mended = mend(content, of("c", 2), &given);
    let mended = match how {
        Point::AnotherWhole => here(mended),
        _ => mended,
    };
    let body = block(&bindings, mended);
    let id = if tracked {
        fm.tracked("point", &params, result, body)
    } else {
        fm.acting("point", &params, result, body)
    };
    (fm, id)
}

/// ```text
/// fill = function (p: Pointer(Point), access: Access(p, .Uninitialized)) -> Access(p, .Point(1, 2)) {
///     c = cut(access);
///     x = write(p.x, c.x, 1);
///     y = write(p.y, c.y, 2);
///     mend(.Point(1, 2), c.shell, x.access, y.access)
/// };
/// ```
/// With nothing written, the mend gives the empty record back.
pub fn fill(written: bool) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.point);
    let empty = fm.uninit(ty.clone());
    let at = |number| field(v("p"), number);
    let piece = |fm: &Fm, number| fm.access(u.clone(), at(number), fm.uninit(u.clone()), whole());
    let pieces = tuple_ty(&[
        ("#x", piece(&fm, 0)),
        ("#y", piece(&fm, 1)),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), empty.clone(), whole(), &[]),
        ),
    ]);
    let mut bindings = vec![("c", pieces, cut(v("access")))];
    let (content, given) = if written {
        for (name, number, value) in [("x", 0, 1), ("y", 1, 2)] {
            bindings.push((
                name,
                fm.written(u.clone(), at(number), lit(value)),
                fm.write(u.clone(), at(number), of("c", number), lit(value)),
            ));
        }
        let built = call(E::Ctor(fm.point_of), &[lit(1), lit(2)]);
        (fm.init(ty.clone(), built), vec![of("x", 0), of("y", 0)])
    } else {
        (empty.clone(), vec![of("c", 0), of("c", 1)])
    };
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        plain("access", fm.access(ty.clone(), v("p"), empty, whole())),
    ];
    let result = fm.access(ty, v("p"), content.clone(), whole());
    let body = block(&bindings, mend(content, of("c", 2), &given));
    let id = fm.acting("fill", &params, result, body);
    (fm, id)
}

/// ```text
/// grow = function (p: Pointer(Buf), old: ghost Buf, access: Access(p, old),
///                  cap: u64, data: Rows(cap), wide: u64, rows: Rows(wide))
///     -> Access(p, .Buf(cap, data)) {
///     c = cut(access);
///     emptied = forget(p.cap, c.cap);
///     first = write(p.cap, emptied.access, cap);
///     cleared = forget(p.data, c.data);
///     second = write(p.data, cleared.access, (cap, data));
///     mend(.Buf(cap, data), c.shell, first.access, second.access)
/// };
/// ```
/// The cell of `data` has the type of the field with `capacity` left out. With
/// `agree` off, it is written with `rows`, a value at another `capacity` than the
/// cell of `capacity` holds.
pub fn grow(agree: bool) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.buf);
    let rows = |of: E| call(E::Global(fm.rows), &[of]);
    let cell_ty = E::TupleTy(vec![
        ("#capacity".to_string(), Written::Ghost, u.clone()),
        ("self".to_string(), Written::None, rows(v("#capacity"))),
    ]);
    let old = fm.init(ty.clone(), v("old"));
    let cap_at = field(v("p"), 0);
    let data_at = field(v("p"), 1);
    let held = tuple(cell_ty.clone(), &[of("old", 0), of("old", 1)]);
    let held = fm.init(cell_ty.clone(), held);
    let pieces = tuple_ty(&[
        (
            "#capacity",
            fm.access(
                u.clone(),
                cap_at.clone(),
                fm.init(u.clone(), of("old", 0)),
                whole(),
            ),
        ),
        (
            "#data",
            fm.access(cell_ty.clone(), data_at.clone(), held.clone(), whole()),
        ),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), whole(), &[]),
        ),
    ]);
    let stored = if agree {
        tuple(cell_ty.clone(), &[v("capacity"), v("data")])
    } else {
        tuple(cell_ty.clone(), &[v("wide"), v("rows")])
    };
    let bindings = [
        ("c", pieces, cut(v("access"))),
        (
            "emptied",
            fm.forgotten(u.clone(), cap_at.clone()),
            fm.forget(
                u.clone(),
                cap_at.clone(),
                fm.init(u.clone(), of("old", 0)),
                of("c", 0),
            ),
        ),
        (
            "first",
            fm.written(u.clone(), cap_at.clone(), v("capacity")),
            fm.write(u.clone(), cap_at, of("emptied", 0), v("capacity")),
        ),
        (
            "cleared",
            fm.forgotten(cell_ty.clone(), data_at.clone()),
            fm.forget(cell_ty.clone(), data_at.clone(), held, of("c", 1)),
        ),
        (
            "second",
            fm.written(cell_ty.clone(), data_at.clone(), stored.clone()),
            fm.write(cell_ty, data_at, of("cleared", 0), stored),
        ),
    ];
    let built = call(E::Ctor(fm.buf_of), &[v("capacity"), v("data")]);
    let content = fm.init(ty.clone(), built);
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty.clone()),
        plain("access", fm.access(ty.clone(), v("p"), old, whole())),
        plain("capacity", u.clone()),
        plain("data", rows(v("capacity"))),
        plain("wide", u),
        plain("rows", rows(v("wide"))),
    ];
    let result = fm.access(ty, v("p"), content.clone(), whole());
    let pieces = [of("first", 0), here(of("second", 0))];
    let body = block(&bindings, mend(content, of("c", 2), &pieces));
    let id = fm.acting("grow", &params, result, body);
    (fm, id)
}

/// ```text
/// open = function (at: Pointer(u64), p: Pointer(Held(at)), old: ghost Held(at),
///                  access: Access(p, old, part)) -> Access(p, old, part) {
///     c = cut(access);
///     mend(old, c.shell, c.n, c.access)
/// };
/// ```
/// The token `old.access` comes out at the cut, at the part `inside`: its
/// own when the part is 1, and scaled by the part of the cell below it.
pub fn open(part: E, inside: E) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = call(E::Con(fm.held), &[v("at")]);
    let old = fm.init(ty.clone(), v("old"));
    let token = fm.access(u.clone(), v("at"), fm.init(u.clone(), of("old", 1)), inside);
    let pieces = tuple_ty(&[
        (
            "#n",
            fm.access(
                u.clone(),
                field(v("p"), 0),
                fm.init(u.clone(), of("old", 0)),
                part.clone(),
            ),
        ),
        ("#access", token),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), part.clone(), &[]),
        ),
    ]);
    let whole_access = fm.access(ty.clone(), v("p"), old.clone(), part);
    let params = [
        plain("at", fm.ref_of(u)),
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty),
        plain("access", whole_access.clone()),
    ];
    let bindings = [("c", pieces, here(cut(v("access"))))];
    let body = block(&bindings, mend(old, of("c", 2), &[of("c", 0), of("c", 1)]));
    let id = fm.acting("open", &params, whole_access, body);
    (fm, id)
}

/// ```text
/// keeper = function (p: Pointer(Keeper), old: ghost Keeper, q: ghost Part, access: Access(p, old, part))
///     -> Access(p, old, part) {
///     c = cut(access);
///     mend(old, c.shell, c.n, c.heap)
/// };
/// ```
/// A `Keeper` holds a `Heap`, a token with no part.
pub fn keeper(part: E) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.keeper);
    let old = fm.init(ty.clone(), v("old"));
    let pieces = tuple_ty(&[
        (
            "#n",
            fm.access(
                u.clone(),
                field(v("p"), 0),
                fm.init(u, of("old", 0)),
                part.clone(),
            ),
        ),
        ("#heap", E::Global(fm.heap_token)),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), part.clone(), &[]),
        ),
    ]);
    let whole_access = fm.access(ty.clone(), v("p"), old.clone(), part);
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty),
        ghost("q", E::Closed(fm.c.part_ty)),
        plain("access", whole_access.clone()),
    ];
    let bindings = [("c", pieces, here(cut(v("access"))))];
    let body = block(&bindings, mend(old, of("c", 2), &[of("c", 0), of("c", 1)]));
    let id = fm.acting("keeper", &params, whole_access, body);
    (fm, id)
}

/// ```text
/// staked = function (p: Pointer(Staked), old: ghost Staked, access: Access(p, old, part))
///     -> Access(p, old, part) {
///     c = cut(access);
///     mend(old, c.shell, c.n, c.stake)
/// };
/// ```
/// The `Stake` comes out at the cut at the part `inside`: its own when the
/// part is 1, and scaled by the part of the cell below it.
pub fn staked(part: E, inside: E) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.staked);
    let old = fm.init(ty.clone(), v("old"));
    let token = call(E::Global(fm.stake), &[E::Global(fm.name), inside]);
    let pieces = tuple_ty(&[
        (
            "#n",
            fm.access(
                u.clone(),
                field(v("p"), 0),
                fm.init(u, of("old", 0)),
                part.clone(),
            ),
        ),
        ("#stake", token),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), part.clone(), &[]),
        ),
    ]);
    let whole_access = fm.access(ty.clone(), v("p"), old.clone(), part);
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty),
        plain("access", whole_access.clone()),
    ];
    let bindings = [("c", pieces, here(cut(v("access"))))];
    let body = block(&bindings, mend(old, of("c", 2), &[of("c", 0), of("c", 1)]));
    let id = fm.acting("staked", &params, whole_access, body);
    (fm, id)
}

/// What the hole of [`whole_by_proof`] is decided with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Proof {
    /// The certificate that refutes the negated goal.
    Right,
    /// A certificate that names the two facts in the other order.
    Wrong,
    /// No hypothesis is given to the hole: the certificate names facts the
    /// problem does not have.
    NoHypothesis,
}

/// The certificate the hole of [`whole_by_proof`] is decided with.
pub fn proof_of_whole(how: Proof) -> Certificate {
    let (up, down) = match how {
        Proof::Wrong => (FactRef::Problem(1), FactRef::Problem(0)),
        Proof::Right | Proof::NoHypothesis => (FactRef::Problem(0), FactRef::Problem(1)),
    };
    Certificate::End(EndAt::Differ {
        differ: 0,
        up,
        down,
    })
}

/// ```text
/// whole = function (p: Pointer(Keeper), old: ghost Keeper, q: ghost Part,
///                   most: ghost PartLessOrEqual(1, q), least: ghost PartLessOrEqual(q, 1),
///                   access: Access(p, old, q)) -> Access(p, old, 1) {
///     all: Access(p, old, 1) = cast(q, 1, function (x) { Access(p, old, x) }, access, _);
///     c = cut(all);
///     mend(old, c.shell, c.n, c.heap)
/// };
/// ```
/// A `Keeper` holds a token with no part, so its access is cut only when
/// it is whole. The part `q` is the whole by the two orders, and the hole of
/// `Equal(q, 1)` is decided from them: its problem is `q - 1 >= 0`,
/// `1 - q >= 0`, the difference `q - 1` and `q > 0` (`lang.md` 3.1), and
/// its certificate ends at the difference with the two facts in hand.
///
/// The family of the cast mentions `old`, and a lambda captures no value
/// whose type is not objective (`lang.md` 2.5), so the token a `Keeper`
/// holds is objective here, as an `Invariant` is (3.8). It has no part all
/// the same.
pub fn whole_by_proof(how: Proof) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    fm.c.b.signature.set_objective(fm.heap_token, true);
    let part_le = fm.part_le();
    let cast = fm.cast();
    let u = fm.u64();
    let part = E::Closed(fm.c.part_ty);
    let ty = E::Con(fm.keeper);
    let old = fm.init(ty.clone(), v("old"));
    let le = |p: E, q: E| call(E::Global(part_le), &[p, q]);
    let locals = [
        ghost("q", part.clone()),
        ghost("most", le(whole(), v("q"))),
        ghost("least", le(v("q"), whole())),
    ];
    let certificate = proof_of_whole(how);
    let hypotheses = match how {
        Proof::NoHypothesis => Vec::new(),
        Proof::Right | Proof::Wrong => vec![v("most"), v("least")],
    };
    let goal = fm.eq(part.clone(), v("q"), whole());
    let hole = fm.decided_from(&locals, &hypotheses, goal, unread(certificate), Some(HERE));
    let proof = call(hole, &[v("q"), v("most"), v("least")]);
    let family = E::Lam(
        vec![("x".to_string(), Written::None, part.clone())],
        Box::new(fm.access(ty.clone(), v("p"), old.clone(), v("x"))),
    );
    let all = fm.access(ty.clone(), v("p"), old.clone(), whole());
    let moved = call(
        E::Global(cast),
        &[part, v("q"), whole(), family, v("access"), proof],
    );
    let pieces = tuple_ty(&[
        (
            "#n",
            fm.access(
                u.clone(),
                field(v("p"), 0),
                fm.init(u, of("old", 0)),
                whole(),
            ),
        ),
        ("#heap", E::Global(fm.heap_token)),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), whole(), &[]),
        ),
    ]);
    let mut params = vec![plain("p", fm.ref_of(ty.clone())), ghost("old", ty.clone())];
    params.extend(locals.iter().cloned());
    params.push(plain("access", fm.access(ty, v("p"), old.clone(), v("q"))));
    let bindings = [("all", all.clone(), moved), ("c", pieces, cut(v("all")))];
    let body = block(&bindings, mend(old, of("c", 2), &[of("c", 0), of("c", 1)]));
    let id = fm.acting("whole", &params, all, body);
    (fm, id)
}

/// ```text
/// through = function (p: Pointer(Stack), items: ghost u64, old: ghost Stack(items),
///                     access: Access(p, old)) -> Access(p, old) {
///     c = cut(access);
///     mend(old, c.shell, c.top, c.tag)
/// };
/// ```
/// `Pointer(Stack)` is the address of a cell of the some-type: the tuple type of
/// `items`, erased, and of the `Stack`. The cut goes through to the fields
/// of the `Stack`, and the cell of `tag` has the type of the field at the
/// `items` the access states (`lang.md` 2.10).
pub fn through() -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let stack = |items: E| call(E::Con(fm.stack), &[items]);
    let some = E::TupleTy(vec![
        ("#items".to_string(), Written::Ghost, u.clone()),
        ("self".to_string(), Written::None, stack(v("#items"))),
    ]);
    let tag_cell = call(E::Global(fm.tag), &[v("items")]);
    let packed = tuple(some.clone(), &[v("items"), v("old")]);
    let old = fm.init(some.clone(), packed);
    let tag = of("old", 1);
    let pieces = tuple_ty(&[
        (
            "#top",
            fm.access(
                u.clone(),
                field(v("p"), 0),
                fm.init(u.clone(), of("old", 0)),
                whole(),
            ),
        ),
        (
            "#tag",
            fm.access(
                tag_cell.clone(),
                field(v("p"), 1),
                fm.init(tag_cell, tag),
                whole(),
            ),
        ),
        (
            "#shell",
            fm.shell(some.clone(), v("p"), old.clone(), whole(), &[]),
        ),
    ]);
    let whole_access = fm.access(some.clone(), v("p"), old.clone(), whole());
    let params = [
        plain("p", fm.ref_of(some)),
        ghost("items", u),
        ghost("old", stack(v("items"))),
        plain("access", whole_access.clone()),
    ];
    let bindings = [("c", pieces, cut(v("access")))];
    let body = block(&bindings, mend(old, of("c", 2), &[of("c", 0), of("c", 1)]));
    let id = fm.acting("through", &params, whole_access, body);
    (fm, id)
}

/// ```text
/// tagged = function (p: Pointer(Tagged), access: Access(p, .Uninitialized))
///     -> Access(p, .Tagged(5, <a proof>)) {
///     c = cut(access);
///     w = write(p.n, c.n, 5);
///     mend(.Tagged(5, <a proof>), c.shell, w.access)
/// };
/// ```
/// The erased field of the content is a proof of `Equal(5, 5)`: `.Reflexivity` at
/// `proved`.
pub fn tagged(proved: u64) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.tagged);
    let empty = fm.uninit(ty.clone());
    let at = field(v("p"), 0);
    let pieces = tuple_ty(&[
        (
            "#n",
            fm.access(u.clone(), at.clone(), fm.uninit(u.clone()), whole()),
        ),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), empty.clone(), whole(), &[]),
        ),
    ]);
    let bindings = [
        ("c", pieces, cut(v("access"))),
        (
            "w",
            fm.written(u.clone(), at.clone(), lit(5)),
            fm.write(u.clone(), at, of("c", 0), lit(5)),
        ),
    ];
    let content =
        |fm: &Fm, proof: E| fm.init(ty.clone(), call(E::Ctor(fm.tagged_of), &[lit(5), proof]));
    let proof = fm.refl(u.clone(), lit(proved));
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        plain("access", fm.access(ty.clone(), v("p"), empty, whole())),
    ];
    // The result is stated with a proof that is one, so that only the
    // content the mend is given can be ill typed.
    let stated = content(&fm, fm.refl(u.clone(), lit(5)));
    let result = fm.access(ty.clone(), v("p"), stated, whole());
    let given = content(&fm, here(proof));
    let body = block(&bindings, mend(given, of("c", 1), &[of("w", 0)]));
    let id = fm.acting("tagged", &params, result, body);
    (fm, id)
}

/// ```text
/// retagged = function (p: Pointer(Tagged), access: Access(p, .Tagged(6, .Reflexivity)))
///     -> Access(p, .Tagged(5, .Reflexivity)) {
///     c = cut(access);
///     f = forget(p.n, .Initialized(6), c.n);
///     w = write(p.n, f.access, 5);
///     mend(.Tagged(5, <a proof>), c.shell, w.access)
/// };
/// ```
/// The shell holds `.Tagged(6, .Reflexivity)`, and `n` is written 5. The erased
/// field of the content is `.Reflexivity` at `proved`: at 6 it is the proof the
/// shell holds, of `Equal(6, 6)`, which is not the type of the field at the new
/// `n`.
pub fn retagged(proved: u64) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.tagged);
    let content = |fm: &Fm, n: u64, proof: E| {
        fm.init(ty.clone(), call(E::Ctor(fm.tagged_of), &[lit(n), proof]))
    };
    let held = content(&fm, 6, fm.refl(u.clone(), lit(6)));
    let at = field(v("p"), 0);
    let pieces = tuple_ty(&[
        (
            "#n",
            fm.access(u.clone(), at.clone(), fm.init(u.clone(), lit(6)), whole()),
        ),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), held.clone(), whole(), &[]),
        ),
    ]);
    let bindings = [
        ("c", pieces, cut(v("access"))),
        (
            "f",
            fm.forgotten(u.clone(), at.clone()),
            fm.forget(
                u.clone(),
                at.clone(),
                fm.init(u.clone(), lit(6)),
                of("c", 0),
            ),
        ),
        (
            "w",
            fm.written(u.clone(), at.clone(), lit(5)),
            fm.write(u.clone(), at, of("f", 0), lit(5)),
        ),
    ];
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        plain("access", fm.access(ty.clone(), v("p"), held, whole())),
    ];
    let stated = content(&fm, 5, fm.refl(u.clone(), lit(5)));
    let result = fm.access(ty.clone(), v("p"), stated, whole());
    let given = content(&fm, 5, here(fm.refl(u.clone(), lit(proved))));
    let body = block(&bindings, mend(given, of("c", 1), &[of("w", 0)]));
    let id = fm.acting("retagged", &params, result, body);
    (fm, id)
}

/// The type of the `tracked` field of the record [`given_back`] cuts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tracked {
    /// `Answer = tracked type { Pending, Ready }`, in `Asked = type {
    /// Asked(n: u64, answer: Answer) }`: two tokens of the type may hold
    /// different values.
    Answer,
    /// `K.Gate(0)`, in `Boxed = type (K: Kit) { Boxed(n: u64, gate:
    /// K.Gate(0)) }` with `Kit = type { Kit(Gate: function (n: u64) ->
    /// tracked Type) }`: a type a parameter fills in, as `A.Owned` of an
    /// allocator.
    Gate,
    /// `Access(at, .Initialized(value))`, in `Held(at)`: an `external` former, whose
    /// type is all there is of a token.
    Access,
    /// `(stake: Stake(name, 1), heap: Heap)`, in `Paired = type { Paired(n:
    /// u64, pair: (stake: Stake(name, 1), heap: Heap)) }`: a tuple of types
    /// each of which is all there is of a token.
    Tuple,
}

/// Which token the mend of [`given_back`] takes for the `tracked` field.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Given {
    /// The one the cut gave out, with the content of the shell.
    Its,
    /// `other`, a token of the same type, with the content of the shell.
    Another,
    /// `other`, with a content that holds `other` at the field.
    AnotherNamed,
    /// The record is cut, mended with `other` named, and cut again; the
    /// second mend takes the token of the first cut, with the content of
    /// the second shell.
    Stale,
    /// The same, with the token of the second cut.
    Fresh,
}

/// ```text
/// given_back = function (<the record>, p: Pointer(R), old: ghost R,
///                        access: Access(p, .Initialized(old)), other: T)
///     -> (access: Access(p, <the content>), left: T) {
///     c = cut(access);
///     m = mend(<the content>, c.shell, c.n, <a token>);
///     (m, <the token left>)
/// };
/// ```
/// `T` is the type of the `tracked` field of `R`, whose cut gives `n`, the
/// token, and the shell last, which names the token where `T` does not fix
/// it (`lang.md` 2.10). A token given where the shell names another is
/// at `HERE`.
pub fn given_back(tracked: Tracked, given: Given) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    // The type of the record, of its token and the parameters it is over,
    // then its constructor and the fields before the token, taken from `old`.
    let (ty, token_ty, mut params, ctor, before): (E, E, Vec<Param>, E, Vec<E>) = match tracked {
        Tracked::Answer => {
            let answer =
                fm.c.b
                    .declare_type_of("Answer", &[], &[], Some(Class::Tracked));
            let _ = fm.c.b.declare_ctor(answer, "Pending", &[], &[]);
            let _ = fm.c.b.declare_ctor(answer, "Ready", &[], &[]);
            let token_ty = E::Con(answer);
            let (asked, asked_of) = fm.record(
                "Asked",
                &[],
                &[plain("n", u.clone()), plain("answer", token_ty.clone())],
            );
            let before = vec![of("old", 0)];
            let ctor = E::Ctor(asked_of);
            (E::Con(asked), token_ty, Vec::new(), ctor, before)
        }
        Tracked::Gate => {
            let tracked_sort = E::Closed(fm.c.b.sort_of(SortClass::Tracked));
            let gate = E::Pi(
                vec![("n".to_string(), Written::None, u.clone())],
                Box::new(tracked_sort),
            );
            let (kit, _) = fm.record("Kit", &[], &[plain("Gate", gate)]);
            let token_ty = call(proj(v("K"), 0), &[lit(0)]);
            let (boxed, boxed_of) = fm.record(
                "Boxed",
                &[ghost("K", E::Con(kit))],
                &[plain("n", u.clone()), plain("gate", token_ty.clone())],
            );
            let before = vec![v("K"), of("old", 0)];
            let params = vec![ghost("K", E::Con(kit))];
            let ty = call(E::Con(boxed), &[v("K")]);
            (ty, token_ty, params, E::Ctor(boxed_of), before)
        }
        Tracked::Access => {
            let token_ty = fm.access(
                u.clone(),
                v("at"),
                fm.init(u.clone(), of("old", 1)),
                whole(),
            );
            let before = vec![v("at"), of("old", 0), of("old", 1)];
            let params = vec![plain("at", fm.ref_of(u.clone()))];
            let ty = call(E::Con(fm.held), &[v("at")]);
            (ty, token_ty, params, E::Ctor(fm.held_of), before)
        }
        Tracked::Tuple => {
            let stake = call(E::Global(fm.stake), &[E::Global(fm.name), whole()]);
            let token_ty = tuple_ty(&[("stake", stake), ("heap", E::Global(fm.heap_token))]);
            let (paired, paired_of) = fm.record(
                "Paired",
                &[],
                &[plain("n", u.clone()), plain("pair", token_ty.clone())],
            );
            let before = vec![of("old", 0)];
            (
                E::Con(paired),
                token_ty,
                Vec::new(),
                E::Ctor(paired_of),
                before,
            )
        }
    };
    // An `Access` and a tuple of tokens fixed by their types are fixed by
    // their types, and the shell names no token of them.
    let named = matches!(tracked, Tracked::Answer | Tracked::Gate);
    let pieces = |fm: &Fm, value: E| {
        let content = fm.init(ty.clone(), value.clone());
        let taken = match named {
            true => vec![(token_ty.clone(), v("#token"))],
            false => Vec::new(),
        };
        let n = fm.init(u.clone(), proj(value, 0));
        tuple_ty(&[
            ("#n", fm.access(u.clone(), field(v("p"), 0), n, whole())),
            ("#token", token_ty.clone()),
            (
                "#shell",
                fm.shell(ty.clone(), v("p"), content, whole(), &taken),
            ),
        ])
    };
    let access_of =
        |fm: &Fm, value: E| fm.access(ty.clone(), v("p"), fm.init(ty.clone(), value), whole());
    params.extend([
        plain("p", fm.ref_of(ty.clone())),
        ghost("old", ty.clone()),
        plain("access", access_of(&fm, v("old"))),
        plain("other", token_ty.clone()),
    ]);
    let renamed = call(ctor, &[before, vec![v("other")]].concat());
    let mut bindings = vec![("c", pieces(&fm, v("old")), cut(v("access")))];
    let (value, mended, left) = match given {
        Given::Its => (
            v("old"),
            mend(
                fm.init(ty.clone(), v("old")),
                of("c", 2),
                &[of("c", 0), of("c", 1)],
            ),
            v("other"),
        ),
        Given::Another => (
            v("old"),
            mend(
                fm.init(ty.clone(), v("old")),
                of("c", 2),
                &[of("c", 0), here(v("other"))],
            ),
            of("c", 1),
        ),
        Given::AnotherNamed => (
            renamed.clone(),
            mend(
                fm.init(ty.clone(), renamed.clone()),
                of("c", 2),
                &[of("c", 0), v("other")],
            ),
            of("c", 1),
        ),
        Given::Stale | Given::Fresh => {
            let content = fm.init(ty.clone(), renamed.clone());
            bindings.push((
                "first",
                access_of(&fm, renamed.clone()),
                mend(content.clone(), of("c", 2), &[of("c", 0), v("other")]),
            ));
            bindings.push(("d", pieces(&fm, renamed.clone()), cut(v("first"))));
            let (token, left) = match given {
                Given::Stale => (here(of("c", 1)), of("d", 1)),
                _ => (of("d", 1), of("c", 1)),
            };
            let mended = mend(content, of("d", 2), &[of("d", 0), token]);
            (renamed, mended, left)
        }
    };
    let mended_ty = access_of(&fm, value);
    let result = tuple_ty(&[("#access", mended_ty.clone()), ("#left", token_ty.clone())]);
    bindings.push(("m", mended_ty, mended));
    let body = block(&bindings, tuple(result.clone(), &[v("m"), left]));
    let id = fm.acting("given_back", &params, result, body);
    (fm, id)
}
