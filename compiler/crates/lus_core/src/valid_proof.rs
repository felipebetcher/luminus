//! The proof of a goal `Valid(T, bytes)` (`lang.md` 3.5), written as a term:
//! the value of `T` the bytes are, and the proofs the constructor of `Valid`
//! asks of it.
//!
//! The value is read off the bytes by the layout of `T`. Where the bytes are
//! `to_bytes(item)` at the type of `item`, it is `item`. Otherwise each scalar
//! is made from the bytes at its place: an integer from the numbers there,
//! `from_numbers` of them, a `Byte` from the byte, an address from the eight
//! pieces of one address, `address_as` of it at the type the `Pointer` points to,
//! and a constructor from its tag. A record, a tuple and an array are made
//! from the values of their fields and cells.
//!
//! Then each proof is read off its type. A tuple is proved part by part, a
//! `Unit` by its value, and an equation by computation where its two sides
//! convert. An equation they do not is the bytes of a scalar made here: the
//! lemma that reads that scalar proves it. A goal of 3.1, the length of the
//! bytes and the bound of an address, is proved by whoever asks, and so is
//! `Filled` of the value.

use crate::conv::{ConvAt, ConvMode, NoSolving, convert};
use crate::eval::{Cx, Unfolding, apply, eval_at, force_at_with};
use crate::layout::{Laid, Scalar, closed_laid, ctor_fields};
use crate::level::LevelGraph;
use crate::nat::BigUint;
use crate::quote::{QuoteMode, quote};
use crate::value::{Elim, Env, Head, Lazy, UnfoldHead, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, GlobalId, Lvl, Origin, TermId};
use lus_term::library::Known;
use lus_term::term::Term;

/// What proves the goals that are not the builder's own.
pub trait Prover<'r> {
    /// A proof of a goal of 3.1, under the binders of the hole, that may
    /// read `lemmas` as hypotheses too: terms under those binders, and
    /// their types.
    fn arithmetic_with(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        goal: &Value<'r>,
        lemmas: Vec<(TermId, Value<'r>)>,
    ) -> Result<Option<TermId>, CoreError>;
    /// A proof of a goal of 3.1, under the binders of the hole.
    fn arithmetic(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        goal: &Value<'r>,
    ) -> Result<Option<TermId>, CoreError> {
        self.arithmetic_with(cx, levels, goal, Vec::new())
    }
    /// A proof of `Filled(value)` with `value: ty`.
    fn filled(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        ty: &Value<'r>,
        value: &Value<'r>,
    ) -> Result<Option<TermId>, CoreError>;
    /// Whether the program has `value` in hand.
    fn in_hand(&mut self, cx: &mut Cx<'r>, value: &Value<'r>) -> Result<bool, CoreError>;
}

/// The names of the library a proof is written with.
#[derive(Clone, Copy)]
struct Names {
    valid_ctor: CtorId,
    kept_alone: CtorId,
    kept_exact: CtorId,
    refl: CtorId,
    unit: CtorId,
    cons: CtorId,
    init: CtorId,
    nil: CtorId,
    eq: lus_term::ids::TypeConId,
    unit_type: lus_term::ids::TypeConId,
    nat: lus_term::ids::TypeConId,
    content: lus_term::ids::TypeConId,
    contents: GlobalId,
    number: GlobalId,
    piece: GlobalId,
    take: GlobalId,
    drop: GlobalId,
    lt: GlobalId,
    filled: GlobalId,
    held_bounded: GlobalId,
    integer_bytes: GlobalId,
    address_rep: GlobalId,
    pack: GlobalId,
    /// `from_numbers`, `address_as`, `numbers_read_as_integer`, `numbers_at_read_as_integer`,
    /// `pieces_of_retyped_address_are_same`, `retyped_address_is_bounded`, `retyped_smaller_address_keeps_bound`, `Bounded`,
    /// `BoundedScalar`, `length_of_bytes_is_size`, `to_bytes_reads_back`, `number_at`,
    /// `number_at_reads_as_byte` and `read_and_padded_bytes_are_to_bytes` of `bytes.lus`.
    steps: [GlobalId; 14],
}

impl Names {
    fn new<'r>(cx: &Cx<'r>) -> Option<Names> {
        let builtins = cx.signature().builtins();
        let eq = builtins.type_con(Known::PreludeEqual)?;
        let refl = *cx.signature().type_con(eq)?.ctors.first()?;
        let mut steps = [GlobalId::new(0); 14];
        for (slot, found) in steps.iter_mut().zip(builtins.globals(Known::VALID_STEPS)) {
            *slot = found?;
        }
        Some(Names {
            valid_ctor: builtins.ctor(Known::BytesValidValid)?,
            kept_alone: builtins.ctor(Known::BytesKeptAlone)?,
            kept_exact: builtins.ctor(Known::BytesKeptExact)?,
            refl,
            unit: builtins.ctor(Known::PreludeUnitUnit)?,
            cons: builtins.ctor(Known::PreludeListPrepend)?,
            init: builtins.ctor(Known::PreludeContentInitialized)?,
            nil: builtins.ctor(Known::PreludeListNil)?,
            eq,
            unit_type: builtins.type_con(Known::PreludeUnit)?,
            nat: builtins.type_con(Known::PreludeNatural)?,
            content: builtins.type_con(Known::PreludeContent)?,
            contents: builtins.global(Known::PreludeContents)?,
            number: builtins.global(Known::BytesNumber)?,
            piece: builtins.global(Known::BytesPiece)?,
            take: builtins.global(Known::PreludeTake)?,
            drop: builtins.global(Known::PreludeDrop)?,
            lt: builtins.global(Known::PreludeNaturalLess)?,
            filled: builtins.global(Known::PreludeFilled)?,
            held_bounded: builtins.global(Known::BytesHeldBounded)?,
            integer_bytes: builtins.global(Known::BytesFixedIntegerBytes)?,
            address_rep: builtins.global(Known::BytesAddressRep)?,
            pack: builtins.global(Known::BytesPack)?,
            steps,
        })
    }
}

/// Why no proof is written.
#[derive(Clone, Debug)]
pub enum Unread<'r> {
    /// An address read at a type whose cell is not known to end below `2^64`
    /// there, or not known not to be null: the address and the type.
    Bound(Value<'r>, Value<'r>),
    /// No value of the type is read off the bytes.
    Value,
    /// A field of the proof is not read off its type: that type.
    Proof(Value<'r>),
    /// The layout of the type keeps a part that no byte holds.
    NotWhole,
}

/// The bytes as far as they are read: the entries written out, then the
/// numbers of a list, when the rest is `contents(numbers(values))`.
struct Bytes<'r> {
    entries: Vec<Value<'r>>,
    numbers: Option<Value<'r>>,
}

/// The builder: the context, the hole it writes for, and what proves the
/// rest.
struct Build<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    prover: &'a mut dyn Prover<'r>,
    names: Names,
    /// How many locals the values stand under.
    depth: u32,
    /// How many binders the hole has: terms are written under them.
    arity: Lvl,
    /// The first bound of an address that was not proved.
    unbounded: Option<(Value<'r>, Value<'r>)>,
    /// The type and the value, where the bytes are `to_bytes` of a value at
    /// its own type.
    own: Option<(Value<'r>, Value<'r>)>,
    /// The first field of the proof that was not proved, and whether it is
    /// `whole`, the first.
    missing: Option<(Value<'r>, bool)>,
}

/// A proof of `Valid(ty, bytes)`, as a term under the `arity` binders of the
/// hole, or why there is none. The values stand under `depth` locals.
///
/// # Cost
///
/// Reads the bytes by the layout of `ty` once and builds the value and the
/// proof. When the bytes are `to_bytes(item)` at `ty` that is one full
/// conversion of the two types. Otherwise it takes the closed layout of `ty`,
/// forces the list of bytes one entry at a time up to the size of the type (at
/// most `MAX_DEPTH * 64` turns), and builds a value for each scalar and each
/// cell of an array, so an array of `n` cells costs `n` values. Then `made`
/// quotes each parameter and the value, which is the size of the bytes as
/// written, and proves each other field of the constructor: an equation by one
/// conversion, a tuple part by part, a goal of arithmetic by the `prover`,
/// whose cost is the prover's, and `Filled` by the prover too.
///
/// # Invariants
///
/// Never leaves a proof half written: the answer is a whole term or an
/// [`Unread`] that says which part was not read. The goals of 3.1 it cannot
/// prove itself are the prover's.
///
/// # Called by
///
/// `lus_elab::holes::Decide::valid_body`.
pub fn valid_proof<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    prover: &mut dyn Prover<'r>,
    (depth, arity): (u32, Lvl),
    ty: &Value<'r>,
    bytes: &Value<'r>,
) -> Result<Result<TermId, Unread<'r>>, CoreError> {
    let Some(names) = Names::new(cx) else {
        return Ok(Err(Unread::Value));
    };
    let mut build = Build {
        cx,
        levels,
        prover,
        names,
        depth,
        arity,
        unbounded: None,
        own: None,
        missing: None,
    };
    let Some(value) = build.value_of(ty, bytes)? else {
        return Ok(Err(Unread::Value));
    };
    let valid = build.names.valid_ctor;
    let found = build.made(valid, &[*ty, *bytes], Some(&value), 1)?;
    build.answer(found)
}

/// A proof of `Kept(ty, bytes, part)` (`lang.md` 3.5), written as `valid_proof`
/// writes one of `Valid`: `.Alone` where the part is 1, and otherwise
/// `.Exact` of the value the bytes are, whose bytes they are exactly.
///
/// # Cost
///
/// As [`valid_proof`], with one more step first: `.Alone` is tried at once, and
/// only when it fails the value is read off the bytes and `.Exact` is built. So
/// a part that is 1 costs the proof of its goals and no layout.
///
/// # Called by
///
/// `lus_elab::holes::Decide::kept_hole`.
pub fn kept_proof<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    prover: &mut dyn Prover<'r>,
    (depth, arity): (u32, Lvl),
    (ty, bytes, part): (&Value<'r>, &Value<'r>, &Value<'r>),
) -> Result<Result<TermId, Unread<'r>>, CoreError> {
    let Some(names) = Names::new(cx) else {
        return Ok(Err(Unread::Value));
    };
    let mut build = Build {
        cx,
        levels,
        prover,
        names,
        depth,
        arity,
        unbounded: None,
        own: None,
        missing: None,
    };
    let params = [*ty, *bytes, *part];
    let (alone, exact) = (build.names.kept_alone, build.names.kept_exact);
    if let Some(proof) = build.made(alone, &params, None, 0)? {
        return Ok(Ok(proof));
    }
    // That the part is not 1 is no failure: the bytes are asked exactly.
    build.missing = None;
    let Some(value) = build.value_of(ty, bytes)? else {
        return Ok(Err(Unread::Value));
    };
    let found = build.made(exact, &params, Some(&value), 1)?;
    build.answer(found)
}

impl<'r> Build<'_, 'r> {
    fn force(&self, value: &Value<'r>, unfolding: Unfolding) -> Result<Value<'r>, CoreError> {
        force_at_with(self.cx, *value, 0, unfolding)
    }

    fn same(&mut self, one: &Value<'r>, other: &Value<'r>) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: Lvl(self.depth),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        Ok(convert(self.cx, self.levels, at, one, other, &mut NoSolving)?.is_equal())
    }

    fn global(&self, id: GlobalId, args: Vec<Value<'r>>) -> Result<Value<'r>, CoreError> {
        let head = crate::make::global_value(self.cx, id)?;
        apply(self.cx, head, self.cx.region().run(args))
    }

    fn quote(&mut self, value: &Value<'r>) -> Result<TermId, CoreError> {
        quote(self.cx, self.arity, value, QuoteMode::Folded)
    }

    fn term(&mut self, head: Term, args: Vec<TermId>) -> TermId {
        let head = self.cx.store_mut().add(head, Origin::CHECKER);
        if args.is_empty() {
            return head;
        }
        let range = self.cx.store_mut().add_terms(&args);
        self.cx
            .store_mut()
            .add(Term::App(head, range), Origin::CHECKER)
    }

    /// A new mention of `head`, at an instance of its own (`lang.md` 1.4),
    /// applied to `args`.
    fn mention(&mut self, head: crate::make::Head, args: Vec<TermId>) -> Result<TermId, CoreError> {
        let head = crate::make::add(self.cx, head, Origin::CHECKER);
        if args.is_empty() {
            return Ok(head);
        }
        let range = self.cx.store_mut().add_terms(&args);
        Ok(self
            .cx
            .store_mut()
            .add(Term::App(head, range), Origin::CHECKER))
    }

    /// A new mention of `head` applied to `arguments` quoted, then `more`.
    fn call(
        &mut self,
        head: crate::make::Head,
        args: &[Value<'r>],
        more: Vec<TermId>,
    ) -> Result<TermId, CoreError> {
        let mut terms = Vec::with_capacity(args.len() + more.len());
        for arg in args {
            terms.push(self.quote(arg)?);
        }
        terms.extend(more);
        self.mention(head, terms)
    }

    // ---- the value -----------------------------------------------------------------

    /// The value of `ty` the bytes are: `item` where they are `to_bytes(item)`
    /// at its type, and otherwise the value read off them by the layout.
    fn value_of(
        &mut self,
        ty: &Value<'r>,
        bytes: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let to_bytes = self.cx.signature().builtins().global(Known::BytesToBytes);
        let written = self.force(bytes, Unfolding::Yes)?;
        if let Some((id, [of, item])) = written.call()
            && Some(id) == to_bytes
            && self.same(of, ty)?
        {
            self.own = Some((*ty, *item));
            return Ok(Some(*item));
        }
        let forced = self.force(ty, Unfolding::Yes)?;
        let Some(laid) = closed_laid(self.cx, &forced)? else {
            return Ok(None);
        };
        let Some(read) = self.read(bytes, laid.size())? else {
            return Ok(None);
        };
        self.value(&read, ty, &laid, 0, 0)
    }

    /// The bytes as far as `count` of them are written out, and the numbers
    /// they go on with.
    fn read(&mut self, bytes: &Value<'r>, count: BigUint) -> Result<Option<Bytes<'r>>, CoreError> {
        let Ok(count) = usize::try_from(&count) else {
            return Ok(None);
        };
        let mut read = Bytes {
            entries: Vec::new(),
            numbers: None,
        };
        let mut list = *bytes;
        let mut steps = 0u32;
        while read.entries.len() < count {
            steps = steps.saturating_add(1);
            if steps > MAX_DEPTH.saturating_mul(64) {
                return Ok(None);
            }
            let folded = self.force(&list, Unfolding::No)?;
            if let Some(values) = self.numbers_of(&folded)? {
                read.numbers = Some(values);
                return Ok(Some(read));
            }
            match self.force(&folded, Unfolding::All)? {
                Value::Ctor(id, args, ..) if id == self.names.cons => {
                    let [_, head, tail] = args.as_ref() else {
                        return Err(CoreError::Malformed);
                    };
                    read.entries.push(self.force(head, Unfolding::All)?);
                    list = *tail;
                }
                _ => return Ok(None),
            }
        }
        Ok(Some(read))
    }

    /// `values` where `list` is `contents(numbers(values))`.
    fn numbers_of(&mut self, list: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        numbers_of(self.cx, list)
    }

    /// The byte at `at`, where it is written out and full.
    fn byte_at(&mut self, read: &Bytes<'r>, at: u64) -> Result<Option<Value<'r>>, CoreError> {
        let Some(entry) = usize::try_from(at).ok().and_then(|at| read.entries.get(at)) else {
            return Ok(None);
        };
        Ok(match entry {
            Value::Ctor(id, args, ..) if *id == self.names.init => match args.as_ref() {
                [_, byte] => Some(self.force(byte, Unfolding::Yes)?),
                _ => None,
            },
            _ => None,
        })
    }

    /// The number `n` where the byte at `at` is `number(n)`.
    fn number_at(&mut self, read: &Bytes<'r>, at: u64) -> Result<Option<Value<'r>>, CoreError> {
        Ok(match self.byte_at(read, at)? {
            Some(byte) => match byte.call() {
                // A number that computes to a literal is written as one, so
                // the value made from it holds no computation.
                Some((id, [n])) if id == self.names.number => {
                    match self.force(n, Unfolding::All)? {
                        literal @ Value::Integer(..) => Some(literal),
                        _ => Some(*n),
                    }
                }
                _ => None,
            },
            None => None,
        })
    }

    /// The value of `ty`, laid out as `laid`, from the bytes at `at`. `rec`
    /// counts how deep the walk is.
    fn value(
        &mut self,
        read: &Bytes<'r>,
        ty: &Value<'r>,
        laid: &Laid,
        at: u64,
        rec: u32,
    ) -> Result<Option<Value<'r>>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let forced = self.force(ty, Unfolding::Yes)?;
        match laid {
            Laid::Scalar(kind, size) => self.scalar(read, &forced, *kind, *size, at),
            Laid::Bounded(size, _, _) => {
                self.scalar(read, &forced, Scalar::Number(false), *size, at)
            }
            Laid::Array(element, count) => {
                let Some((elem_ty, _)) = self.array_of(&forced)? else {
                    return Ok(None);
                };
                let (Ok(count), Ok(size)) = (u64::try_from(count), u64::try_from(&element.size()))
                else {
                    return Ok(None);
                };
                let mut cells = Vec::new();
                for i in 0..count {
                    let Some(place) = i.checked_mul(size).and_then(|off| off.checked_add(at))
                    else {
                        return Ok(None);
                    };
                    let Some(cell) = self.value(read, &elem_ty, element, place, next)? else {
                        return Ok(None);
                    };
                    cells.push(cell);
                }
                let content = crate::make::type_con_value(
                    self.cx,
                    self.names.content,
                    self.cx.region().run([elem_ty]),
                );
                let mut list = crate::make::ctor_value(
                    self.cx,
                    self.names.nil,
                    self.cx.region().run([content]),
                );
                for cell in cells.into_iter().rev() {
                    let full = crate::make::ctor_value(
                        self.cx,
                        self.names.init,
                        self.cx.region().run([elem_ty, cell]),
                    );
                    list = crate::make::ctor_value(
                        self.cx,
                        self.names.cons,
                        self.cx.region().run([content, full, list]),
                    );
                }
                Ok(Some(list))
            }
            Laid::Unaligned(inner) => {
                let Some(of) = self.declared_args(
                    &forced,
                    self.cx.signature().builtins().global(Known::BytesUnaligned),
                ) else {
                    return Ok(None);
                };
                let [of] = of.as_slice() else {
                    return Ok(None);
                };
                let Some(value) = self.value(read, of, inner, at, next)? else {
                    return Ok(None);
                };
                Ok(Some(self.global(self.names.pack, vec![*of, value])?))
            }
            Laid::Record(fields, _, _) => self.record(read, &forced, None, fields, at, next),
            Laid::Tagged(records, tag, start, _, _) => {
                let Some(choice) = self
                    .tag(read, at, *tag)?
                    .and_then(|number| usize::try_from(number).ok())
                else {
                    return Ok(None);
                };
                let (Some(Laid::Record(fields, _, _)), Ok(start)) =
                    (records.get(choice), u64::try_from(start))
                else {
                    return Ok(None);
                };
                let Some(place) = at.checked_add(start) else {
                    return Ok(None);
                };
                self.record(read, &forced, Some(choice), fields, place, next)
            }
            // The niche names the constructor: a value taken names its own,
            // and any other value, or the pieces of an address, the one held.
            Laid::Niche(records, held, free, _, _) => {
                let Ok(niche_at) = u64::try_from(&free.at) else {
                    return Ok(None);
                };
                let all = 1u128 << (8 * free.width.min(8));
                let (Ok(low), Ok(others)) = (
                    u128::try_from(&free.lo),
                    u128::try_from(records.len().saturating_sub(1)),
                ) else {
                    return Ok(None);
                };
                let which = match self.tag(read, at.saturating_add(niche_at), free.width)? {
                    Some(value) => match (value + all - low) % all {
                        j if j < others => {
                            let j = usize::try_from(j).map_err(|_| CoreError::Malformed)?;
                            if j < *held { j } else { j + 1 }
                        }
                        _ => *held,
                    },
                    None => *held,
                };
                let Some(Laid::Record(fields, _, _)) = records.get(which) else {
                    return Ok(None);
                };
                self.record(read, &forced, Some(which), fields, at, next)
            }
            Laid::Untagged(..) => Ok(None),
        }
    }

    /// An integer, a `Byte` or an address from the bytes at `at`.
    fn scalar(
        &mut self,
        read: &Bytes<'r>,
        forced: &Value<'r>,
        kind: Scalar,
        size: u32,
        at: u64,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        match kind {
            Scalar::Number(_) => {
                let Some(args) =
                    self.declared_args(forced, builtins.global(Known::FixedIntegersFixedInteger))
                else {
                    return Ok(None);
                };
                let [sign, width] = args.as_slice() else {
                    return Ok(None);
                };
                let mut numbers = Vec::new();
                for k in 0..u64::from(size) {
                    match self.number_at(read, at.saturating_add(k))? {
                        Some(n) => numbers.push(n),
                        None => break,
                    }
                }
                let values = if numbers.len() == size as usize {
                    self.list_of_u8(numbers)?
                } else {
                    // Past what is written out, the numbers of a list.
                    let (Some(values), true) = (
                        read.numbers,
                        numbers.is_empty() && at >= read.entries.len() as u64,
                    ) else {
                        return Ok(None);
                    };
                    let from = Value::Nat(
                        self.cx
                            .region()
                            .nat(BigUint::from(at - read.entries.len() as u64)),
                    );
                    let count = Value::Nat(self.cx.region().nat(BigUint::from(size)));
                    let u8_ty = self.u8_type()?;
                    let dropped = self.global(self.names.drop, vec![u8_ty, from, values])?;
                    self.global(self.names.take, vec![u8_ty, count, dropped])?
                };
                let from_numbers = self.names.steps[0];
                Ok(Some(
                    self.global(from_numbers, vec![*sign, *width, values])?,
                ))
            }
            Scalar::Byte => {
                if let Some(byte) = self.byte_at(read, at)? {
                    return Ok(Some(byte));
                }
                // Past what is written out, the number of a list there.
                let (Some(values), true) = (read.numbers, at >= read.entries.len() as u64) else {
                    return Ok(None);
                };
                let from = Value::Nat(
                    self.cx
                        .region()
                        .nat(BigUint::from(at - read.entries.len() as u64)),
                );
                Ok(Some(self.global(self.names.steps[11], vec![values, from])?))
            }
            Scalar::Address => {
                let Some(args) = self.declared_args(forced, builtins.global(Known::MemoryPointer))
                else {
                    return Ok(None);
                };
                let [to] = args.as_slice() else {
                    return Ok(None);
                };
                let mut of: Option<(Value, Value)> = None;
                for k in 0..8u64 {
                    let Some(byte) = self.byte_at(read, at.saturating_add(k))? else {
                        return Ok(None);
                    };
                    let Some((id, [points, address, index])) = byte.call() else {
                        return Ok(None);
                    };
                    if id != self.names.piece
                        || !matches!(self.force(index, Unfolding::Yes)?, Value::Nat(n) if *n == BigUint::from(k))
                    {
                        return Ok(None);
                    }
                    match &of {
                        Some((_, first)) => {
                            if !self.same(first, address)? {
                                return Ok(None);
                            }
                        }
                        None => of = Some((*points, *address)),
                    }
                }
                let Some((from, address)) = of else {
                    return Ok(None);
                };
                if self.same(&from, to)? {
                    return Ok(Some(address));
                }
                let address_as = self.names.steps[1];
                Ok(Some(self.global(address_as, vec![from, *to, address])?))
            }
            Scalar::Handle | Scalar::Code => Ok(None),
        }
    }

    /// The number that `width` bytes of closed numbers at `at` hold, the
    /// lowest first, or `None` where one of them is no closed number.
    fn tag(&mut self, read: &Bytes<'r>, at: u64, width: u32) -> Result<Option<u128>, CoreError> {
        let mut number: u128 = 0;
        for k in (0..u64::from(width)).rev() {
            let Some(n) = self.number_at(read, at.saturating_add(k))? else {
                return Ok(None);
            };
            let Some((_, byte)) = self.force(&n, Unfolding::Yes)?.as_integer() else {
                return Ok(None);
            };
            number = (number << 8) | u128::from(byte & 0xff);
        }
        Ok(Some(number))
    }

    /// The value of a tuple type or of a constructor of `forced`, from its
    /// fields laid out as `fields`, from the bytes at `at`. Each field is
    /// read at its type under the fields before it.
    fn record(
        &mut self,
        read: &Bytes<'r>,
        forced: &Value<'r>,
        ctor_at: Option<usize>,
        fields: &[Option<(BigUint, Laid)>],
        at: u64,
        rec: u32,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let (binders, mut env, made): (_, _, Option<(CtorId, Vec<Value>)>) = match forced {
            Value::TupleTy(closure, _) => (
                self.cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec(),
                closure.env,
                None,
            ),
            Value::TypeCon(id, args, levels) => {
                let decl = self.cx.signature().type_con(*id).ok_or(CoreError::BadId)?;
                let params = self.cx.store().telescope_len(decl.own_params) as usize;
                let ctor = match ctor_at {
                    Some(at) => decl.ctors.get(at).copied(),
                    None => match decl.ctors.as_slice() {
                        [one] => Some(*one),
                        _ => None,
                    },
                };
                let (Some(ctor), Some(given)) = (ctor, args.get(..params)) else {
                    return Ok(None);
                };
                (
                    ctor_fields(self.cx, ctor)?,
                    crate::eval::former_env(self.cx, *id, *levels)
                        .extend(self.cx.region(), given.iter().cloned()),
                    Some((ctor, given.to_vec())),
                )
            }
            _ => return Ok(None),
        };
        // A constructor that holds nothing is read from no bytes.
        if fields.is_empty() && !binders.is_empty() {
            return Ok(None);
        }
        let mut values = Vec::with_capacity(binders.len());
        for (binder, field) in binders
            .iter()
            .zip(fields.iter().chain(std::iter::repeat(&None)))
        {
            let ty = eval_at(self.cx, &env, binder.ty, self.depth)?;
            let Some((offset, laid)) = field else {
                return Ok(None);
            };
            let Some(place) = u64::try_from(offset)
                .ok()
                .and_then(|off| off.checked_add(at))
            else {
                return Ok(None);
            };
            let Some(value) = self.value(read, &ty, laid, place, rec)? else {
                return Ok(None);
            };
            env = env.push(self.cx.region(), value);
            values.push(value);
        }
        Ok(Some(match made {
            Some((ctor, mut args)) => {
                args.extend(values);
                crate::make::ctor_value(self.cx, ctor, self.cx.region().run(args))
            }
            None => Value::Tuple(
                Lazy::ready(self.cx.region(), *forced),
                self.cx.region().run(values),
            ),
        }))
    }

    /// The arguments of a declared type former `id`.
    fn declared_args(&self, forced: &Value<'r>, id: Option<GlobalId>) -> Option<Vec<Value<'r>>> {
        match forced {
            Value::Rigid(Head::Global(found, ..), spine) if Some(*found) == id => {
                match spine.as_slice() {
                    [Elim::App(args)] => Some(args.to_vec()),
                    [] => Some(Vec::new()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The element type and the length of an array type.
    fn array_of(&self, forced: &Value<'r>) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
        Ok(array_of(self.cx, forced))
    }

    /// `u8`, the type of the numbers of bytes.
    fn u8_type(&mut self) -> Result<Value<'r>, CoreError> {
        crate::integer::integer_type_value(
            self.cx,
            lus_term::integer::IntegerType {
                sign: lus_term::integer::Sign::Unsigned,
                width: lus_term::integer::Width::W8,
            },
            0,
        )
    }

    /// A list of `u8` written out.
    fn list_of_u8(&mut self, numbers: Vec<Value<'r>>) -> Result<Value<'r>, CoreError> {
        let u8_ty = self.u8_type()?;
        let mut list =
            crate::make::ctor_value(self.cx, self.names.nil, self.cx.region().run([u8_ty]));
        for n in numbers.into_iter().rev() {
            list = crate::make::ctor_value(
                self.cx,
                self.names.cons,
                self.cx.region().run([u8_ty, n, list]),
            );
        }
        Ok(list)
    }

    // ---- the proofs ----------------------------------------------------------------

    /// The constructor `ctor` at `params`, of `value` where it holds one,
    /// with each proof read off the type of its field. `whole_at` is the
    /// field that says the layout is whole.
    fn made(
        &mut self,
        ctor: CtorId,
        params: &[Value<'r>],
        value: Option<&Value<'r>>,
        whole_at: usize,
    ) -> Result<Option<TermId>, CoreError> {
        let binders = ctor_fields(self.cx, ctor)?;
        // A new mention of the constructor, whose fields are read at its
        // levels (`lang.md` 1.4).
        let owner = self
            .cx
            .signature()
            .ctor(ctor)
            .ok_or(CoreError::BadId)?
            .type_con;
        let owned = crate::make::Owner::Former(owner);
        let levels = crate::make::levels(self.cx, owned);
        let mut env = crate::eval::former_env(self.cx, owner, levels)
            .extend(self.cx.region(), params.iter().cloned());
        let mut args = Vec::with_capacity(params.len() + binders.len());
        for param in params {
            args.push(self.quote(param)?);
        }
        let skip = match value {
            Some(value) => {
                env = env.push(self.cx.region(), *value);
                args.push(self.quote(value)?);
                1
            }
            None => 0,
        };
        for (at, binder) in binders.iter().enumerate().skip(skip) {
            let goal = eval_at(self.cx, &env, binder.ty, self.depth)?;
            let Some(proof) = self.prove(&goal, 0)? else {
                self.missing = Some((goal, at == whole_at));
                return Ok(None);
            };
            args.push(proof);
            // No later field reads a proof.
            env = env.push(
                self.cx.region(),
                crate::make::ctor_value(self.cx, self.names.unit, self.cx.region().run([])),
            );
        }
        let instance = crate::make::instance_at(self.cx, levels);
        Ok(Some(self.term(Term::Ctor(ctor, instance), args)))
    }

    /// The proof, or why there is none: the first bound not proved, the
    /// layout that keeps a part no byte holds, or the first field not proved.
    fn answer(&mut self, found: Option<TermId>) -> Result<Result<TermId, Unread<'r>>, CoreError> {
        Ok(match found {
            Some(proof) => Ok(proof),
            None => match (self.unbounded.take(), self.missing.take()) {
                (Some((of, to)), _) => Err(Unread::Bound(of, to)),
                (None, Some((goal, true))) if self.computes_to_no(&goal)? => Err(Unread::NotWhole),
                (None, Some((goal, _))) => Err(Unread::Proof(goal)),
                (None, None) => Err(Unread::Value),
            },
        })
    }

    /// A proof of `goal`, read off it.
    fn prove(&mut self, goal: &Value<'r>, rec: u32) -> Result<Option<TermId>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        if let Some(proof) = self.own_lemma(goal)? {
            return Ok(Some(proof));
        }
        let mut current = *goal;
        for _ in 0..MAX_DEPTH {
            let folded = self.force(&current, Unfolding::No)?;
            if let Some((id, args)) = folded.call() {
                if id == self.names.filled
                    && let [ty, value] = args
                {
                    let (ty, value) = (*ty, *value);
                    return self.prover.filled(self.cx, self.levels, &ty, &value);
                }
                if id == self.names.steps[7]
                    && let [ty, value] = args
                {
                    let (ty, value) = (*ty, *value);
                    if self.prover.in_hand(self.cx, &value)? {
                        return Ok(Some(self.call(
                            crate::make::Head::Global(self.names.held_bounded),
                            &[ty, value],
                            Vec::new(),
                        )?));
                    }
                }
                if id == self.names.steps[8]
                    && let [_, view] = args
                    && let Some(proof) = self.address_bound(&view.clone())?
                {
                    return Ok(Some(proof));
                }
                // `NaturalLessOrEqual` is a definition by recursion, read where
                // its call stands (`lang.md` 2.11).
                if id == self.names.lt
                    || Some(id)
                        == self
                            .cx
                            .signature()
                            .builtins()
                            .global(Known::PreludeNaturalLessOrEqual)
                {
                    return self.prover.arithmetic(self.cx, self.levels, &folded);
                }
            }
            match &folded {
                Value::Unfold(_, _, work) => {
                    current = work.get(self.cx, 0)?;
                }
                _ => break,
            }
        }
        let forced = self.force(&current, Unfolding::Yes)?;
        match &forced {
            Value::TypeCon(id, _, ..) if *id == self.names.unit_type => Ok(Some(
                self.mention(crate::make::Head::Ctor(self.names.unit), Vec::new())?,
            )),
            Value::TypeCon(id, args, ..) if *id == self.names.eq => match args.as_ref() {
                [of, left, right] => self.equation((of, left, right)),
                _ => Ok(None),
            },
            Value::TupleTy(closure, _) => {
                let binders = self
                    .cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let mut env = closure.env;
                let mut parts = Vec::with_capacity(binders.len());
                for binder in &binders {
                    let part = eval_at(self.cx, &env, binder.ty, self.depth)?;
                    let Some(proof) = self.prove(&part, next)? else {
                        return Ok(None);
                    };
                    parts.push(proof);
                    env = env.push(
                        self.cx.region(),
                        crate::make::ctor_value(self.cx, self.names.unit, self.cx.region().run([])),
                    );
                }
                let ty = self.quote(&forced)?;
                let range = self.cx.store_mut().add_terms(&parts);
                Ok(Some(
                    self.cx
                        .store_mut()
                        .add(Term::Tuple(ty, range), Origin::CHECKER),
                ))
            }
            _ => Ok(None),
        }
    }

    /// An equation: by computation where its sides convert, and otherwise
    /// the lemma that reads the scalar its right side is the bytes of.
    fn equation(
        &mut self,
        (of, left, right): (&Value<'r>, &Value<'r>, &Value<'r>),
    ) -> Result<Option<TermId>, CoreError> {
        if self.same(left, right)? {
            return Ok(Some(self.call(
                crate::make::Head::Ctor(self.names.refl),
                &[*of, *left],
                Vec::new(),
            )?));
        }
        if let Some(proof) = self.exact(left, right)? {
            return Ok(Some(proof));
        }
        if let Value::TypeCon(id, _, ..) = self.force(of, Unfolding::Yes)?
            && id == self.names.nat
        {
            // A size that computes is asked as its number: 3.1 reads no layout.
            let right = match self.force(right, Unfolding::All)? {
                number @ Value::Nat(_) => number,
                _ => *right,
            };
            let goal = crate::make::type_con_value(
                self.cx,
                self.names.eq,
                self.cx.region().run([*of, *left, right]),
            );
            let lemmas = self.length_lemmas(left)?;
            return self
                .prover
                .arithmetic_with(self.cx, self.levels, &goal, lemmas);
        }
        // `contents(word)`, with `word` the bytes of a scalar.
        let Some(word) = self.contents_of(right)? else {
            return Ok(None);
        };
        if let Some(proof) = self.number_read(&word)? {
            return Ok(Some(proof));
        }
        let Some(made) = self.scalar_made(&word)? else {
            return Ok(None);
        };
        let [
            from_numbers,
            address_as,
            read_numbers,
            read_numbers_at,
            read_address,
            ..,
        ] = self.names.steps;
        match made.call() {
            Some((id, [sign, width, values])) if id == from_numbers => {
                let (sign, width, values) = (*sign, *width, *values);
                let folded = self.force(&values, Unfolding::No)?;
                if let Some((take, [_, _, dropped])) = folded.call()
                    && take == self.names.take
                    && let Some((drop, [_, at, all])) = self.force(dropped, Unfolding::No)?.call()
                    && drop == self.names.drop
                {
                    let (at, all) = (*at, *all);
                    let args = [sign, width, all, at];
                    let inside = self.param_type(read_numbers_at, &args, 4)?;
                    let Some(inside) = self.prover.arithmetic(self.cx, self.levels, &inside)?
                    else {
                        return Ok(None);
                    };
                    return Ok(Some(self.call(
                        crate::make::Head::Global(read_numbers_at),
                        &args,
                        vec![inside],
                    )?));
                }
                let args = [sign, width, values];
                let long = self.param_type(read_numbers, &args, 3)?;
                let Some(long) = self.prove(&long, 0)? else {
                    return Ok(None);
                };
                Ok(Some(self.call(
                    crate::make::Head::Global(read_numbers),
                    &args,
                    vec![long],
                )?))
            }
            Some((id, [from, to, address])) if id == address_as => Ok(Some(self.call(
                crate::make::Head::Global(read_address),
                &[*from, *to, *address],
                Vec::new(),
            )?)),
            _ => Ok(None),
        }
    }

    /// What 3.1 reads of the length of a list of bytes made of parts: for
    /// each `append`, `replicate` and `contents` in it, the lemma that gives
    /// the length of that part, `length_of_append_is_sum_of_lengths`, `length_of_replicate_is_count` and
    /// `contents_keep_length` of the prelude.
    fn length_lemmas(&mut self, left: &Value<'r>) -> Result<Vec<(TermId, Value<'r>)>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let mut lemmas = Vec::new();
        let (Some(length), Some(append), Some(replicate)) = (
            builtins.global(Known::PreludeLength),
            builtins.global(Known::PreludeAppend),
            builtins.global(Known::PreludeReplicate),
        ) else {
            return Ok(lemmas);
        };
        let (Some(length_append), Some(length_replicate), Some(length_contents)) = (
            builtins.global(Known::PreludeLengthOfAppendIsSumOfLengths),
            builtins.global(Known::PreludeLengthOfReplicateIsCount),
            builtins.global(Known::PreludeContentsKeepLength),
        ) else {
            return Ok(lemmas);
        };
        let folded = self.force(left, Unfolding::No)?;
        let Some((id, [_, list])) = folded.call() else {
            return Ok(lemmas);
        };
        if id != length {
            return Ok(lemmas);
        }
        let mut parts = vec![*list];
        let mut steps = 0u32;
        while let Some(part) = parts.pop() {
            steps = steps.saturating_add(1);
            if steps > MAX_DEPTH.saturating_mul(64) {
                break;
            }
            let folded = self.force(&part, Unfolding::No)?;
            if let Value::Ctor(id, args, ..) = &folded
                && *id == self.names.cons
                && let [_, _, tail] = args.as_ref()
            {
                parts.push(*tail);
                continue;
            }
            let Some((id, args)) = folded.call() else {
                continue;
            };
            let args = args.to_vec();
            let lemma = if id == append {
                if let [_, first, second] = args.as_slice() {
                    parts.push(*first);
                    parts.push(*second);
                }
                length_append
            } else if id == replicate {
                length_replicate
            } else if id == self.names.contents {
                length_contents
            } else {
                continue;
            };
            let term = self.call(crate::make::Head::Global(lemma), &args, Vec::new())?;
            let ty = self.param_type(lemma, &args, usize::MAX)?;
            lemmas.push((term, ty));
        }
        Ok(lemmas)
    }

    /// `word` where `value` is `contents(word)` as it is written.
    fn contents_of(&mut self, value: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        let folded = self.force(value, Unfolding::No)?;
        Ok(match folded.call() {
            Some((id, [_, word])) if id == self.names.contents => Some(*word),
            _ => None,
        })
    }

    /// `Equal(to_bytes(item), bytes)`, where the bytes read as `item` and are
    /// `.Uninitialized` where its layout leaves a byte free: `read_and_padded_bytes_are_to_bytes`.
    fn exact(&mut self, left: &Value<'r>, right: &Value<'r>) -> Result<Option<TermId>, CoreError> {
        let Some(to_bytes) = self.cx.signature().builtins().global(Known::BytesToBytes) else {
            return Ok(None);
        };
        let folded = self.force(left, Unfolding::No)?;
        let Some((id, [of, item])) = folded.call() else {
            return Ok(None);
        };
        if id != to_bytes {
            return Ok(None);
        }
        let exact_to_bytes = self.names.steps[13];
        let args = [*of, *item, *right];
        let mut proofs = Vec::new();
        for index in 3..7 {
            let goal = self.param_type(exact_to_bytes, &args, index)?;
            let Some(proof) = self.prove(&goal, 1)? else {
                return Ok(None);
            };
            proofs.push(proof);
        }
        Ok(Some(self.call(
            crate::make::Head::Global(exact_to_bytes),
            &args,
            proofs,
        )?))
    }

    /// The word of a `Byte` made from the numbers of a list,
    /// `[number_at(values, at)]`, read back by `number_at_reads_as_byte`.
    fn number_read(&mut self, word: &Value<'r>) -> Result<Option<TermId>, CoreError> {
        let Value::Ctor(id, args, ..) = self.force(word, Unfolding::Yes)? else {
            return Ok(None);
        };
        let (true, [_, head, _]) = (id == self.names.cons, args.as_ref()) else {
            return Ok(None);
        };
        let head = self.force(head, Unfolding::No)?;
        let Some((id, [values, at])) = head.call() else {
            return Ok(None);
        };
        let (number_at, read_number_at) = (self.names.steps[11], self.names.steps[12]);
        if id != number_at {
            return Ok(None);
        }
        let args = [*values, *at];
        let inside = self.param_type(read_number_at, &args, 2)?;
        let Some(inside) = self.prover.arithmetic(self.cx, self.levels, &inside)? else {
            return Ok(None);
        };
        Ok(Some(self.call(
            crate::make::Head::Global(read_number_at),
            &args,
            vec![inside],
        )?))
    }

    /// The scalar whose bytes `word` is: `X` in `fixed_integer_bytes(.., X)` and in
    /// the word of `address_rep(.., X)`, read through `scalar_word`.
    fn scalar_made(&mut self, word: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
        let mut current = *word;
        for _ in 0..MAX_DEPTH {
            let folded = self.force(&current, Unfolding::No)?;
            let (id, spine) = match &folded {
                Value::Rigid(Head::Global(id, ..), spine) => (Some(*id), spine.as_slice()),
                Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => {
                    (Some(*id), spine.as_slice())
                }
                _ => (None, &[][..]),
            };
            match (id, spine) {
                (Some(id), [Elim::App(args)]) if id == self.names.integer_bytes => {
                    return Ok(args.get(2).cloned());
                }
                (Some(id), [Elim::App(args), Elim::Proj(..)]) if id == self.names.address_rep => {
                    return Ok(args.get(1).cloned());
                }
                _ => {}
            }
            match folded {
                Value::Unfold(_, _, work) => current = work.get(self.cx, 0)?,
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    /// The type of parameter `index` of the global `id`, at the arguments
    /// given before it, and its result where `index` is past them. The
    /// parameters past `arguments` are proofs, and no type of a later one reads
    /// them.
    fn param_type(
        &mut self,
        id: GlobalId,
        args: &[Value<'r>],
        index: usize,
    ) -> Result<Value<'r>, CoreError> {
        let ty = self.cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
        let ty = eval_at(self.cx, &Env::empty(), ty, 0)?;
        let Value::Pi(closure, _) = self.force(&ty, Unfolding::Yes)? else {
            return Err(CoreError::Malformed);
        };
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut env = closure.env;
        for (at, binder) in binders.iter().enumerate() {
            if at == index {
                return eval_at(self.cx, &env, binder.ty, self.depth);
            }
            let unit = crate::make::ctor_value(self.cx, self.names.unit, self.cx.region().run([]));
            env = env.push(self.cx.region(), args.get(at).cloned().unwrap_or(unit));
        }
        eval_at(self.cx, &env, closure.body, self.depth)
    }

    /// Whether `goal`, an `Equal(b, .Yes)`, has a `b` that computes to a
    /// constructor, which is then `.No`.
    fn computes_to_no(&mut self, goal: &Value<'r>) -> Result<bool, CoreError> {
        let Value::TypeCon(_, args, ..) = self.force(goal, Unfolding::Yes)? else {
            return Ok(false);
        };
        let [_, left, _] = args.as_ref() else {
            return Ok(false);
        };
        Ok(matches!(self.force(left, Unfolding::All)?, Value::Ctor(..)))
    }

    /// The bytes of a value at its own type: their length by `length_of_bytes_is_size`,
    /// and their reading by `to_bytes_reads_back`, where the type is whole.
    fn own_lemma(&mut self, goal: &Value<'r>) -> Result<Option<TermId>, CoreError> {
        let Some((ty, item)) = self.own else {
            return Ok(None);
        };
        let (bytes_len, reads_to_bytes) = (self.names.steps[9], self.names.steps[10]);
        let args = [ty, item];
        for lemma in [bytes_len, reads_to_bytes] {
            let gives = self.param_type(lemma, &args, usize::MAX)?;
            if !self.same_head(goal, &gives)? || !self.same(goal, &gives)? {
                continue;
            }
            if lemma == bytes_len {
                return Ok(Some(self.call(
                    crate::make::Head::Global(lemma),
                    &args,
                    Vec::new(),
                )?));
            }
            let whole = self.param_type(lemma, &args, 2)?;
            let Some(whole) = self.prove(&whole, 1)? else {
                return Ok(None);
            };
            return Ok(Some(self.call(
                crate::make::Head::Global(lemma),
                &args,
                vec![whole],
            )?));
        }
        Ok(None)
    }

    /// Whether two types are made by the same type former or the same call,
    /// as they are written.
    fn same_head(&mut self, one: &Value<'r>, other: &Value<'r>) -> Result<bool, CoreError> {
        let one = self.force(one, Unfolding::No)?;
        let other = self.force(other, Unfolding::No)?;
        Ok(match (&one, &other) {
            (Value::TypeCon(a, _, ..), Value::TypeCon(b, _, ..)) => a == b,
            _ => matches!((one.call(), other.call()), (Some((a, _)), Some((b, _))) if a == b),
        })
    }

    /// The bound of an address made here: the address the pieces were of,
    /// with its own bound where the program has it in hand and the type it
    /// is read at is no larger, and by 3.1 otherwise.
    fn address_bound(&mut self, view: &Value<'r>) -> Result<Option<TermId>, CoreError> {
        let folded = self.force(view, Unfolding::No)?;
        let Some((id, [to, made])) = folded.call() else {
            return Ok(None);
        };
        if id != self.names.address_rep {
            return Ok(None);
        }
        let (to, made) = (*to, *made);
        let [_, address_as, _, _, _, bounded_as, bounded_smaller, ..] = self.names.steps;
        let made_forced = self.force(&made, Unfolding::No)?;
        let Some((as_id, [from, _, of])) = made_forced.call() else {
            if self.prover.in_hand(self.cx, &made)? {
                let ref_ty = self.ref_of(&to)?;
                return Ok(Some(self.call(
                    crate::make::Head::Global(self.names.held_bounded),
                    &[ref_ty, made],
                    Vec::new(),
                )?));
            }
            // Otherwise the two bounds are read off the type, by 3.1.
            self.unbounded.get_or_insert((made, to));
            return Ok(None);
        };
        if as_id != address_as {
            return Ok(None);
        }
        let (from, of) = (*from, *of);
        let args = [from, to, of];
        let high = self.param_type(bounded_as, &args, 4)?;
        if self.prover.in_hand(self.cx, &of)? {
            let ref_ty = self.ref_of(&from)?;
            let bound = self.call(
                crate::make::Head::Global(self.names.held_bounded),
                &[ref_ty, of],
                Vec::new(),
            )?;
            let fits = self.param_type(bounded_smaller, &args, 4)?;
            if let Some(fits) = self.prover.arithmetic(self.cx, self.levels, &fits)? {
                return Ok(Some(self.call(
                    crate::make::Head::Global(bounded_smaller),
                    &args,
                    vec![bound, fits],
                )?));
            }
            // At a larger type the address keeps its low bound, and the
            // high one is asked at the type it is read at.
            if let Some(high) = self.prover.arithmetic(self.cx, self.levels, &high)? {
                let held = self.global(self.names.steps[7], vec![ref_ty, of])?;
                let Value::TupleTy(closure, _) = self.force(&held, Unfolding::Yes)? else {
                    return Ok(None);
                };
                let telescope = self
                    .cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?;
                let name = telescope.first().ok_or(CoreError::Malformed)?.name;
                let low = self.term(Term::Proj(bound, 0, name), Vec::new());
                return Ok(Some(self.call(
                    crate::make::Head::Global(bounded_as),
                    &args,
                    vec![low, high],
                )?));
            }
        }
        let low = self.param_type(bounded_as, &args, 3)?;
        let (Some(low), Some(high)) = (
            self.prover.arithmetic(self.cx, self.levels, &low)?,
            self.prover.arithmetic(self.cx, self.levels, &high)?,
        ) else {
            self.unbounded.get_or_insert((of, to));
            return Ok(None);
        };
        Ok(Some(self.call(
            crate::make::Head::Global(bounded_as),
            &args,
            vec![low, high],
        )?))
    }

    /// `Pointer(to)`.
    fn ref_of(&mut self, to: &Value<'r>) -> Result<Value<'r>, CoreError> {
        let Some(id) = self.cx.signature().builtins().global(Known::MemoryPointer) else {
            return Err(CoreError::BadId);
        };
        self.global(id, vec![*to])
    }
}

/// The element type, the count and the numbers where `Valid(ty, bytes)` is
/// `Valid(Array(E, n), contents(numbers(values)))`: the goal that
/// `array_of_plain_is_plain` of `bytes.lus` proves from a proof of `Plain(E)`
/// (`lang.md` 3.5).
///
/// # Cost
///
/// One [`force_at_with`] of `ty` and then a walk down the bytes while they are
/// calls that hold `contents(numbers(values))` unfolded, at most [`MAX_DEPTH`]
/// steps. It reads no cell of the array.
///
/// # Called by
///
/// `lus_elab::holes::Decide::plain_array`.
pub fn array_over_numbers<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    bytes: &Value<'r>,
) -> Result<Option<(Value<'r>, Value<'r>, Value<'r>)>, CoreError> {
    let forced = force_at_with(cx, *ty, 0, Unfolding::Yes)?;
    let Some((element, count)) = array_of(cx, &forced) else {
        return Ok(None);
    };
    Ok(numbers_of(cx, bytes)?.map(|values| (element, count, values)))
}

/// `values` where `list` is `contents(numbers(values))`, as it is written
/// or once the calls that hold it, as `append` of no entry, unfold.
fn numbers_of<'r>(cx: &Cx<'r>, list: &Value<'r>) -> Result<Option<Value<'r>>, CoreError> {
    let builtins = cx.signature().builtins();
    let (Some(contents), Some(numbers)) = (
        builtins.global(Known::PreludeContents),
        builtins.global(Known::BytesNumbers),
    ) else {
        return Ok(None);
    };
    let mut current = *list;
    for _ in 0..MAX_DEPTH {
        let folded = force_at_with(cx, current, 0, Unfolding::No)?;
        if let Some((id, [_, of])) = folded.call()
            && id == contents
            && let Some((made, [values])) = force_at_with(cx, *of, 0, Unfolding::No)?.call()
            && made == numbers
        {
            return Ok(Some(*values));
        }
        match folded {
            Value::Unfold(_, _, work) => current = work.get(cx, 0)?,
            _ => return Ok(None),
        }
    }
    Ok(None)
}

/// The element type and the length of a forced array type.
fn array_of<'r>(cx: &Cx<'r>, forced: &Value<'r>) -> Option<(Value<'r>, Value<'r>)> {
    if let Value::Array(parts) = forced {
        return Some((parts.0, parts.1));
    }
    let Value::Rigid(Head::Global(found, ..), spine) = forced else {
        return None;
    };
    if Some(*found) != cx.signature().builtins().global(Known::PreludeArray) {
        return None;
    }
    match spine.as_slice() {
        [Elim::App(args)] => match args.as_ref() {
            [elem, length] => Some((*elem, *length)),
            _ => None,
        },
        _ => None,
    }
}
