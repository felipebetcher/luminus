//! `Valid` (`lang.md` 3.5): whether a list of contents of `Byte` is a value
//! of a type. It is decided by looking at the type, then at the bytes:
//!
//! - at an integer type and at `Byte`, every byte is full;
//! - at a `Ref(T)`, the bytes are the eight pieces of one address, in
//!   order;
//! - at an `Array(T, n)`, the bytes of each element are read at `T`;
//! - at a tuple type and at a `type` with one constructor, the bytes of
//!   each field are read at the type of the field, and the bytes of padding
//!   are free;
//! - at `Unaligned(T)`, the bytes are read at `T`;
//! - at a function type, never;
//! - at a type whose layout is not known, it is not decided;
//! - `to_bytes(value)` with `value: T` is a value of `T`.
//!
//! A type with a field that is erased or tracked is no type of bytes: a
//! proof or a token is not made from them. The rule of a `type` with a tag
//! is not read here yet.
//!
//! The layouts are those of `lang.md` section 5: the fields in the program
//! in the order they are declared, each at the next offset its alignment
//! divides, and the size rounded up to the largest alignment.
//!
//! The bytes are read as far as they are known: a list written out, the
//! `contents` of a list of bytes, an `append`, a `replicate`, and
//! `to_bytes(value)` by the layout of the type of `value`. Where the length
//! of a part is no number, the place of what follows it is not known, and
//! the bytes are a value only of a type that asks the same of every byte.

use crate::class::{Class4, Locals, class_of};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, Unfolding, eval_at, force_at, force_at_with};
use crate::ids::{GlobalId, Lvl, Name, Origin, TypeConId};
use crate::integer::{Integer, integer_at};
use crate::level::LevelGraph;
use crate::term::{Binder, Written};
use crate::value::{Elim, Env, Head, UnfoldHead, Value};

/// The most runs a layout or a list of bytes is read as. A type or a list
/// past it is not decided.
const MAX_RUNS: usize = 1 << 16;

/// What `Valid` says of a type and bytes.
#[derive(Clone, Debug)]
pub enum Valid {
    /// The bytes are a value of the type.
    Yes,
    /// They are not, or no bytes are.
    No(Fails),
    /// It is not decided.
    Open(Fails),
}

impl Valid {
    /// Whether the bytes are a value of the type.
    pub fn is_yes(&self) -> bool {
        matches!(self, Valid::Yes)
    }
}

/// Where a reading stopped, and why.
#[derive(Clone, Debug)]
pub struct Fails {
    /// The fields the walk went into, the outermost first.
    pub path: Vec<Name>,
    /// The byte that no rule reads, counted from the first, when its place
    /// is known.
    pub byte: Option<u64>,
    /// Why.
    pub why: Why,
}

/// What an integer type and `Byte` ask of a byte: that it is full.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Leaf {
    /// A byte of an integer.
    Integer,
    /// A `Byte`.
    Byte,
}

/// What a byte is, where a `Ref` asks a piece of an address.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Found {
    /// `.Uninit`.
    Uninit,
    /// A number.
    Number,
    /// A byte that nothing says is a piece of an address.
    NotKnown,
    /// A piece of an address, but not the next one of the address the
    /// first byte names.
    OtherPiece,
}

/// Why a reading stopped.
#[derive(Clone, Debug)]
pub enum Why {
    /// A byte is `.Uninit` where the type asks a full one.
    Uninit(Leaf),
    /// This part of the bytes is not known to be full.
    NotFull(Leaf, Value),
    /// A byte is not the piece a `Ref` asks. The number is the piece.
    NotPiece(Found, u64),
    /// The bytes are fewer than the type has: how many, and the size.
    Short(u64, u64),
    /// The bytes are more than the type has: the size.
    Long(u64),
    /// The length of this part of the bytes is no number, so the place of
    /// each byte after it is not known.
    NoPlace(Value),
    /// The type is, or holds, a function type.
    Function,
    /// A field is erased.
    Erased,
    /// A field is tracked.
    Tracked,
    /// A `type` that needs a tag: its rule is not read yet.
    Tag(Value, Vec<Name>),
    /// The layout of this part of the type is not known. The names are
    /// those of the variables it stands under, past those of the type.
    Layout(Value, Vec<Name>),
}

/// The `T` and the `bytes` of a type that is `Valid(T, bytes)`.
pub fn valid_of(cx: &Cx, ty: &Value, rec: u32) -> Result<Option<(Value, Value)>, CoreError> {
    let Some(former) = cx.signature().builtins().valid else {
        return Ok(None);
    };
    let Value::Rigid(Head::Global(id), spine) = force_at(cx, ty.clone(), rec)? else {
        return Ok(None);
    };
    if id != former {
        return Ok(None);
    }
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    Ok(match &args[..] {
        [of, bytes] => Some((of.clone(), bytes.clone())),
        _ => None,
    })
}

/// Whether `bytes` is a value of the type `ty`. Both stand under `locals`.
/// `levels` takes the edges that comparing two sorts records.
pub fn valid(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    locals: Locals<'_>,
    ty: &Value,
    bytes: &Value,
) -> Result<Valid, CoreError> {
    let mut judge = Judge {
        cx,
        levels,
        outer: locals,
        inner: Vec::new(),
        names: Vec::new(),
        path: Vec::new(),
        formers: Vec::new(),
    };
    let layout = judge.layout(ty.clone(), 0)?;
    // A type that is never one of bytes has no value among them, whatever
    // they are.
    if let Err((true, fails)) = &layout {
        return Ok(Valid::No(fails.clone()));
    }
    // The bytes of a value of the type are that value.
    if let Some((of, _)) = judge.value_bytes(bytes)?
        && judge.same(&of, ty)?
    {
        return Ok(Valid::Yes);
    }
    let layout = match layout {
        Ok(layout) => layout,
        Err((_, fails)) => return Ok(Valid::Open(fails)),
    };
    let mut given = Vec::new();
    judge.read(bytes.clone(), &mut given, 0)?;
    judge.fit(&layout, &given)
}

/// What the type asks of a run of its bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Need {
    /// Each is full.
    Full(Leaf),
    /// Each is free: padding.
    Free,
    /// The eight pieces of one address, in order.
    Address,
}

/// A run of bytes of a layout that the type asks one thing of.
#[derive(Clone, Debug)]
struct Asked {
    need: Need,
    count: u64,
    /// The field it is in.
    path: Vec<Name>,
}

/// The layout of a type: its size, its alignment, and what it asks of each
/// byte, in order. The counts of the runs add up to the size.
#[derive(Clone, Debug)]
struct Layout {
    size: u64,
    align: u64,
    runs: Vec<Asked>,
}

/// What is known of a byte.
#[derive(Clone, Debug)]
enum Kind {
    /// `.Uninit`.
    Uninit,
    /// A number.
    Number,
    /// This piece of this address.
    Piece(Value, u64),
    /// Full, and no more is known.
    Full,
    /// Nothing is known.
    Unknown,
}

/// A run of bytes that are all of one kind. A count that is no number is
/// `None`.
#[derive(Clone, Debug)]
struct Given {
    kind: Kind,
    count: Option<u64>,
    /// The part of the list it was read from.
    from: Value,
}

/// A layout, or why there is none: `true` when no bytes are a value of the
/// type, and `false` when it is not decided.
type Laid = Result<Layout, (bool, Fails)>;

/// One walk over a type. The variables below `outer.depth()` are the
/// caller's; the ones above are the fields the walk opened.
struct Judge<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    outer: Locals<'a>,
    /// The type of each field the walk opened.
    inner: Vec<Option<Value>>,
    /// Their names.
    names: Vec<Name>,
    /// The fields the walk is inside of.
    path: Vec<Name>,
    /// The formers whose fields the walk is reading: one that holds itself
    /// has no layout.
    formers: Vec<TypeConId>,
}

/// A global applied to its arguments, folded or not.
fn call_of(value: &Value) -> Option<(GlobalId, &[Value])> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id), spine) => (*id, spine),
        Value::Unfold(UnfoldHead::Global(id), spine, _) => (*id, spine),
        _ => return None,
    };
    match spine.as_slice() {
        [Elim::App(args)] => Some((id, args)),
        _ => None,
    }
}

/// The next offset that `align` divides, at or past `offset`.
fn round_up(offset: u64, align: u64) -> Option<u64> {
    let rest = offset.checked_rem(align)?;
    if rest == 0 {
        return Some(offset);
    }
    offset.checked_add(align.checked_sub(rest)?)
}

impl Judge<'_> {
    fn level(&self) -> Lvl {
        let opened = u32::try_from(self.inner.len()).unwrap_or(u32::MAX);
        Lvl(self.outer.depth().saturating_add(opened))
    }

    fn type_of(&self, level: Lvl) -> Option<Value> {
        match level.0.checked_sub(self.outer.depth()) {
            None => self.outer.type_of(level),
            Some(at) => self.inner.get(at as usize).cloned().flatten(),
        }
    }

    /// The class of a type under the fields the walk opened.
    fn class(&self, ty: &Value) -> Result<Class4, CoreError> {
        let lookup = |level: Lvl| self.type_of(level);
        let seen = Locals::Lookup(self.level(), &lookup);
        class_of(self.cx, seen, ty)
    }

    /// Whether two values under the caller's variables convert.
    fn same(&mut self, one: &Value, other: &Value) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth: Lvl(self.outer.depth()),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let same = convert_at(self.cx, self.levels, at, one, other, &mut NoSolving, 0)?;
        Ok(same.is_equal())
    }

    fn fails(&self, why: Why) -> Fails {
        Fails {
            path: self.path.clone(),
            byte: None,
            why,
        }
    }

    fn no(&self, why: Why) -> Result<Laid, CoreError> {
        Ok(Err((true, self.fails(why))))
    }

    /// A part whose layout is not known.
    fn open(&self, ty: Value) -> Result<Laid, CoreError> {
        let why = Why::Layout(ty, self.names.clone());
        Ok(Err((false, self.fails(why))))
    }

    fn one(&self, need: Need, count: u64, align: u64) -> Result<Laid, CoreError> {
        Ok(Ok(Layout {
            size: count,
            align,
            runs: vec![Asked {
                need,
                count,
                path: self.path.clone(),
            }],
        }))
    }

    /// The layout of a type (`lang.md` section 5).
    fn layout(&mut self, ty: Value, rec: u32) -> Result<Laid, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let forced = force_at(self.cx, ty, rec)?;
        match integer_at(self.cx, &forced, rec)? {
            Integer::Closed(integer) => {
                let bytes = u64::from(integer.width.bytes());
                return self.one(Need::Full(Leaf::Integer), bytes, bytes);
            }
            Integer::Open => return self.open(forced),
            Integer::Other => {}
        }
        let builtins = *self.cx.signature().builtins();
        match &forced {
            Value::Pi(..) => self.no(Why::Function),
            Value::TupleTy(closure, _) => {
                let binders = self.cx.store().telescope(closure.telescope);
                let binders = binders.ok_or(CoreError::BadId)?.to_vec();
                self.fields(&binders, closure.env.clone(), next)
            }
            Value::TypeCon(id, args) => self.former(*id, args, forced.clone(), next),
            Value::Array(parts) => self.array(parts.0.clone(), &parts.1, forced.clone(), next),
            Value::Rigid(Head::Global(id), spine) => {
                let args: &[Value] = match spine.as_slice() {
                    [] => &[],
                    [Elim::App(args)] => args,
                    _ => return self.open(forced.clone()),
                };
                match args {
                    [] if builtins.byte == Some(*id) => self.one(Need::Full(Leaf::Byte), 1, 1),
                    [_] if builtins.ref_type == Some(*id) => self.one(Need::Address, 8, 8),
                    [of] if builtins.unaligned == Some(*id) => {
                        Ok(self.layout(of.clone(), next)?.map(|laid| Layout {
                            size: laid.size,
                            align: 1,
                            runs: laid.runs,
                        }))
                    }
                    [elem, length] if builtins.array == Some(*id) => {
                        self.array(elem.clone(), length, forced.clone(), next)
                    }
                    _ => self.open(forced.clone()),
                }
            }
            _ => self.open(forced),
        }
    }

    /// `Array(T, n)`: `n` times the layout of `T`, at its alignment.
    fn array(
        &mut self,
        elem: Value,
        length: &Value,
        whole: Value,
        rec: u32,
    ) -> Result<Laid, CoreError> {
        let of_one = match self.layout(elem, rec)? {
            Ok(of_one) => of_one,
            Err(fails) => return Ok(Err(fails)),
        };
        let length = match force_at(self.cx, length.clone(), rec)? {
            Value::Nat(number) => u64::try_from(&number).ok(),
            Value::Ctor(id, args)
                if self.cx.signature().builtins().zero == Some(id) && args.is_empty() =>
            {
                Some(0)
            }
            _ => None,
        };
        let Some(length) = length else {
            return self.open(whole);
        };
        let Some(size) = of_one.size.checked_mul(length) else {
            return self.open(whole);
        };
        let runs = match of_one.runs.as_slice() {
            _ if size == 0 => Vec::new(),
            // One run of each element is one run of the array.
            [only] if only.need != Need::Address => vec![Asked {
                need: only.need,
                count: size,
                path: only.path.clone(),
            }],
            runs => {
                let fits = usize::try_from(length)
                    .ok()
                    .and_then(|length| length.checked_mul(runs.len()))
                    .filter(|total| *total <= MAX_RUNS);
                let Some(total) = fits else {
                    return self.open(whole);
                };
                let mut all = Vec::with_capacity(total);
                for _ in 0..length {
                    all.extend(runs.iter().cloned());
                }
                all
            }
        };
        Ok(Ok(Layout {
            size,
            align: of_one.align,
            runs,
        }))
    }

    /// A `type` at its arguments. With one constructor it is its fields;
    /// with another count it needs a tag or has no value.
    fn former(
        &mut self,
        id: TypeConId,
        args: &[Value],
        whole: Value,
        rec: u32,
    ) -> Result<Laid, CoreError> {
        // A record holds the address of its own type and never the type.
        if self.formers.contains(&id) {
            return self.open(whole);
        }
        let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
        let params = self.cx.store().telescope_len(decl.params) as usize;
        let ctors = decl.ctors.clone();
        let Some(given) = args.get(..params) else {
            return self.open(whole);
        };
        let [ctor] = ctors.as_slice() else {
            let why = Why::Tag(whole, self.names.clone());
            return Ok(Err((false, self.fails(why))));
        };
        let fields = self
            .cx
            .signature()
            .ctor(*ctor)
            .and_then(|decl| self.cx.store().telescope(decl.fields))
            .ok_or(CoreError::BadId)?
            .to_vec();
        let env = Env::empty().extend(given.iter().cloned());
        self.formers.push(id);
        let laid = self.fields(&fields, env, rec);
        self.formers.pop();
        laid
    }

    /// A run of fields, laid out as a C struct: each at the next offset its
    /// alignment divides, and the size rounded up to the largest alignment.
    /// A field that is erased or tracked ends the walk: a proof or a token
    /// is not made from bytes.
    fn fields(&mut self, binders: &[Binder], env: Env, rec: u32) -> Result<Laid, CoreError> {
        let before = self.inner.len();
        let laid = self.fields_in(binders, env, rec);
        self.inner.truncate(before);
        self.names.truncate(before);
        laid
    }

    fn fields_in(&mut self, binders: &[Binder], mut env: Env, rec: u32) -> Result<Laid, CoreError> {
        let here = self.path.clone();
        let mut made = Layout {
            size: 0,
            align: 1,
            runs: Vec::new(),
        };
        let pad = |made: &mut Layout, to: u64| {
            if to > made.size {
                made.runs.push(Asked {
                    need: Need::Free,
                    count: to.saturating_sub(made.size),
                    path: here.clone(),
                });
                made.size = to;
            }
        };
        for binder in binders {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            self.path.push(binder.name);
            let class = match binder.written {
                Written::Ghost => Class4::Zero,
                Written::Tracked => Class4::Tracked,
                Written::Once | Written::None => self.class(&ty)?,
            };
            let laid = match class {
                Class4::Zero => self.no(Why::Erased)?,
                Class4::Tracked => self.no(Why::Tracked)?,
                Class4::One | Class4::Many | Class4::Unknown => self.layout(ty.clone(), rec)?,
            };
            self.path.pop();
            let field = match laid {
                Ok(field) => field,
                Err(fails) => return Ok(Err(fails)),
            };
            let end = round_up(made.size, field.align)
                .and_then(|start| Some((start, start.checked_add(field.size)?)));
            let Some((start, end)) = end else {
                return self.open(ty);
            };
            pad(&mut made, start);
            made.runs.extend(field.runs);
            made.size = end;
            made.align = made.align.max(field.align);
            if made.runs.len() > MAX_RUNS {
                return self.open(ty);
            }
            env = env.push(Value::var(self.level()));
            self.inner.push(Some(ty));
            self.names.push(binder.name);
        }
        if let Some(end) = round_up(made.size, made.align) {
            pad(&mut made, end);
        }
        Ok(Ok(made))
    }

    /// The type and the value of bytes that are `to_bytes(value)`.
    fn value_bytes(&mut self, bytes: &Value) -> Result<Option<(Value, Value)>, CoreError> {
        let Some(to_bytes) = self.cx.signature().builtins().to_bytes else {
            return Ok(None);
        };
        let forced = force_at(self.cx, bytes.clone(), 0)?;
        Ok(match call_of(&forced) {
            Some((id, [of, value])) if id == to_bytes => Some((of.clone(), value.clone())),
            _ => None,
        })
    }

    /// Reads a list of contents of `Byte` as runs.
    fn read(&mut self, bytes: Value, into: &mut Vec<Given>, rec: u32) -> Result<(), CoreError> {
        self.list(bytes, true, into, rec)
    }

    /// Reads a list as runs: of contents of `Byte`, or of `Byte` where it
    /// stands under `contents`, and every entry is then full.
    fn list(
        &mut self,
        list: Value,
        contents: bool,
        into: &mut Vec<Given>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let builtins = *self.cx.signature().builtins();
        let mut list = list;
        let mut steps = rec;
        // The list as it was written, where what is read is what a
        // definition unfolds to.
        let mut written: Option<Value> = None;
        loop {
            if steps >= MAX_DEPTH || into.len() > MAX_RUNS {
                into.push(Given {
                    kind: Kind::Unknown,
                    count: None,
                    from: list,
                });
                return Ok(());
            }
            steps = steps.saturating_add(1);
            // A function of the prelude over a list is read as it is
            // written: unfolded, it is a `match` on what it was given.
            let folded = force_at_with(self.cx, list.clone(), 0, Unfolding::No)?;
            if let Some((id, args)) = call_of(&folded) {
                match args {
                    [_, values] if contents && builtins.contents == Some(id) => {
                        return self.list(values.clone(), false, into, steps);
                    }
                    [_, left, right] if builtins.append == Some(id) => {
                        self.list(left.clone(), contents, into, steps)?;
                        list = right.clone();
                        written = None;
                        continue;
                    }
                    [_, count, item] if builtins.replicate == Some(id) => {
                        let count = match force_at(self.cx, count.clone(), 0)? {
                            Value::Nat(number) => u64::try_from(&number).ok(),
                            _ => None,
                        };
                        let kind = self.entry(item, contents)?;
                        into.push(Given {
                            kind,
                            count,
                            from: folded.clone(),
                        });
                        return Ok(());
                    }
                    [of, value] if contents && builtins.to_bytes == Some(id) => {
                        let (of, value) = (of.clone(), value.clone());
                        return self.bytes_of_value(of, value, folded.clone(), into, steps);
                    }
                    _ => {}
                }
            }
            if let Value::Unfold(_, _, work) = &folded {
                list = work.get(self.cx, 0)?;
                written.get_or_insert(folded);
                continue;
            }
            match force_at(self.cx, folded.clone(), 0)? {
                Value::Ctor(id, args) if builtins.nil == Some(id) && args.len() <= 1 => {
                    return Ok(());
                }
                Value::Ctor(id, args) if builtins.cons == Some(id) => {
                    let [_, head, tail] = args.as_ref() else {
                        return Err(CoreError::Malformed);
                    };
                    let kind = self.entry(head, contents)?;
                    into.push(Given {
                        kind,
                        count: Some(1),
                        from: head.clone(),
                    });
                    list = tail.clone();
                    written = None;
                }
                _ => {
                    // A list of bytes that is not written out: each is a
                    // `Byte`, so each is full.
                    let kind = match contents {
                        true => Kind::Unknown,
                        false => Kind::Full,
                    };
                    into.push(Given {
                        kind,
                        count: None,
                        from: written.unwrap_or(folded),
                    });
                    return Ok(());
                }
            }
        }
    }

    /// What one entry of a list is: a content of `Byte`, or a `Byte`.
    fn entry(&mut self, entry: &Value, content: bool) -> Result<Kind, CoreError> {
        if !content {
            return self.byte(entry);
        }
        let builtins = *self.cx.signature().builtins();
        match force_at(self.cx, entry.clone(), 0)? {
            Value::Ctor(id, _) if builtins.uninit == Some(id) => Ok(Kind::Uninit),
            Value::Ctor(id, args) if builtins.init == Some(id) => match args.last() {
                Some(byte) => self.byte(byte),
                None => Ok(Kind::Unknown),
            },
            _ => Ok(Kind::Unknown),
        }
    }

    /// What a `Byte` is: a number, a piece of an address, or one of the two
    /// that is not told apart.
    fn byte(&mut self, byte: &Value) -> Result<Kind, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let forced = force_at(self.cx, byte.clone(), 0)?;
        Ok(match call_of(&forced) {
            Some((id, [_])) if builtins.byte_number == Some(id) => Kind::Number,
            Some((id, [_, of, piece])) if builtins.byte_piece == Some(id) => {
                let piece = match force_at(self.cx, piece.clone(), 0)? {
                    Value::Nat(number) => u64::try_from(&number).ok(),
                    Value::Ctor(id, args) if builtins.zero == Some(id) && args.is_empty() => {
                        Some(0)
                    }
                    _ => None,
                };
                match piece {
                    Some(piece) => Kind::Piece(of.clone(), piece),
                    None => Kind::Full,
                }
            }
            _ => Kind::Full,
        })
    }

    /// The bytes of a value, by the layout of its type: a byte of padding
    /// is `.Uninit`, the bytes of an address are its pieces, and any other
    /// is full.
    fn bytes_of_value(
        &mut self,
        of: Value,
        value: Value,
        from: Value,
        into: &mut Vec<Given>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let kept = (
            std::mem::take(&mut self.inner),
            std::mem::take(&mut self.names),
            std::mem::take(&mut self.path),
            std::mem::take(&mut self.formers),
        );
        let laid = self.layout(of, rec);
        (self.inner, self.names, self.path, self.formers) = kept;
        let Ok(laid) = laid? else {
            into.push(Given {
                kind: Kind::Unknown,
                count: None,
                from,
            });
            return Ok(());
        };
        // The pieces are those of the value where the value is the address.
        // An address in a field is full, and which address it is is not
        // said.
        let whole = matches!(laid.runs.as_slice(), [only] if only.need == Need::Address);
        for run in &laid.runs {
            match run.need {
                Need::Address if whole => {
                    for piece in 0..8 {
                        into.push(Given {
                            kind: Kind::Piece(value.clone(), piece),
                            count: Some(1),
                            from: from.clone(),
                        });
                    }
                }
                Need::Address | Need::Full(_) => into.push(Given {
                    kind: Kind::Full,
                    count: Some(run.count),
                    from: from.clone(),
                }),
                Need::Free => into.push(Given {
                    kind: Kind::Uninit,
                    count: Some(run.count),
                    from: from.clone(),
                }),
            }
        }
        Ok(())
    }

    /// Reads the bytes at the layout.
    fn fit(&mut self, layout: &Layout, given: &[Given]) -> Result<Valid, CoreError> {
        if given.iter().any(|run| run.count.is_none()) {
            return Ok(self.fit_anywhere(layout, given));
        }
        let mut bytes = Cursor {
            runs: given,
            at: 0,
            used: 0,
            offset: 0,
        };
        for asked in &layout.runs {
            let mut left = asked.count;
            let mut address: Option<Value> = None;
            while left > 0 {
                let byte = bytes.offset;
                let stops = |why: Why| Fails {
                    path: asked.path.clone(),
                    byte: Some(byte),
                    why,
                };
                let Some((run, there)) = bytes.peek() else {
                    return Ok(Valid::No(stops(Why::Short(byte, layout.size))));
                };
                let taken = match asked.need {
                    Need::Address => 1,
                    Need::Full(_) | Need::Free => there.min(left),
                };
                match (asked.need, &run.kind) {
                    (Need::Free, _) => {}
                    (Need::Full(_), Kind::Number | Kind::Piece(..) | Kind::Full) => {}
                    (Need::Full(leaf), Kind::Uninit) => {
                        return Ok(Valid::No(stops(Why::Uninit(leaf))));
                    }
                    (Need::Full(leaf), Kind::Unknown) => {
                        let why = Why::NotFull(leaf, run.from.clone());
                        return Ok(Valid::Open(stops(why)));
                    }
                    (Need::Address, kind) => {
                        let piece = asked.count.saturating_sub(left);
                        let found = match kind {
                            Kind::Uninit => Some(Found::Uninit),
                            Kind::Number => Some(Found::Number),
                            Kind::Full | Kind::Unknown => Some(Found::NotKnown),
                            Kind::Piece(of, number) => {
                                let of = of.clone();
                                let first = address.get_or_insert_with(|| of.clone()).clone();
                                match *number == piece && self.same(&first, &of)? {
                                    true => None,
                                    false => Some(Found::OtherPiece),
                                }
                            }
                        };
                        if let Some(found) = found {
                            let fails = stops(Why::NotPiece(found, piece));
                            return Ok(match found {
                                Found::NotKnown => Valid::Open(fails),
                                _ => Valid::No(fails),
                            });
                        }
                    }
                }
                bytes.take(taken);
                left = left.saturating_sub(taken);
            }
        }
        if bytes.peek().is_some() {
            return Ok(Valid::No(Fails {
                path: Vec::new(),
                byte: Some(layout.size),
                why: Why::Long(layout.size),
            }));
        }
        Ok(Valid::Yes)
    }

    /// Bytes with a part whose length is no number: no byte past it has a
    /// place. They are a value where the type asks every byte to be full
    /// and every byte is.
    fn fit_anywhere(&self, layout: &Layout, given: &[Given]) -> Valid {
        let no_place = || {
            let from = given
                .iter()
                .find(|run| run.count.is_none())
                .map(|run| run.from.clone());
            from.map(Why::NoPlace)
        };
        let mut free = false;
        for asked in &layout.runs {
            match asked.need {
                Need::Full(_) => {}
                Need::Free => free = true,
                Need::Address => {
                    if let Some(why) = no_place() {
                        return Valid::Open(Fails {
                            path: asked.path.clone(),
                            byte: None,
                            why,
                        });
                    }
                }
            }
        }
        let leaf = layout.runs.iter().find_map(|asked| match asked.need {
            Need::Full(leaf) => Some((leaf, asked.path.clone())),
            _ => None,
        });
        let Some((leaf, path)) = leaf else {
            // Every byte is padding.
            return Valid::Yes;
        };
        let mut offset = Some(0u64);
        for run in given {
            let fails = |why: Why| Fails {
                path: path.clone(),
                byte: offset,
                why,
            };
            match run.kind {
                Kind::Number | Kind::Piece(..) | Kind::Full => {}
                Kind::Unknown => {
                    return Valid::Open(fails(Why::NotFull(leaf, run.from.clone())));
                }
                // With padding in the type, an empty byte may stand there.
                Kind::Uninit if free => {
                    if let Some(why) = no_place() {
                        return Valid::Open(fails(why));
                    }
                }
                Kind::Uninit => return Valid::No(fails(Why::Uninit(leaf))),
            }
            offset = match (offset, run.count) {
                (Some(offset), Some(count)) => offset.checked_add(count),
                _ => None,
            };
        }
        Valid::Yes
    }
}

/// Where a reading stands in the bytes.
struct Cursor<'a> {
    runs: &'a [Given],
    /// The run it is in.
    at: usize,
    /// How many bytes of that run are read.
    used: u64,
    /// How many bytes are read in all.
    offset: u64,
}

impl Cursor<'_> {
    /// The run of the next byte, and how many of its bytes are left.
    fn peek(&mut self) -> Option<(&Given, u64)> {
        loop {
            let run = self.runs.get(self.at)?;
            let left = run.count.unwrap_or(0).saturating_sub(self.used);
            if left > 0 {
                return Some((run, left));
            }
            self.at = self.at.saturating_add(1);
            self.used = 0;
        }
    }

    fn take(&mut self, count: u64) {
        self.used = self.used.saturating_add(count);
        self.offset = self.offset.saturating_add(count);
    }
}
