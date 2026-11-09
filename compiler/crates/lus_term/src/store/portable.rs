//! A piece of the store that another run can read back: the nodes some
//! roots reach, with each id local to the piece.
//!
//! Each entry of the piece is an [`Op`], in the order it was made, so what
//! an entry refers to stands before it, and the ids inside an op are places
//! in [`Piece::ops`]. What the piece names outside itself, a global, a type
//! former, a constructor, a level or a name, is a place in
//! [`Piece::outside`], which the reader maps to what stands for it in its
//! own run. A piece holds no unknown: an unknown is of one run only.
//!
//! Each op has a hash that reads its own fields, the hashes of the ops it
//! refers to, and what the writer gives for what it names outside, so two
//! pieces that write the same term give its root the same hash whatever else
//! they hold.

use lus_image::hash::{Hash, Hasher as ContentHasher};

use num_bigint::BigUint;

use super::{Evidence, TermStore};
use crate::error::{CoreError, MAX_DEPTH};
use crate::ids::{
    CertificateId, CtorId, DecidedId, FixId, FormId, GlobalId, IdMap, LetId, LevelId, MatchId,
    Name, NatId, Origin, StrId, TelescopeId, TermId, TypeConId,
};
use crate::term::{
    Binder, BranchData, DecidedData, FixData, Form, InPlace, LetData, MatchData, Range, Step, Term,
};

/// What a piece names outside itself.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Outside {
    /// A global.
    Global(GlobalId),
    /// A type former.
    TypeCon(TypeConId),
    /// A constructor.
    Ctor(CtorId),
    /// A universe level.
    Level(LevelId),
    /// A name, for printing.
    Name(Name),
    /// A decided hole a table of the run holds by its id, such as an
    /// equation of a machine extern: it is the same hole only by its id.
    Decided(DecidedId),
}

lus_image::image_enum!(Outside { 0 = Global(a0), 1 = TypeCon(a0), 2 = Ctor(a0), 3 = Level(a0), 4 = Name(a0), 5 = Decided(a0) });

/// One entry of a piece.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Op {
    /// A node.
    Term(Term),
    /// A list of terms.
    List(Vec<TermId>),
    /// A telescope.
    Telescope(Vec<Binder>),
    /// A list of names, of the fields a branch binds.
    Names(Vec<Name>),
    /// The branches of a `match`.
    Branches(Vec<BranchData>),
    /// A run of steps of index unification.
    Steps(Vec<Step>),
    /// A binding.
    Let(LetData),
    /// A `match`.
    Match(MatchData),
    /// A local function or a loop.
    Fix(FixData),
    /// A decided hole.
    Decided(DecidedData),
    /// The evidence of a decided hole.
    Evidence(Evidence),
    /// A form of memory.
    Form(Form),
    /// A natural number.
    Nat(BigUint),
    /// The bytes of a string.
    Str(Vec<u8>),
    /// What stands at a place of [`Piece::outside`], where an op of the
    /// piece is asked: a decided hole known by its id.
    Outside(u32),
}

/// The tags [`Op::Term`] and [`Op::List`] are written with, which a reader
/// of an image reads with no op made around them.
const TERM: u8 = 0;
const LIST: u8 = 1;

lus_image::image_enum!(Op { 0 = Term(a0), 1 = List(a0), 2 = Telescope(a0), 3 = Names(a0), 4 = Branches(a0), 5 = Let(a0), 6 = Match(a0), 7 = Fix(a0), 8 = Decided(a0), 9 = Evidence(a0), 10 = Form(a0), 11 = Nat(a0), 12 = Str(a0), 13 = Outside(a0), 14 = Steps(a0) });

/// The nodes some roots reach, with their ids local.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Piece {
    /// The entries, each after what it refers to.
    pub ops: Vec<Op>,
    /// What the entries name outside the piece.
    pub outside: Vec<Outside>,
    /// Each place a node of the piece came from, as the writer gives it,
    /// once, in the order the nodes first name it.
    pub places: Vec<(u32, u32)>,
    /// For each op that is a node with a place, by the place of the op,
    /// the place of that place in [`Piece::places`]; a node with none came
    /// from no place the writer can name.
    pub placed: Vec<(u32, u32)>,
}

// The ops come last: a reader takes what the piece names outside and its
// places, then reads each op as it adds it (`PieceImage`).
lus_image::image_struct!(Piece {
    outside,
    places,
    placed,
    ops
});

/// A piece read from its image in place: what it names outside and its
/// places are read whole, its ops one at a time as they are added, so no
/// list of them is made.
pub struct PieceImage<'a> {
    /// As [`Piece::outside`].
    pub outside: Vec<Outside>,
    /// As [`Piece::places`].
    pub places: Vec<(u32, u32)>,
    /// As [`Piece::placed`].
    placed: Vec<(u32, u32)>,
    /// How many ops there are, and their bytes.
    count: usize,
    ops: lus_image::Reader<'a>,
}

impl<'a> PieceImage<'a> {
    /// The piece whose image is `bytes`, as [`Piece`] writes it; `None`
    /// when they do not start as one does.
    ///
    /// # Cost
    ///
    /// A read of what it names outside and of its places.
    pub fn read(bytes: &'a [u8]) -> Option<PieceImage<'a>> {
        let mut ops = lus_image::Reader::new(bytes);
        let outside = lus_image::Image::get(&mut ops).ok()?;
        let places = lus_image::Image::get(&mut ops).ok()?;
        let placed = lus_image::Image::get(&mut ops).ok()?;
        let count = ops.length().ok()?;
        Some(PieceImage {
            outside,
            places,
            placed,
            count,
            ops,
        })
    }
}

impl Piece {
    /// The hash of what the piece is apart from what it names outside: its
    /// ops, and for each thing outside its kind, or for a name its text, as
    /// `name_text` gives it. Two pieces of one shape that name other things
    /// outside are the same terms over those things. Places are not in it.
    ///
    /// `None` when the ops cannot be written, as a list past 2^32 - 1
    /// items: no two such pieces may share the hash of an empty one.
    ///
    /// # Cost
    ///
    /// A copy of the ops, one write of them as bytes and one BLAKE3 of them.
    pub fn shape(&self, name_text: &dyn Fn(Name) -> String) -> Option<lus_image::hash::Hash> {
        let mut ops = self.ops.clone();
        for op in &mut ops {
            map_declared(op, &mut |_| Origin::CHECKER);
        }
        let mut writer = lus_image::Writer::new();
        lus_image::Image::put(&ops, &mut writer);
        let bytes = writer.finish().ok()?;
        let mut hasher = lus_image::hash::Hasher::new("luminus cache 1 shape");
        hasher.sized(&bytes);
        hasher.u64(self.outside.len() as u64);
        for outside in &self.outside {
            match outside {
                Outside::Global(_) => hasher.u8(0),
                Outside::TypeCon(_) => hasher.u8(1),
                Outside::Ctor(_) => hasher.u8(2),
                Outside::Level(_) => hasher.u8(3),
                Outside::Name(name) => hasher.u8(4).text(&name_text(*name)),
                Outside::Decided(_) => hasher.u8(5),
            };
        }
        Some(hasher.finish_hash())
    }
}

/// The kind of an id inside an op, and of the op it refers to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Slot {
    Term,
    List,
    Telescope,
    Names,
    Branches,
    Steps,
    Let,
    Match,
    Fix,
    Decided,
    Evidence,
    Form,
    Nat,
    Str,
    Outside,
}

/// Gives each id of `op` to `f` with its kind and, for a list, its length,
/// and writes back what `f` gives. A global, a type former, a constructor,
/// a level and a name go to `f` as [`Slot::Outside`] with the kind in
/// `outside`, which `f` reads off the id it is given.
fn map_ids<F: FnMut(Slot, u32, u32, Option<Outside>) -> Result<u32, CoreError>>(
    op: &mut Op,
    f: &mut F,
) -> Result<(), CoreError> {
    match op {
        Op::Term(term) => map_term(term, f),
        Op::List(terms) => {
            for term in terms {
                *term = TermId::new(f(Slot::Term, term.index(), 0, None)?);
            }
            Ok(())
        }
        Op::Telescope(binders) => {
            for binder in binders {
                map_binder(binder, f)?;
            }
            Ok(())
        }
        Op::Names(names) => {
            for name in names {
                *name = Name(f(Slot::Outside, name.0, 0, Some(Outside::Name(*name)))?);
            }
            Ok(())
        }
        Op::Branches(branches) => {
            for branch in branches {
                if let Some(ctor) = &mut branch.ctor {
                    *ctor = CtorId::new(f(
                        Slot::Outside,
                        ctor.index(),
                        0,
                        Some(Outside::Ctor(*ctor)),
                    )?);
                }
                branch.names.start = f(Slot::Names, branch.names.start, branch.names.len, None)?;
                branch.trace.start = f(Slot::Steps, branch.trace.start, branch.trace.len, None)?;
                branch.hypotheses =
                    TelescopeId::new(f(Slot::Telescope, branch.hypotheses.index(), 0, None)?);
                branch.body = TermId::new(f(Slot::Term, branch.body.index(), 0, None)?);
            }
            Ok(())
        }
        Op::Steps(steps) => {
            for step in steps {
                if let Step::Omits(ctor) = step {
                    *ctor = CtorId::new(f(
                        Slot::Outside,
                        ctor.index(),
                        0,
                        Some(Outside::Ctor(*ctor)),
                    )?);
                }
            }
            Ok(())
        }
        Op::Let(data) => {
            data.name = Name(f(
                Slot::Outside,
                data.name.0,
                0,
                Some(Outside::Name(data.name)),
            )?);
            data.ty = TermId::new(f(Slot::Term, data.ty.index(), 0, None)?);
            data.value = TermId::new(f(Slot::Term, data.value.index(), 0, None)?);
            data.body = TermId::new(f(Slot::Term, data.body.index(), 0, None)?);
            Ok(())
        }
        Op::Match(data) => {
            data.scrutinee = TermId::new(f(Slot::Term, data.scrutinee.index(), 0, None)?);
            if let Some(ty) = &mut data.type_con {
                *ty = TypeConId::new(f(
                    Slot::Outside,
                    ty.index(),
                    0,
                    Some(Outside::TypeCon(*ty)),
                )?);
            }
            data.motive_name = Name(f(
                Slot::Outside,
                data.motive_name.0,
                0,
                Some(Outside::Name(data.motive_name)),
            )?);
            data.motive = TermId::new(f(Slot::Term, data.motive.index(), 0, None)?);
            data.branches.start = f(Slot::Branches, data.branches.start, data.branches.len, None)?;
            data.omitted.start = f(Slot::Steps, data.omitted.start, data.omitted.len, None)?;
            if let Some(default) = &mut data.default {
                *default = TermId::new(f(Slot::Term, default.index(), 0, None)?);
            }
            if let Some(place) = &mut data.place {
                *place = InPlace {
                    at: TermId::new(f(Slot::Term, place.at.index(), 0, None)?),
                    access: TermId::new(f(Slot::Term, place.access.index(), 0, None)?),
                };
            }
            if let Some(of) = &mut data.of {
                *of = TermId::new(f(Slot::Term, of.index(), 0, None)?);
            }
            if let Some(respects) = &mut data.respects {
                *respects = TermId::new(f(Slot::Term, respects.index(), 0, None)?);
            }
            Ok(())
        }
        Op::Fix(data) => {
            data.name = Name(f(
                Slot::Outside,
                data.name.0,
                0,
                Some(Outside::Name(data.name)),
            )?);
            data.telescope = TelescopeId::new(f(Slot::Telescope, data.telescope.index(), 0, None)?);
            data.result = TermId::new(f(Slot::Term, data.result.index(), 0, None)?);
            data.body = TermId::new(f(Slot::Term, data.body.index(), 0, None)?);
            Ok(())
        }
        Op::Decided(data) => {
            data.goal = TermId::new(f(Slot::Term, data.goal.index(), 0, None)?);
            data.hypotheses.start =
                f(Slot::List, data.hypotheses.start, data.hypotheses.len, None)?;
            if let Some(certificate) = &mut data.certificate {
                *certificate = CertificateId::new(f(Slot::Evidence, certificate.index(), 0, None)?);
            }
            Ok(())
        }
        Op::Evidence(evidence) => map_evidence(evidence, f),
        Op::Form(form) => map_form(form, f),
        Op::Nat(_) | Op::Str(_) | Op::Outside(_) => Ok(()),
    }
}

fn map_term<F: FnMut(Slot, u32, u32, Option<Outside>) -> Result<u32, CoreError>>(
    term: &mut Term,
    f: &mut F,
) -> Result<(), CoreError> {
    let t = |id: &mut TermId, f: &mut F| -> Result<(), CoreError> {
        *id = TermId::new(f(Slot::Term, id.index(), 0, None)?);
        Ok(())
    };
    match term {
        Term::Var(_) | Term::Integer(..) => {}
        Term::Global(id, levels) => {
            *id = GlobalId::new(f(Slot::Outside, id.index(), 0, Some(Outside::Global(*id)))?);
            // A mention at its own levels writes no instance, and no list.
            levels.start = match levels.is_empty() {
                false => f(Slot::List, levels.start, levels.len, None)?,
                // Where the store keeps an empty list says nothing of it.
                true => 0,
            };
        }
        Term::TypeCon(id, levels) => {
            *id = TypeConId::new(f(
                Slot::Outside,
                id.index(),
                0,
                Some(Outside::TypeCon(*id)),
            )?);
            levels.start = match levels.is_empty() {
                false => f(Slot::List, levels.start, levels.len, None)?,
                // Where the store keeps an empty list says nothing of it.
                true => 0,
            };
        }
        Term::Ctor(id, levels) => {
            *id = CtorId::new(f(Slot::Outside, id.index(), 0, Some(Outside::Ctor(*id)))?);
            levels.start = match levels.is_empty() {
                false => f(Slot::List, levels.start, levels.len, None)?,
                // Where the store keeps an empty list says nothing of it.
                true => 0,
            };
        }
        Term::Meta(_) | Term::MetaIn(..) => return Err(CoreError::Malformed),
        Term::Sort(level, _) => {
            *level = LevelId::new(f(
                Slot::Outside,
                level.index(),
                0,
                Some(Outside::Level(*level)),
            )?)
        }
        Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
            *telescope = TelescopeId::new(f(Slot::Telescope, telescope.index(), 0, None)?);
            t(body, f)?;
        }
        Term::App(head, args) => {
            t(head, f)?;
            args.start = f(Slot::List, args.start, args.len, None)?;
        }
        Term::Let(id) => *id = LetId::new(f(Slot::Let, id.index(), 0, None)?),
        Term::TupleTy(telescope, _) => {
            *telescope = TelescopeId::new(f(Slot::Telescope, telescope.index(), 0, None)?);
        }
        Term::Tuple(ty, fields) => {
            t(ty, f)?;
            fields.start = f(Slot::List, fields.start, fields.len, None)?;
        }
        Term::Proj(base, _, name) => {
            t(base, f)?;
            *name = Name(f(Slot::Outside, name.0, 0, Some(Outside::Name(*name)))?);
        }
        Term::Match(id) => *id = MatchId::new(f(Slot::Match, id.index(), 0, None)?),
        Term::Fix(id) => *id = FixId::new(f(Slot::Fix, id.index(), 0, None)?),
        Term::Nat(id) => *id = NatId::new(f(Slot::Nat, id.index(), 0, None)?),
        Term::Str(id) => *id = StrId::new(f(Slot::Str, id.index(), 0, None)?),
        Term::Decided(id) => *id = DecidedId::new(f(Slot::Decided, id.index(), 0, None)?),
        Term::Array(a, b) | Term::Const(a, b) => {
            t(a, f)?;
            t(b, f)?;
        }
        Term::Cast(parts) | Term::Ap(parts) => {
            parts.start = f(Slot::List, parts.start, parts.len, None)?;
        }
        Term::List(elem, items) => {
            t(elem, f)?;
            items.start = f(Slot::List, items.start, items.len, None)?;
        }
        Term::Repeat(a, b, c) => {
            t(a, f)?;
            t(b, f)?;
            t(c, f)?;
        }
        Term::Form(id) => *id = FormId::new(f(Slot::Form, id.index(), 0, None)?),
    }
    Ok(())
}

fn map_binder<F: FnMut(Slot, u32, u32, Option<Outside>) -> Result<u32, CoreError>>(
    binder: &mut Binder,
    f: &mut F,
) -> Result<(), CoreError> {
    binder.name = Name(f(
        Slot::Outside,
        binder.name.0,
        0,
        Some(Outside::Name(binder.name)),
    )?);
    binder.ty = TermId::new(f(Slot::Term, binder.ty.index(), 0, None)?);
    if let crate::term::Default::Given(default) = &mut binder.default {
        *default = TermId::new(f(Slot::Term, default.index(), 0, None)?);
    }
    Ok(())
}

/// Gives the place each binder of `op` is declared at to `f`, and writes
/// back what `f` gives. These are the only origins an op holds: a node's
/// own origin is kept beside the ops, in [`Piece::placed`]. In a piece, a
/// binder's place is one past the place of its place in [`Piece::places`],
/// and the checker's origin where the writer could name none.
fn map_declared(op: &mut Op, f: &mut impl FnMut(Origin) -> Origin) {
    if let Op::Telescope(binders) = op {
        for binder in binders {
            binder.declared = f(binder.declared);
        }
    }
}

/// The origin here of a binder's place in a piece, as [`map_declared`]
/// writes it: that of its place in `origins`, else the checker's.
fn declared_origin(declared: Origin, origins: &[Origin]) -> Origin {
    match declared.0.checked_sub(1) {
        Some(place) => origins
            .get(place as usize)
            .copied()
            .unwrap_or(Origin::CHECKER),
        None => Origin::CHECKER,
    }
}

fn map_evidence<F: FnMut(Slot, u32, u32, Option<Outside>) -> Result<u32, CoreError>>(
    evidence: &mut Evidence,
    f: &mut F,
) -> Result<(), CoreError> {
    evidence.map_terms(&mut |term| Ok(TermId::new(f(Slot::Term, term.index(), 0, None)?)))
}

fn map_form<F: FnMut(Slot, u32, u32, Option<Outside>) -> Result<u32, CoreError>>(
    form: &mut Form,
    f: &mut F,
) -> Result<(), CoreError> {
    let t = |id: &mut TermId, f: &mut F| -> Result<(), CoreError> {
        *id = TermId::new(f(Slot::Term, id.index(), 0, None)?);
        Ok(())
    };
    match form {
        Form::Cell(a) | Form::Frame(a) | Form::Cut(a) => t(a, f)?,
        Form::End(a, b)
        | Form::View(a, b)
        | Form::ValueRef(a, b)
        | Form::ValueFrozen(a, b)
        | Form::Sized(a, b) => {
            t(a, f)?;
            t(b, f)?;
        }
        Form::Field(a, _, name) => {
            t(a, f)?;
            *name = Name(f(Slot::Outside, name.0, 0, Some(Outside::Name(*name)))?);
        }
        Form::Arm(a, ctor, _) => {
            t(a, f)?;
            *ctor = CtorId::new(f(
                Slot::Outside,
                ctor.index(),
                0,
                Some(Outside::Ctor(*ctor)),
            )?);
        }
        Form::Outer(a, b, c) => {
            t(a, f)?;
            t(b, f)?;
            t(c, f)?;
        }
        Form::Begin(a, b, ctor) => {
            t(a, f)?;
            t(b, f)?;
            *ctor = CtorId::new(f(
                Slot::Outside,
                ctor.index(),
                0,
                Some(Outside::Ctor(*ctor)),
            )?);
        }
        Form::Mend(a, rest) | Form::Empty(a, rest) | Form::At(a, rest) => {
            t(a, f)?;
            rest.start = f(Slot::List, rest.start, rest.len, None)?;
        }
        Form::Bytes(id) | Form::Frozen(id) => *id = StrId::new(f(Slot::Str, id.index(), 0, None)?),
        Form::ConstantRef(id) | Form::ConstantFrozen(id) => {
            *id = GlobalId::new(f(Slot::Outside, id.index(), 0, Some(Outside::Global(*id)))?);
        }
    }
    Ok(())
}

/// The kind and length of `op`, as a slot that refers to it names them: an
/// op of a piece read back is taken only where its slot is of its kind and
/// length.
fn kind_of(op: &Op) -> (Slot, u32) {
    let len = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
    match op {
        Op::Term(_) => (Slot::Term, 0),
        Op::List(terms) => (Slot::List, len(terms.len())),
        Op::Telescope(_) => (Slot::Telescope, 0),
        Op::Names(names) => (Slot::Names, len(names.len())),
        Op::Branches(branches) => (Slot::Branches, len(branches.len())),
        Op::Steps(steps) => (Slot::Steps, len(steps.len())),
        Op::Let(_) => (Slot::Let, 0),
        Op::Match(_) => (Slot::Match, 0),
        Op::Fix(_) => (Slot::Fix, 0),
        // A decided hole known by its id stands where a decided hole does.
        Op::Decided(_) | Op::Outside(_) => (Slot::Decided, 0),
        Op::Evidence(_) => (Slot::Evidence, 0),
        Op::Form(_) => (Slot::Form, 0),
        Op::Nat(_) => (Slot::Nat, 0),
        Op::Str(_) => (Slot::Str, 0),
    }
}

/// What a piece being read back has given so far, to read the ids of its
/// next op through.
struct Seen<'a> {
    /// What each op read was added as.
    made: &'a [u32],
    /// The kind and length of each of those ops.
    kinds: &'a [(Slot, u32)],
    /// What the piece names outside itself.
    named: &'a [Outside],
    /// What stands here for each of those.
    outside: &'a [u32],
}

impl Seen<'_> {
    /// What stands here for the id `at` of kind `slot` and length `len`: an
    /// op read before, of that kind and length, or a thing outside of the
    /// kind of `hint`. An id of another kind is [`CoreError::Malformed`]: a
    /// term would be read as a list, a constructor as a global. An id past
    /// what was read is [`CoreError::BadId`].
    ///
    /// # Cost
    ///
    /// Constant.
    fn id(&self, slot: Slot, at: u32, len: u32, hint: Option<Outside>) -> Result<u32, CoreError> {
        let at = at as usize;
        if slot == Slot::Outside {
            let kind = hint.map(outside_kind).ok_or(CoreError::Malformed)?;
            let found = self.named.get(at).ok_or(CoreError::BadId)?;
            if outside_kind(*found) != kind {
                return Err(CoreError::Malformed);
            }
            return self.outside.get(at).copied().ok_or(CoreError::BadId);
        }
        let kind = self.kinds.get(at).ok_or(CoreError::BadId)?;
        if *kind != (slot, len) {
            return Err(CoreError::Malformed);
        }
        self.made.get(at).copied().ok_or(CoreError::BadId)
    }
}

/// The kind of a thing outside a piece, as a hash counts it.
fn outside_kind(outside: Outside) -> u8 {
    match outside {
        Outside::Global(_) => 0,
        Outside::TypeCon(_) => 1,
        Outside::Ctor(_) => 2,
        Outside::Level(_) => 3,
        Outside::Name(_) => 4,
        Outside::Decided(_) => 5,
    }
}

/// Hashes of nodes, each with the node it was made of, which several
/// exports for hashes share (`Export::hashes_only`).
pub type NodeHashes = IdMap<u32, (Term, Hash)>;

/// Writes the nodes some roots of a store reach into a [`Piece`].
pub struct Export<'a> {
    store: &'a TermStore,
    piece: Piece,
    hashes: Vec<Hash>,
    name_text: &'a dyn Fn(Name) -> String,
    identified: &'a dyn Fn(DecidedId) -> bool,
    place: Option<&'a dyn Fn(Origin) -> Option<(u32, u32)>>,
    /// What each thing outside the piece but a name counts by in a hash,
    /// when the writer knows it: its identity (`crate::identity`). A thing
    /// it gives none for marks the hashes as not identities.
    identify: Option<&'a dyn Fn(Outside) -> Option<Hash>>,
    /// Whether `identify` gave nothing for a thing the piece names.
    unidentified: bool,
    /// Whether a decided hole is written with what its decision found: its
    /// hypotheses and its evidence.
    decisions: bool,
    /// Whether the ops are kept in the piece; an export for its hashes alone
    /// keeps none.
    keep_ops: bool,
    /// Hashes of nodes another export of the same identities made, by node,
    /// with the node they were made of: a node found there is not walked
    /// again (`crate::identity`).
    memo: Option<&'a std::cell::RefCell<NodeHashes>>,
    /// Whether a thing outside the piece counts by something of this export
    /// alone, as a place in a block: a node that holds one is not shared.
    local: Option<&'a dyn Fn(Outside) -> bool>,
    /// For each place, whether its hash holds something local.
    locals: Vec<bool>,
    /// For each hash of `children`, whether it holds something local.
    children_local: Vec<bool>,
    /// Whether each op gets its hash, and the hashes of the children of the
    /// ops being made, innermost last.
    hashed: bool,
    children: Vec<Hash>,
    /// The bytes of the last op hashed, kept for the next.
    scratch: Vec<u8>,
    /// The place of each place in [`Piece::places`].
    place_at: std::collections::BTreeMap<(u32, u32), u32>,
    outside_at: std::collections::BTreeMap<Outside, u32>,
    /// For each thing outside the piece, its place among those of its
    /// kind.
    of_kind: Vec<u32>,
    /// How many things of each kind the piece names outside so far.
    kinds: [u32; 6],
    terms: IdMap<u32, u32>,
    lists: std::collections::BTreeMap<(u32, u32), u32>,
    telescopes: IdMap<u32, u32>,
    names: std::collections::BTreeMap<(u32, u32), u32>,
    branches: std::collections::BTreeMap<(u32, u32), u32>,
    steps: std::collections::BTreeMap<(u32, u32), u32>,
    lets: IdMap<u32, u32>,
    matches: IdMap<u32, u32>,
    fixes: IdMap<u32, u32>,
    decided: IdMap<u32, u32>,
    evidence: IdMap<u32, u32>,
    forms: IdMap<u32, u32>,
    nats: IdMap<u32, u32>,
    strs: IdMap<u32, u32>,
    depth: u32,
}

impl<'a> Export<'a> {
    /// An export of nothing yet from `store`. `name_text` gives the text of
    /// a name, and `identified` the decided holes a table of the run holds
    /// by their id, which the piece names outside itself.
    ///
    /// Each op gets a hash of what it is and of the hashes of what it holds,
    /// where a thing outside the piece counts by its kind and its place
    /// among those of its kind in [`Piece::outside`], and a name by its
    /// text: the hash of a term is its
    /// shape, the same in any run and with any sharing of its nodes, and
    /// with the things it names outside in the order it first names them.
    ///
    /// # Cost
    ///
    /// Constant: empty tables.
    pub fn new(
        store: &'a TermStore,
        name_text: &'a dyn Fn(Name) -> String,
        identified: &'a dyn Fn(DecidedId) -> bool,
    ) -> Export<'a> {
        Export {
            store,
            piece: Piece::default(),
            hashes: Vec::new(),
            name_text,
            identified,
            place: None,
            identify: None,
            unidentified: false,
            decisions: true,
            keep_ops: true,
            memo: None,
            local: None,
            locals: Vec::new(),
            children_local: Vec::new(),
            hashed: true,
            children: Vec::new(),
            scratch: Vec::new(),
            place_at: Default::default(),
            outside_at: Default::default(),
            of_kind: Vec::new(),
            kinds: [0; 6],
            terms: IdMap::default(),
            lists: Default::default(),
            telescopes: IdMap::default(),
            names: Default::default(),
            branches: Default::default(),
            steps: Default::default(),
            lets: IdMap::default(),
            matches: IdMap::default(),
            fixes: IdMap::default(),
            decided: IdMap::default(),
            evidence: IdMap::default(),
            forms: IdMap::default(),
            nats: IdMap::default(),
            strs: IdMap::default(),
            depth: 0,
        }
    }

    /// Writes, for each node, where it came from as `place` gives it from
    /// the node's origin.
    pub fn with_places(mut self, place: &'a dyn Fn(Origin) -> Option<(u32, u32)>) -> Export<'a> {
        self.place = Some(place);
        self
    }

    /// Counts each thing outside the piece but a name, in the hash of what
    /// holds it, by what `identify` gives for it, in place of its kind and
    /// its place: the hash of a term is then its identity, the same in any
    /// run where what it names has the same identities
    /// (`crate::identity`).
    pub fn with_identities(mut self, identify: &'a dyn Fn(Outside) -> Option<Hash>) -> Export<'a> {
        self.identify = Some(identify);
        self
    }

    /// Writes each decided hole as its goal alone, with no hypotheses and
    /// no evidence: what a decision attaches later, which no reader of the
    /// hole's type or body depends on (`crate::identity`).
    pub fn without_decisions(mut self) -> Export<'a> {
        self.decisions = false;
        self
    }

    /// An export for its hashes alone, which keeps no op: its piece holds
    /// what it names outside and nothing else. With `memo`, a node another
    /// such export hashed with no local thing in it is taken from there and
    /// not walked, and each node this one hashes with none goes there;
    /// `local` says which things outside count by this export alone.
    ///
    /// # Cost
    ///
    /// Constant time: it sets three fields.
    pub fn hashes_only(
        mut self,
        memo: &'a std::cell::RefCell<NodeHashes>,
        local: &'a dyn Fn(Outside) -> bool,
    ) -> Export<'a> {
        self.keep_ops = false;
        self.memo = Some(memo);
        self.local = Some(local);
        self
    }

    /// Whether some thing outside the piece got no identity, so that the
    /// hashes given are not identities.
    pub fn unidentified(&self) -> bool {
        self.unidentified
    }

    /// The piece written so far.
    pub fn finish(self) -> Piece {
        self.piece
    }

    /// Each `Let` of the store the piece holds, with the place of its op,
    /// in the order of the store.
    ///
    /// # Cost
    ///
    /// A sort of the bindings the piece holds.
    pub fn let_places(&self) -> Vec<(LetId, u32)> {
        let mut found: Vec<(LetId, u32)> = self
            .lets
            .iter()
            .map(|(at, op)| (LetId::new(*at), *op))
            .collect();
        found.sort_unstable();
        found
    }

    /// Each local function and loop of the store the piece holds, with the
    /// place of its op, in the order of the store.
    ///
    /// # Cost
    ///
    /// A sort of the local functions and loops the piece holds.
    pub fn fix_places(&self) -> Vec<(FixId, u32)> {
        let mut found: Vec<(FixId, u32)> = self
            .fixes
            .iter()
            .map(|(at, op)| (FixId::new(*at), *op))
            .collect();
        found.sort_unstable();
        found
    }

    /// An export whose ops get no hash, for a piece written to be read
    /// back and never compared: [`Export::hash_of`] gives none.
    pub fn without_hashes(mut self) -> Export<'a> {
        self.hashed = false;
        self
    }

    /// The hash of the op at `at`: its shape. `None` for a place this
    /// export did not give, and from an export without hashes.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn hash_of(&self, at: u32) -> Option<Hash> {
        self.hashes.get(at as usize).copied()
    }

    /// What the piece names outside itself so far, in the order it first
    /// named each.
    pub fn outside_list(&self) -> &[Outside] {
        &self.piece.outside
    }

    /// The hash a thing outside the piece counts by in the hash of what
    /// holds it: its kind and its place among those of its kind, or the
    /// text of a name. Two names of one text may be two things outside, so
    /// a name moves no place of another kind.
    fn outside_child(&mut self, at: u32) -> Hash {
        let mut hasher = ContentHasher::new("luminus cache 1 outside");
        match self.piece.outside.get(at as usize) {
            Some(Outside::Name(name)) => {
                hasher.u8(4).text(&(self.name_text)(*name));
            }
            Some(outside) if self.identify.is_some() => {
                let found = self.identify.and_then(|identify| identify(*outside));
                match found {
                    Some(identity) => {
                        hasher.u8(outside_kind(*outside)).hash(&identity);
                    }
                    None => {
                        self.unidentified = true;
                        hasher.u8(255);
                    }
                }
            }
            Some(outside) => {
                let place = self.of_kind.get(at as usize).copied().unwrap_or(u32::MAX);
                hasher.u8(outside_kind(*outside)).u32(place);
            }
            None => {
                hasher.u8(255);
            }
        }
        hasher.finish_hash()
    }

    /// Writes `term` and what it reaches, and gives its place.
    ///
    /// # Cost
    ///
    /// Each node it reaches that is not written yet is written once.
    pub fn term(&mut self, term: TermId) -> Result<u32, CoreError> {
        self.slot(Slot::Term, term.index(), 0, None)
    }

    /// Writes a list of terms, and gives its place.
    pub fn list(&mut self, list: Range<TermId>) -> Result<u32, CoreError> {
        self.slot(Slot::List, list.start, list.len, None)
    }

    /// Writes a telescope, and gives its place.
    pub fn telescope(&mut self, telescope: TelescopeId) -> Result<u32, CoreError> {
        self.slot(Slot::Telescope, telescope.index(), 0, None)
    }

    /// The place of a thing outside the piece.
    ///
    /// # Cost
    ///
    /// One lookup in an ordered map, and a push the first time.
    pub fn outside(&mut self, outside: Outside) -> u32 {
        if let Some(&at) = self.outside_at.get(&outside) {
            return at;
        }
        let at = crate::count(self.piece.outside.len());
        self.piece.outside.push(outside);
        self.outside_at.insert(outside, at);
        let kind = usize::from(outside_kind(outside));
        self.of_kind.push(self.kinds[kind]);
        self.kinds[kind] += 1;
        at
    }

    /// Pushes `op`, with its hash when ops get one: the bytes of its image
    /// with its ids set to zero, as [`Piece::shape`] writes it, and the
    /// hashes of its children, those from `start` in [`Export::children`].
    /// An op whose image cannot be written is [`CoreError::Malformed`].
    fn push(&mut self, op: Op, start: usize) -> Result<u32, CoreError> {
        let at = match self.keep_ops {
            true => crate::count(self.piece.ops.len()),
            false => crate::count(self.hashes.len()),
        };
        let local = self
            .children_local
            .get(start..)
            .is_some_and(|found| found.contains(&true));
        self.children_local.truncate(start);
        self.locals.push(local);
        if self.hashed {
            let mut skeleton = op.clone();
            map_ids(&mut skeleton, &mut |_, _, _, _| Ok(0))?;
            map_declared(&mut skeleton, &mut |_| Origin::CHECKER);
            let mut writer = lus_image::Writer::with_buffer(std::mem::take(&mut self.scratch));
            lus_image::Image::put(&skeleton, &mut writer);
            let bytes = writer.finish().map_err(|_| CoreError::Malformed)?;
            let mut hasher = ContentHasher::new("luminus cache 1 op");
            hasher.sized(&bytes);
            self.scratch = bytes;
            let children = self.children.get(start..).unwrap_or(&[]);
            hasher.u64(children.len() as u64);
            for child in children {
                hasher.hash(child);
            }
            self.hashes.push(hasher.finish_hash());
            self.children.truncate(start);
        }
        if self.keep_ops {
            self.piece.ops.push(op);
        }
        Ok(at)
    }

    /// Whether the thing outside at `place` counts by this export alone.
    fn outside_local(&self, place: u32) -> bool {
        match (self.local, self.piece.outside.get(place as usize)) {
            (Some(local), Some(outside)) => local(*outside),
            _ => false,
        }
    }

    /// The place of `found` in [`Piece::places`], pushed the first time.
    fn place_index(&mut self, found: (u32, u32)) -> u32 {
        let next = crate::count(self.piece.places.len());
        let index = *self.place_at.entry(found).or_insert(next);
        if index == next {
            self.piece.places.push(found);
        }
        index
    }

    fn slot(
        &mut self,
        slot: Slot,
        id: u32,
        len: u32,
        outside: Option<Outside>,
    ) -> Result<u32, CoreError> {
        let memo = match slot {
            Slot::Term => self.terms.get(&id).copied(),
            Slot::List => self.lists.get(&(id, len)).copied(),
            Slot::Telescope => self.telescopes.get(&id).copied(),
            Slot::Names => self.names.get(&(id, len)).copied(),
            Slot::Branches => self.branches.get(&(id, len)).copied(),
            Slot::Steps => self.steps.get(&(id, len)).copied(),
            Slot::Let => self.lets.get(&id).copied(),
            Slot::Match => self.matches.get(&id).copied(),
            Slot::Fix => self.fixes.get(&id).copied(),
            Slot::Decided => self.decided.get(&id).copied(),
            Slot::Evidence => self.evidence.get(&id).copied(),
            Slot::Form => self.forms.get(&id).copied(),
            Slot::Nat => self.nats.get(&id).copied(),
            Slot::Str => self.strs.get(&id).copied(),
            Slot::Outside => {
                let outside = outside.ok_or(CoreError::Malformed)?;
                return Ok(self.outside(outside));
            }
        };
        if let Some(at) = memo {
            return Ok(at);
        }
        if slot == Slot::Term
            && let Some(memo) = self.memo
            && let Some(term) = self.store.term(TermId::new(id))
            && let Some(&(was, hash)) = memo.borrow().get(&id)
            && was == term
        {
            let at = crate::count(self.hashes.len());
            self.hashes.push(hash);
            self.locals.push(false);
            self.terms.insert(id, at);
            return Ok(at);
        }
        if self.depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        if slot == Slot::Decided && (self.identified)(DecidedId::new(id)) {
            let outside = Outside::Decided(DecidedId::new(id));
            let place = self.outside(outside);
            let start = self.children.len();
            if self.hashed {
                let child = self.outside_child(place);
                self.children.push(child);
                let local = self.outside_local(place);
                self.children_local.push(local);
            }
            let at = self.push(Op::Outside(place), start)?;
            self.decided.insert(id, at);
            return Ok(at);
        }
        let store = self.store;
        let mut op = match slot {
            Slot::Term => Op::Term(store.term(TermId::new(id)).ok_or(CoreError::BadId)?),
            Slot::List => Op::List(store.terms(Range::new(id, len)).to_vec()),
            Slot::Telescope => Op::Telescope(
                store
                    .telescope(TelescopeId::new(id))
                    .ok_or(CoreError::BadId)?
                    .to_vec(),
            ),
            Slot::Names => Op::Names(store.names(Range::new(id, len)).to_vec()),
            Slot::Branches => Op::Branches(store.branches(Range::new(id, len)).to_vec()),
            Slot::Steps => Op::Steps(store.steps(Range::new(id, len)).to_vec()),
            Slot::Let => Op::Let(store.let_data(LetId::new(id)).ok_or(CoreError::BadId)?),
            Slot::Match => Op::Match(store.match_data(MatchId::new(id)).ok_or(CoreError::BadId)?),
            Slot::Fix => Op::Fix(store.fix_data(FixId::new(id)).ok_or(CoreError::BadId)?),
            Slot::Decided => {
                let mut data = store.decided(DecidedId::new(id)).ok_or(CoreError::BadId)?;
                if !self.decisions {
                    data.hypotheses = Range::empty();
                    data.certificate = None;
                }
                Op::Decided(data)
            }
            Slot::Evidence => Op::Evidence(
                store
                    .evidence(CertificateId::new(id))
                    .ok_or(CoreError::BadId)?
                    .clone(),
            ),
            Slot::Form => Op::Form(store.form(FormId::new(id)).ok_or(CoreError::BadId)?),
            Slot::Nat => Op::Nat(store.nat(NatId::new(id)).ok_or(CoreError::BadId)?.clone()),
            Slot::Str => Op::Str(
                store
                    .str_bytes(StrId::new(id))
                    .ok_or(CoreError::BadId)?
                    .to_vec(),
            ),
            Slot::Outside => return Err(CoreError::Malformed),
        };
        self.depth += 1;
        let start = self.children.len();
        let mapped = map_ids(&mut op, &mut |slot, id, len, outside| {
            let at = self.slot(slot, id, len, outside)?;
            if self.hashed {
                let (child, local) = match slot {
                    Slot::Outside => (self.outside_child(at), self.outside_local(at)),
                    _ => (
                        self.hash_of(at).ok_or(CoreError::BadId)?,
                        self.locals.get(at as usize).copied().unwrap_or(true),
                    ),
                };
                self.children.push(child);
                self.children_local.push(local);
            }
            Ok(at)
        });
        self.depth -= 1;
        if mapped.is_err() {
            self.children.truncate(start);
            self.children_local.truncate(start);
        }
        mapped?;
        let place = self.place;
        map_declared(
            &mut op,
            &mut |origin| match place.and_then(|place| place(origin)) {
                Some(found) => Origin(self.place_index(found) + 1),
                None => Origin::CHECKER,
            },
        );
        let at = self.push(op, start)?;
        if slot == Slot::Term
            && let Some(memo) = self.memo
            && !self.locals.get(at as usize).copied().unwrap_or(true)
            && let (Some(term), Some(hash)) = (self.store.term(TermId::new(id)), self.hash_of(at))
        {
            memo.borrow_mut().insert(id, (term, hash));
        }
        if slot == Slot::Term
            && let Some(place) = self.place
            && let Some(origin) = store.origin(TermId::new(id))
            && let Some(found) = place(origin)
        {
            let index = self.place_index(found);
            self.piece.placed.push((at, index));
        }
        let memo = match slot {
            Slot::Term => &mut self.terms,
            Slot::Telescope => &mut self.telescopes,
            Slot::Let => &mut self.lets,
            Slot::Match => &mut self.matches,
            Slot::Fix => &mut self.fixes,
            Slot::Decided => &mut self.decided,
            Slot::Evidence => &mut self.evidence,
            Slot::Form => &mut self.forms,
            Slot::Nat => &mut self.nats,
            Slot::Str => &mut self.strs,
            Slot::List => {
                self.lists.insert((id, len), at);
                return Ok(at);
            }
            Slot::Names => {
                self.names.insert((id, len), at);
                return Ok(at);
            }
            Slot::Branches => {
                self.branches.insert((id, len), at);
                return Ok(at);
            }
            Slot::Steps => {
                self.steps.insert((id, len), at);
                return Ok(at);
            }
            Slot::Outside => return Err(CoreError::Malformed),
        };
        memo.insert(id, at);
        Ok(at)
    }
}

/// The origin of the op at `at`: that of its place in `origins`, the
/// origin of each place of the piece by its place, when the next op placed
/// is this one; else the checker's.
fn place_origin(
    placed: &mut std::iter::Peekable<std::slice::Iter<'_, (u32, u32)>>,
    at: usize,
    origins: &[Origin],
) -> Origin {
    match placed.peek() {
        Some(&&(op, place)) if op == crate::count(at) => {
            placed.next();
            origins
                .get(place as usize)
                .copied()
                .unwrap_or(Origin::CHECKER)
        }
        _ => Origin::CHECKER,
    }
}

/// What reading a piece back made: for each op, the index of what stands
/// for it in the store, a term, the start of a list, a telescope and so on.
pub struct Imported {
    /// By the place of the op.
    pub made: Vec<u32>,
}

impl Imported {
    /// The term the op at `at` was read back as.
    pub fn term(&self, at: u32) -> TermId {
        TermId::new(self.made.get(at as usize).copied().unwrap_or(0))
    }

    /// The telescope the op at `at` was read back as.
    pub fn telescope(&self, at: u32) -> TelescopeId {
        TelescopeId::new(self.made.get(at as usize).copied().unwrap_or(0))
    }

    /// The list the op at `at` was read back as, of `len` terms.
    pub fn list(&self, at: u32, len: u32) -> Range<TermId> {
        Range::new(self.made.get(at as usize).copied().unwrap_or(0), len)
    }
}

impl TermStore {
    /// Adds the ops of `piece`, in order, each with its ids read through
    /// what came before it and through `outside`, which gives, for each
    /// place of [`Piece::outside`], the index of what stands for it here.
    ///
    /// # Cost
    ///
    /// One add for each op, each linear in its fields.
    pub fn import(&mut self, piece: &Piece, outside: &[u32]) -> Result<Imported, CoreError> {
        self.import_placed(piece, outside, &[])
    }

    /// The same, with each node that came from a place given the origin of
    /// that place in `origins`, by the place of the place in
    /// [`Piece::places`]; a place past its end gives the checker's origin.
    ///
    /// # Cost
    ///
    /// The same as [`TermStore::import`].
    pub fn import_placed(
        &mut self,
        piece: &Piece,
        outside: &[u32],
        origins: &[Origin],
    ) -> Result<Imported, CoreError> {
        self.import_ops(
            piece.ops.iter().cloned(),
            piece.ops.len(),
            &piece.placed,
            &piece.outside,
            outside,
            origins,
        )
    }

    /// The same, of a piece read from its image: each op is read as it is
    /// added. Bytes that do not read as the ops the image counts are
    /// [`CoreError::Malformed`], as is an id of an op of another kind than
    /// its slot's, and what was added before stays in the store, as it does
    /// for an op that names an id not before it. The image may come from
    /// another machine or a damaged file: it is checked as it is read.
    ///
    /// # Cost
    ///
    /// The same as [`TermStore::import_placed`], with each op read from the
    /// bytes in place of a copy.
    pub fn import_image(
        &mut self,
        piece: PieceImage<'_>,
        outside: &[u32],
        origins: &[Origin],
    ) -> Result<Imported, CoreError> {
        let PieceImage {
            outside: named,
            placed,
            count,
            mut ops,
            ..
        } = piece;
        let mut placed = placed.iter().peekable();
        let mut made: Vec<u32> = Vec::with_capacity(count);
        let mut kinds: Vec<(Slot, u32)> = Vec::with_capacity(count);
        // The terms of a list are read in one pass over their bytes, into
        // a list kept from one to the next.
        let mut terms: Vec<TermId> = Vec::new();
        for at in 0..count {
            let from = place_origin(&mut placed, at, origins);
            let tag = ops.peek();
            let (index, kind) = if tag == Some(TERM) {
                // A node, the most of what a piece holds: read and added
                // with no op made around it.
                ops.u8().map_err(|_| CoreError::Malformed)?;
                let mut term =
                    <Term as lus_image::Image>::get(&mut ops).map_err(|_| CoreError::Malformed)?;
                let seen = Seen {
                    made: &made,
                    kinds: &kinds,
                    named: &named,
                    outside,
                };
                map_term(&mut term, &mut |slot, at, len, hint| {
                    seen.id(slot, at, len, hint)
                })?;
                (self.add(term, from).index(), (Slot::Term, 0))
            } else if tag == Some(LIST) {
                ops.u8().map_err(|_| CoreError::Malformed)?;
                let len = ops.length().map_err(|_| CoreError::Malformed)?;
                // Each item is read as a `TermId` reads, with no list of
                // them made first.
                terms.clear();
                let seen = Seen {
                    made: &made,
                    kinds: &kinds,
                    named: &named,
                    outside,
                };
                for _ in 0..len {
                    let id = <TermId as lus_image::Image>::get(&mut ops)
                        .map_err(|_| CoreError::Malformed)?;
                    let index = seen.id(Slot::Term, id.index(), 0, None)?;
                    terms.push(TermId::new(index));
                }
                let len = u32::try_from(len).map_err(|_| CoreError::Malformed)?;
                (self.add_terms(&terms).start, (Slot::List, len))
            } else {
                let op =
                    <Op as lus_image::Image>::get(&mut ops).map_err(|_| CoreError::Malformed)?;
                let kind = kind_of(&op);
                let seen = Seen {
                    made: &made,
                    kinds: &kinds,
                    named: &named,
                    outside,
                };
                (self.import_op(op, from, origins, &seen)?, kind)
            };
            made.push(index);
            kinds.push(kind);
        }
        if ops.left() != 0 {
            return Err(CoreError::Malformed);
        }
        Ok(Imported { made })
    }

    fn import_ops(
        &mut self,
        ops: impl Iterator<Item = Op>,
        count: usize,
        placed: &[(u32, u32)],
        named: &[Outside],
        outside: &[u32],
        origins: &[Origin],
    ) -> Result<Imported, CoreError> {
        let mut placed = placed.iter().peekable();
        let mut made: Vec<u32> = Vec::with_capacity(count);
        let mut kinds: Vec<(Slot, u32)> = Vec::with_capacity(count);
        for (at, op) in ops.enumerate() {
            let from = place_origin(&mut placed, at, origins);
            let kind = kind_of(&op);
            let seen = Seen {
                made: &made,
                kinds: &kinds,
                named,
                outside,
            };
            let index = self.import_op(op, from, origins, &seen)?;
            made.push(index);
            kinds.push(kind);
        }
        Ok(Imported { made })
    }

    /// Adds one op, its ids read through what the ops before it gave and
    /// its binders' places through `origins`: the index of what stands for
    /// it.
    fn import_op(
        &mut self,
        mut op: Op,
        from: Origin,
        origins: &[Origin],
        seen: &Seen<'_>,
    ) -> Result<u32, CoreError> {
        map_ids(&mut op, &mut |slot, at, len, hint| {
            seen.id(slot, at, len, hint)
        })?;
        map_declared(&mut op, &mut |declared| declared_origin(declared, origins));
        Ok(match op {
            Op::Term(term) => self.add(term, from).index(),
            Op::List(terms) => self.add_terms(&terms).start,
            Op::Telescope(binders) => self.add_telescope(&binders).index(),
            Op::Names(names) => self.add_names(&names).start,
            Op::Branches(branches) => self.add_branches(&branches).start,
            Op::Steps(steps) => self.add_steps(&steps).start,
            Op::Let(data) => self.add_let(data).index(),
            Op::Match(data) => self.add_match(data).index(),
            Op::Fix(data) => self.add_fix(data).index(),
            Op::Decided(data) => self.add_decided(data).index(),
            Op::Evidence(evidence) => self.add_evidence(evidence).index(),
            Op::Form(form) => self.add_form(form).index(),
            Op::Nat(value) => self.add_nat(value).index(),
            Op::Str(bytes) => self.add_str(&bytes).index(),
            Op::Outside(place) => seen.id(
                Slot::Outside,
                place,
                0,
                Some(Outside::Decided(DecidedId::new(0))),
            )?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Ix;
    use crate::integer::IntegerType;

    /// A global applied to a list of three terms, one of them twice, and the
    /// store that holds it.
    fn sample() -> (TermStore, TermId) {
        let mut store = TermStore::new();
        let x = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let one = store.add(Term::Integer(IntegerType::U64, 1), Origin(3));
        let args = store.add_terms(&[x, one, x]);
        let head = store.add(Term::own_global(GlobalId::new(4)), Origin::CHECKER);
        let root = store.add(Term::App(head, args), Origin(5));
        (store, root)
    }

    /// The piece of `root` and its image.
    fn piece_of(store: &TermStore, root: TermId) -> (Piece, u32, Vec<u8>) {
        let name_text = |_: Name| String::new();
        let identified = |_: DecidedId| false;
        let place = |origin: Origin| (origin != Origin::CHECKER).then_some((origin.0, 0));
        let mut export = Export::new(store, &name_text, &identified).with_places(&place);
        let at = export.term(root).ok().unwrap_or(u32::MAX);
        let piece = export.finish();
        let mut writer = lus_image::Writer::new();
        lus_image::Image::put(&piece, &mut writer);
        (piece, at, writer.finish().unwrap_or_default())
    }

    #[test]
    fn a_piece_read_from_its_image_is_added_as_the_piece_itself() {
        let (store, root) = sample();
        let (piece, at, bytes) = piece_of(&store, root);
        let outside: Vec<u32> = piece
            .outside
            .iter()
            .map(|outside| match outside {
                Outside::Global(global) => global.index(),
                _ => 0,
            })
            .collect();
        // One place for each node that came from one: two of the nodes
        // came from places, each its own.
        assert_eq!(piece.places.len(), 2);
        assert_eq!(piece.placed.len(), 2);
        let origins: Vec<Origin> = piece
            .places
            .iter()
            .map(|place| Origin(place.0 + 10))
            .collect();
        let mut owned = TermStore::new();
        let moved = owned.import_placed(&piece, &outside, &origins);
        let mut read = TermStore::new();
        let image =
            PieceImage::read(&bytes).map(|image| read.import_image(image, &outside, &origins));
        let (Ok(moved), Some(Ok(from_image))) = (moved, image) else {
            panic!("the piece is not read back");
        };
        assert_eq!(from_image.made, moved.made);
        let (Some(Term::App(head, args)), Some(again)) =
            (read.term(from_image.term(at)), owned.term(moved.term(at)))
        else {
            panic!("the root is not an application");
        };
        assert_eq!(Some(Term::App(head, args)), Some(again));
        assert_eq!(read.term(head), Some(Term::own_global(GlobalId::new(4))));
        let terms = read.terms(args);
        assert_eq!(terms.len(), 3);
        assert_eq!(terms[0], terms[2]);
        assert_eq!(read.origin(terms[1]), Some(Origin(13)));
        assert_eq!(read.origin(from_image.term(at)), Some(Origin(15)));
    }

    #[test]
    fn an_image_cut_short_or_left_over_is_malformed() {
        let (store, root) = sample();
        let (_, _, bytes) = piece_of(&store, root);
        let outside = [4];
        for bytes in [&bytes[..bytes.len() - 1], &[&bytes[..], &[0]].concat()[..]] {
            let added = PieceImage::read(bytes)
                .map(|image| TermStore::new().import_image(image, &outside, &[]));
            assert!(!matches!(added, Some(Ok(_))));
        }
    }

    /// Reads `piece` back both ways, from itself and from its image.
    fn both(piece: &Piece, outside: &[u32]) -> [Result<Imported, CoreError>; 2] {
        let mut writer = lus_image::Writer::new();
        lus_image::Image::put(piece, &mut writer);
        let bytes = writer.finish().unwrap_or_default();
        let image = PieceImage::read(&bytes).map_or(Err(CoreError::Malformed), |image| {
            TermStore::new().import_image(image, outside, &[])
        });
        [TermStore::new().import(piece, outside), image]
    }

    #[test]
    fn an_id_of_an_op_of_another_kind_is_malformed() {
        let var = Op::Term(Term::Var(Ix(0)));
        let list = Op::List(vec![TermId::new(0)]);
        let cases = [
            // The arguments of an application that name a node.
            vec![
                var.clone(),
                Op::Term(Term::App(TermId::new(0), Range::new(0, 1))),
            ],
            // A node that names a list.
            vec![
                var.clone(),
                list.clone(),
                Op::Term(Term::App(TermId::new(1), Range::new(1, 1))),
            ],
            // A list of a length other than its op's.
            vec![
                var.clone(),
                list.clone(),
                Op::Term(Term::App(TermId::new(0), Range::new(1, 2))),
            ],
            // A list whose item names a list.
            vec![var.clone(), list, Op::List(vec![TermId::new(1)])],
        ];
        for ops in cases {
            let piece = Piece {
                ops,
                ..Piece::default()
            };
            for read in both(&piece, &[]) {
                assert!(matches!(read, Err(CoreError::Malformed)), "{piece:?}");
            }
        }
    }

    #[test]
    fn a_thing_outside_of_another_kind_is_malformed() {
        let cases = [
            (
                Op::Term(Term::own_global(GlobalId::new(0))),
                Outside::Ctor(CtorId::new(3)),
            ),
            (
                Op::Term(Term::own_ctor(CtorId::new(0))),
                Outside::Global(GlobalId::new(3)),
            ),
            (Op::Outside(0), Outside::Global(GlobalId::new(3))),
        ];
        for (op, named) in cases {
            let piece = Piece {
                ops: vec![op.clone()],
                outside: vec![named],
                ..Piece::default()
            };
            for read in both(&piece, &[7]) {
                assert!(matches!(read, Err(CoreError::Malformed)), "{piece:?}");
            }
            let fits = match op {
                Op::Term(Term::Global(..)) => Outside::Global(GlobalId::new(3)),
                Op::Term(_) => Outside::Ctor(CtorId::new(3)),
                _ => Outside::Decided(DecidedId::new(3)),
            };
            let piece = Piece {
                outside: vec![fits],
                ..piece
            };
            for read in both(&piece, &[7]) {
                assert!(read.is_ok(), "{piece:?}");
            }
        }
    }

    #[test]
    fn a_skeleton_hashes_its_image() {
        let (store, root) = sample();
        let name_text = |_: Name| String::new();
        let identified = |_: DecidedId| false;
        let mut export = Export::new(&store, &name_text, &identified);
        let at = export.term(root).ok().unwrap_or(u32::MAX);
        let hash = export.hash_of(at);
        assert!(hash.is_some());
        assert_eq!(export.hash_of(at + 1), None);
        // The same term in another store, with its nodes made in another
        // order, has the same hash.
        let mut other = TermStore::new();
        let head = other.add(Term::own_global(GlobalId::new(9)), Origin::CHECKER);
        let one = other.add(Term::Integer(IntegerType::U64, 1), Origin::CHECKER);
        let x = other.add(Term::Var(Ix(0)), Origin::CHECKER);
        let args = other.add_terms(&[x, one, x]);
        let again = other.add(Term::App(head, args), Origin::CHECKER);
        let mut export = Export::new(&other, &name_text, &identified);
        let at = export.term(again).ok().unwrap_or(u32::MAX);
        assert_eq!(export.hash_of(at), hash);
        let without = Export::new(&store, &name_text, &identified).without_hashes();
        assert_eq!(without.hash_of(0), None);
    }
}
