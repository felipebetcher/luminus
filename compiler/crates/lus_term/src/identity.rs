//! The identity of what a block of the program made: a hash of everything
//! another block can observe of it, made apart from the ids, the places and
//! the run that numbered it, over the identities of what it names
//! (`docs/compiler.md` 3.10).
//!
//! The hash is Merkle: a term hashes each node from its kind, its data and
//! the hashes of what it holds ([`crate::store::portable::Export`]), and a
//! thing outside the term counts by its own identity. A block is hashed as
//! one unit, so a cycle needs no fixed point: inside the block a global, a
//! type former, a constructor or a level counts by its place among those the
//! block made, as Unison hashes a cycle of definitions. Each thing then gets
//! the hash of its block, its kind and its place.
//!
//! Every thing is salted by the qualified name of its item. Two items
//! written alike stay two things: two `type`s, two `extern`s with their
//! symbols, and two definitions a run must tell apart when it moves a record
//! onto its own ids, where an identity names one thing of the run.

use lus_image::hash::{Hash, Hasher};

use crate::error::CoreError;
use crate::ids::{CtorId, DecidedId, GlobalId, IdMap, LevelId, Name, TypeConId};
use crate::level::LevelContext;
use crate::signature::{GlobalMarks, Signature, Visible};
use crate::store::TermStore;
use crate::store::portable::{Export, Outside};
use crate::term::Unfold;

/// A thing of the run that has an identity.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Thing {
    /// A global.
    Global(GlobalId),
    /// A type former.
    TypeCon(TypeConId),
    /// A constructor.
    Ctor(CtorId),
}

/// The identities of the things of one run, and the thing of each identity.
///
/// # Invariants
///
/// `found` holds each identity set, with its thing, and no identity twice:
/// an identity names one thing of the run. It also holds the identities a
/// thing had before [`Identities::replace`] gave it another, each in
/// `before` with the epoch it was replaced at.
#[derive(Clone, Default, Debug)]
pub struct Identities {
    globals: Vec<Option<Hash>>,
    type_cons: Vec<Option<Hash>>,
    ctors: Vec<Option<Hash>>,
    found: IdMap<Hash, Thing>,
    /// Each identity replaced, with its thing and the epoch it was replaced
    /// at, in order.
    before: Vec<(Thing, Hash, u64)>,
    /// How many identities were replaced.
    epoch: u64,
}

impl Identities {
    /// No identity yet.
    pub fn new() -> Identities {
        Identities::default()
    }

    fn list(&self, thing: Thing) -> (&[Option<Hash>], usize) {
        match thing {
            Thing::Global(id) => (&self.globals, id.index() as usize),
            Thing::TypeCon(id) => (&self.type_cons, id.index() as usize),
            Thing::Ctor(id) => (&self.ctors, id.index() as usize),
        }
    }

    /// The identity of `thing`, once its block ended with one.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn of(&self, thing: Thing) -> Option<Hash> {
        let (list, at) = self.list(thing);
        list.get(at).copied().flatten()
    }

    /// The thing of this run whose identity is `identity`.
    ///
    /// # Cost
    ///
    /// One lookup in a hash table.
    pub fn find(&self, identity: &Hash) -> Option<Thing> {
        self.found.get(identity).copied()
    }

    /// Gives `thing` its identity. False, with nothing changed, when another
    /// thing of the run has that identity or `thing` has one: a run that
    /// gets one identity twice cannot move a record onto its ids by it.
    ///
    /// # Cost
    ///
    /// One lookup and one insertion in a hash table; the list of the
    /// thing's kind grows to hold it.
    pub fn set(&mut self, thing: Thing, identity: Hash) -> bool {
        if self.found.contains_key(&identity) || self.of(thing).is_some() {
            return false;
        }
        let (list, at) = match thing {
            Thing::Global(id) => (&mut self.globals, id.index() as usize),
            Thing::TypeCon(id) => (&mut self.type_cons, id.index() as usize),
            Thing::Ctor(id) => (&mut self.ctors, id.index() as usize),
        };
        if list.len() <= at {
            list.resize(at + 1, None);
        }
        if let Some(slot) = list.get_mut(at) {
            *slot = Some(identity);
        }
        self.found.insert(identity, thing);
        true
    }

    /// Gives `thing`, which has an identity, the identity `identity` from
    /// now on: a global declared ahead is known by its declaration until
    /// its body comes, and by both after. The identity it had still finds
    /// it, and [`Identities::of_at`] gives it for an epoch before this one.
    /// False, with nothing changed, when another thing of the run has that
    /// identity or `thing` has none.
    ///
    /// # Cost
    ///
    /// One lookup and one insertion in a hash table.
    pub fn replace(&mut self, thing: Thing, identity: Hash) -> bool {
        let Some(old) = self.of(thing) else {
            return false;
        };
        if self.found.contains_key(&identity) {
            return false;
        }
        let (list, at) = match thing {
            Thing::Global(id) => (&mut self.globals, id.index() as usize),
            Thing::TypeCon(id) => (&mut self.type_cons, id.index() as usize),
            Thing::Ctor(id) => (&mut self.ctors, id.index() as usize),
        };
        if let Some(slot) = list.get_mut(at) {
            *slot = Some(identity);
        }
        self.found.insert(identity, thing);
        self.before.push((thing, old, self.epoch));
        self.epoch += 1;
        true
    }

    /// How many identities were replaced so far: an epoch for
    /// [`Identities::of_at`].
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// The identity `thing` had at `epoch`.
    ///
    /// # Cost
    ///
    /// One walk of the identities replaced since `epoch`.
    pub fn of_at(&self, thing: Thing, epoch: u64) -> Option<Hash> {
        let since = self.before.partition_point(|(_, _, at)| *at < epoch);
        match self
            .before
            .get(since..)?
            .iter()
            .find(|(found, ..)| *found == thing)
        {
            Some((_, old, _)) => Some(*old),
            None => self.of(thing),
        }
    }

    /// Drops the identities of the globals, type formers and constructors
    /// from these counts on, as a run that goes back to them drops the
    /// things.
    ///
    /// # Cost
    ///
    /// One removal from the hash table for each identity dropped.
    pub fn truncate(&mut self, globals: u32, type_cons: u32, ctors: u32) {
        let found = &mut self.found;
        for (list, from) in [
            (&mut self.globals, globals),
            (&mut self.type_cons, type_cons),
            (&mut self.ctors, ctors),
        ] {
            for identity in list.iter().skip(from as usize).flatten() {
                found.remove(identity);
            }
            list.truncate(from as usize);
        }
        let dropped = |thing: &Thing| match *thing {
            Thing::Global(id) => id.index() >= globals,
            Thing::TypeCon(id) => id.index() >= type_cons,
            Thing::Ctor(id) => id.index() >= ctors,
        };
        for (thing, old, _) in &self.before {
            if dropped(thing) {
                found.remove(old);
            }
        }
        self.before.retain(|(thing, ..)| !dropped(thing));
    }
}

/// What a block made, which its own terms name by place, and how to name
/// what lies outside it.
pub struct Block<'a> {
    /// The globals it made, in order.
    pub globals: &'a [GlobalId],
    /// The qualified name of the item of each global, by place: its salt.
    pub global_names: &'a [String],
    /// The type formers it made, in order. Their constructors follow them.
    pub type_cons: &'a [TypeConId],
    /// The qualified name of the item of each type former, by place.
    pub type_con_names: &'a [String],
    /// The levels of its context (`crate::level::LevelContext`): those a
    /// mention writes, in order, then its inner levels.
    pub levels: &'a [LevelId],
    /// The text of a name.
    pub name_text: &'a dyn Fn(Name) -> String,
    /// The name of a module, by its number in the run.
    pub module_name: &'a dyn Fn(u32) -> Option<String>,
    /// The identity of a level that is not of the block: a level of the
    /// program, or the lowest level. `None` for a level that has none.
    pub level: &'a dyn Fn(LevelId) -> Option<Hash>,
    /// The decided holes a table of the run holds by their id, which a term
    /// names as things outside it, and the identity of each.
    pub identified: &'a dyn Fn(DecidedId) -> bool,
    /// As `identified`: the identity of such a hole.
    pub decided: &'a dyn Fn(DecidedId) -> Option<Hash>,
    /// What the tables of the run derive of a global the block made, that
    /// another block can read: it counts in the global's identity.
    pub derived: &'a dyn Fn(GlobalId) -> Option<Hash>,
    /// Whether a level `level` gives an identity of is this block's alone,
    /// as a place among the levels it names: a node that names one hashes
    /// apart in each block.
    pub level_local: &'a dyn Fn(LevelId) -> bool,
    /// The hashes of nodes earlier blocks made, which name nothing of their
    /// block: shared by every block of a run, and filled as they hash.
    pub memo: Option<&'a std::cell::RefCell<crate::store::portable::NodeHashes>>,
}

/// The identities a block gives what it made.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BlockIdentity {
    /// The hash of the block whole.
    pub block: Hash,
    /// The identity of each global, by place.
    pub globals: Vec<Hash>,
    /// The hash of the body of each global, by place, whether it may be
    /// unfolded or not: a reader of an opaque body notes this hash.
    pub bodies: Vec<Option<Hash>>,
    /// The identity of each type former, by place.
    pub type_cons: Vec<Hash>,
    /// The identity of each constructor of those type formers, in order.
    pub ctors: Vec<(CtorId, Hash)>,
}

/// The identities of what `block` made, over the identities `known` holds of
/// what it names outside itself. `None` when a term of the block names a
/// thing outside it with no identity, or a level that is neither of its
/// context nor given one: the block then has no identity.
///
/// A global counts its kind, whether it may be unfolded, its type, its body
/// when it may be unfolded, whether it has one, what the signature says of
/// it beside its declaration, and what the tables derive of it. A type former
/// counts its parameters, indices, level, class and constructors, each with
/// its name, fields, result and where it is visible. Every name of a term is
/// counted by its text: a name a call or a field reads may stand anywhere a
/// type or an unfolded body holds one. A decided hole counts its goal
/// alone: its hypotheses and evidence are attached after the block, and no
/// reader of the block's terms depends on them; the kernel's verdict, which
/// does, is keyed on them apart. With `memo`, a node an earlier block
/// hashed, naming nothing of its block, is not walked again. Reads of the store and the signature
/// made here are not noted.
///
/// # Errors
///
/// A malformed id of the store or the signature: [`CoreError`].
///
/// # Cost
///
/// One walk of the nodes the block's declarations reach, each once, and a
/// BLAKE3 of each node: linear in the size of the block.
pub fn block(
    store: &TermStore,
    signature: &Signature,
    block: &Block<'_>,
    known: &Identities,
) -> Result<Option<BlockIdentity>, CoreError> {
    let paused = crate::read_set::pause();
    let found = hash_block(store, signature, block, known);
    crate::read_set::resume(paused);
    found
}

fn hash_block(
    store: &TermStore,
    signature: &Signature,
    block: &Block<'_>,
    known: &Identities,
) -> Result<Option<BlockIdentity>, CoreError> {
    let own_globals: IdMap<GlobalId, u32> = places(block.globals);
    let own_formers: IdMap<TypeConId, u32> = places(block.type_cons);
    let own_levels: IdMap<LevelId, u32> = places(block.levels);
    let own = |kind: u8, at: u32, number: u32| {
        Hasher::new("luminus identity own")
            .u8(kind)
            .u32(at)
            .u32(number)
            .finish_hash()
    };
    let identify = |outside: Outside| -> Option<Hash> {
        match outside {
            Outside::Global(id) => own_globals
                .get(&id)
                .map(|&at| own(0, at, 0))
                .or_else(|| known.of(Thing::Global(id))),
            Outside::TypeCon(id) => own_formers
                .get(&id)
                .map(|&at| own(1, at, 0))
                .or_else(|| known.of(Thing::TypeCon(id))),
            Outside::Ctor(id) => {
                let ctor = signature.ctor(id)?;
                own_formers
                    .get(&ctor.type_con)
                    .map(|&at| own(2, at, ctor.number))
                    .or_else(|| known.of(Thing::Ctor(id)))
            }
            Outside::Level(id) => own_levels
                .get(&id)
                .map(|&at| own(3, at, 0))
                .or_else(|| (block.level)(id)),
            Outside::Decided(id) => (block.decided)(id),
            Outside::Name(_) => None,
        }
    };
    let local = |outside: Outside| match outside {
        Outside::Global(id) => own_globals.contains_key(&id),
        Outside::TypeCon(id) => own_formers.contains_key(&id),
        Outside::Ctor(id) => signature
            .ctor(id)
            .is_none_or(|ctor| own_formers.contains_key(&ctor.type_con)),
        Outside::Level(id) => own_levels.contains_key(&id) || (block.level_local)(id),
        Outside::Decided(_) | Outside::Name(_) => false,
    };
    let export = Export::new(store, block.name_text, block.identified)
        .with_identities(&identify)
        .without_decisions();
    let mut export = match block.memo {
        Some(memo) => export.hashes_only(memo, &local),
        None => export,
    };
    let mut levels_known = true;
    let mut level = |id: LevelId, hasher: &mut Hasher| match identify(Outside::Level(id)) {
        Some(identity) => {
            hasher.hash(&identity);
        }
        None => levels_known = false,
    };

    let mut members = Vec::with_capacity(block.globals.len() + block.type_cons.len());
    let mut bodies = Vec::with_capacity(block.globals.len());
    for (at, &id) in block.globals.iter().enumerate() {
        let decl = signature.global(id).ok_or(CoreError::BadId)?;
        let ty = export.term(decl.ty)?;
        let ty = export.hash_of(ty).ok_or(CoreError::BadId)?;
        let body = match decl.body_unnoted() {
            Some(body) => {
                let place = export.term(body)?;
                Some(export.hash_of(place).ok_or(CoreError::BadId)?)
            }
            None => None,
        };
        bodies.push(body);
        let mut hasher = Hasher::new("luminus identity global");
        hasher
            .text(block.global_names.get(at).map_or("", String::as_str))
            .of(&decl.kind)
            .of(&decl.unfold)
            .hash(&ty)
            .u8(u8::from(body.is_some()));
        match body {
            Some(body) if decl.unfold == Unfold::Transparent => {
                hasher.u8(1).hash(&body);
            }
            _ => {
                hasher.u8(0);
            }
        }
        if let Some(marks) = signature.marks_of(id) {
            hash_marks(marks, signature, block, &mut hasher, &mut level);
        }
        match (block.derived)(id) {
            Some(derived) => hasher.u8(1).hash(&derived),
            None => hasher.u8(0),
        };
        members.push(hasher.finish_hash());
    }
    let mut ctors = Vec::new();
    let mut formers_known = true;
    for (at, &id) in block.type_cons.iter().enumerate() {
        let decl = signature.type_con(id).ok_or(CoreError::BadId)?;
        let params = export.telescope(decl.own_params)?;
        let indices = export.telescope(decl.own_indices)?;
        let mut hasher = Hasher::new("luminus identity type former");
        hasher
            .text(block.type_con_names.get(at).map_or("", String::as_str))
            .hash(&export.hash_of(params).ok_or(CoreError::BadId)?)
            .hash(&export.hash_of(indices).ok_or(CoreError::BadId)?);
        level(decl.own_level, &mut hasher);
        match signature.former_global(id) {
            Some(global) => {
                hasher.u8(1);
                match identify(Outside::Global(global)) {
                    Some(identity) => hasher.hash(&identity),
                    None => {
                        formers_known = false;
                        &mut hasher
                    }
                };
            }
            None => {
                hasher.u8(0);
            }
        }
        match signature
            .former_context_id(id)
            .and_then(|context| signature.context(context))
        {
            Some(context) => {
                hasher.u8(1);
                hash_context(context, &mut hasher, &mut level);
            }
            None => {
                hasher.u8(0);
            }
        }
        hasher
            .of(&decl.class)
            .u8(u8::from(decl.claim))
            .of(&decl.tagged)
            .text(&format!("{:?}", decl.tags))
            .u64(decl.ctors.len() as u64);
        for &ctor in &decl.ctors {
            let found = signature.ctor(ctor).ok_or(CoreError::BadId)?;
            let fields = export.telescope(found.own_fields)?;
            let result = export.list(found.own_result_indices)?;
            hasher
                .text(&(block.name_text)(found.name))
                .hash(&export.hash_of(fields).ok_or(CoreError::BadId)?)
                .hash(&export.hash_of(result).ok_or(CoreError::BadId)?)
                .u32(found.number);
            match found.visible {
                Visible::Everywhere => hasher.u8(0),
                Visible::Module(module) => hasher
                    .u8(1)
                    .text(&(block.module_name)(module).unwrap_or_default()),
            };
            ctors.push(ctor);
        }
        members.push(hasher.finish_hash());
    }
    if export.unidentified() || !levels_known || !formers_known {
        return Ok(None);
    }

    let mut hasher = Hasher::new("luminus identity block");
    hasher
        .u64(block.globals.len() as u64)
        .u64(block.type_cons.len() as u64);
    for member in &members {
        hasher.hash(member);
    }
    let whole = hasher.finish_hash();
    let thing = |kind: u8, at: usize| {
        Hasher::new("luminus identity thing")
            .hash(&whole)
            .u8(kind)
            .u64(at as u64)
            .finish_hash()
    };
    let globals = (0..block.globals.len()).map(|at| thing(0, at)).collect();
    let type_cons: Vec<Hash> = (0..block.type_cons.len()).map(|at| thing(1, at)).collect();
    let ctors = ctors
        .into_iter()
        .enumerate()
        .map(|(at, ctor)| (ctor, thing(2, at)))
        .collect();
    Ok(Some(BlockIdentity {
        block: whole,
        globals,
        bodies,
        type_cons,
        ctors,
    }))
}

/// What the signature says of a global beside its declaration, into
/// `hasher`: its module and its C symbol by their text, its level context
/// with each level by `level`.
fn hash_marks(
    marks: &GlobalMarks,
    signature: &Signature,
    block: &Block<'_>,
    hasher: &mut Hasher,
    level: &mut impl FnMut(LevelId, &mut Hasher),
) {
    let module = marks.module.and_then(|module| (block.module_name)(module));
    hasher
        .u8(u8::from(marks.ghost))
        .text(module.as_deref().unwrap_or(""))
        .u8(u8::from(marks.runs_in_checker))
        .of(&marks.variadic)
        .text(&marks.c_symbol.map(block.name_text).unwrap_or_default())
        .u8(u8::from(marks.c_symbol.is_some()))
        .u8(u8::from(marks.action))
        .u8(u8::from(marks.lemma))
        .of(&marks.compile)
        .of(&marks.objective);
    match marks.context.and_then(|id| signature.context(id)) {
        Some(context) => {
            hasher.u8(1);
            hash_context(context, hasher, level);
        }
        None => {
            hasher.u8(0);
        }
    }
}

/// A level context into `hasher`, each level by `level`: a level of the
/// block by its place, so the context is hashed by position.
fn hash_context(
    context: &LevelContext,
    hasher: &mut Hasher,
    level: &mut impl FnMut(LevelId, &mut Hasher),
) {
    let mut levels = |list: &[LevelId], hasher: &mut Hasher| {
        hasher.u64(list.len() as u64);
        for &id in list {
            level(id, hasher);
        }
    };
    levels(&context.levels, hasher);
    levels(&context.inner, hasher);
    hasher.u64(context.variance.len() as u64);
    for variance in &context.variance {
        hasher.u8(*variance as u8);
    }
    match context.mark {
        Some(mark) => {
            hasher.u8(1);
            level(mark, hasher);
        }
        None => {
            hasher.u8(0);
        }
    }
    for edges in [&context.edges, &context.within] {
        hasher.u64(edges.len() as u64);
        for &(from, to, steps) in edges {
            level(from, hasher);
            level(to, hasher);
            hasher.u32(steps);
        }
    }
    hasher.u64(context.aliases.len() as u64);
    for (path, inner) in &context.aliases {
        hasher.u64(path.len() as u64);
        for &id in path {
            level(id, hasher);
        }
        level(*inner, hasher);
    }
}

/// The place of each of `list` in it.
fn places<T: Copy + Eq + std::hash::Hash>(list: &[T]) -> IdMap<T, u32> {
    let mut found = IdMap::default();
    for (at, &thing) in list.iter().enumerate() {
        found.insert(thing, crate::count(at));
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::{Ix, Origin};
    use crate::integer::IntegerType;
    use crate::signature::{GlobalDecl, GlobalKind};
    use crate::term::Term;

    /// A store and a signature where `padding` globals of no interest come
    /// first, then a global `f` of type `U64` whose body is `Var(ix)` under
    /// nothing, or the global `g` given, by `body`.
    fn run(padding: u32, body: Term, unfold: Unfold) -> (TermStore, Signature, GlobalId) {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        for _ in 0..padding {
            let ty = store.add(Term::Integer(IntegerType::U64, 7), Origin::CHECKER);
            signature.add_global(GlobalDecl::new(Name(0), ty, None, unfold, GlobalKind::Def));
        }
        let ty = store.add(Term::Integer(IntegerType::U64, 1), Origin::CHECKER);
        let body = store.add(body, Origin(9));
        let decl = GlobalDecl::new(Name(1), ty, Some(body), unfold, GlobalKind::Def);
        let id = signature.add_global(decl);
        (store, signature, id)
    }

    fn identity_of(
        store: &TermStore,
        signature: &Signature,
        global: GlobalId,
        name: &str,
        known: &Identities,
    ) -> Option<BlockIdentity> {
        let names = [name.to_string()];
        let name_text = |name: Name| format!("n{}", name.0);
        let module_name = |_: u32| None;
        let level = |_: LevelId| None;
        let identified = |_: DecidedId| false;
        let decided = |_: DecidedId| None;
        let derived = |_: GlobalId| None;
        let found = Block {
            globals: &[global],
            global_names: &names,
            type_cons: &[],
            type_con_names: &[],
            levels: &[],
            name_text: &name_text,
            module_name: &module_name,
            level: &level,
            identified: &identified,
            decided: &decided,
            derived: &derived,
            level_local: &|_| false,
            memo: None,
        };
        block(store, signature, &found, known).ok().flatten()
    }

    #[test]
    fn a_global_has_one_identity_whatever_its_ids_in_the_run() {
        let (store, signature, f) = run(0, Term::Var(Ix(0)), Unfold::Transparent);
        let (other_store, other_signature, other_f) = run(5, Term::Var(Ix(0)), Unfold::Transparent);
        let known = Identities::new();
        let one = identity_of(&store, &signature, f, "m.f", &known);
        let two = identity_of(&other_store, &other_signature, other_f, "m.f", &known);
        assert!(one.is_some());
        assert_eq!(one, two);
    }

    #[test]
    fn two_items_written_alike_have_two_identities() {
        let (store, signature, f) = run(0, Term::Var(Ix(0)), Unfold::Transparent);
        let known = Identities::new();
        let f_identity = identity_of(&store, &signature, f, "m.f", &known);
        let g_identity = identity_of(&store, &signature, f, "m.g", &known);
        assert_ne!(
            f_identity.map(|found| found.globals),
            g_identity.map(|found| found.globals)
        );
    }

    #[test]
    fn an_opaque_body_counts_in_its_body_hash_only() {
        let known = Identities::new();
        let ids = |body: Term, unfold: Unfold| {
            let (store, signature, f) = run(0, body, unfold);
            identity_of(&store, &signature, f, "m.f", &known)
        };
        let one = ids(Term::Var(Ix(0)), Unfold::Opaque);
        let two = ids(Term::Var(Ix(1)), Unfold::Opaque);
        assert_eq!(
            one.as_ref().map(|found| &found.globals),
            two.as_ref().map(|found| &found.globals)
        );
        assert_ne!(one.map(|found| found.bodies), two.map(|found| found.bodies));
        let one = ids(Term::Var(Ix(0)), Unfold::Transparent);
        let two = ids(Term::Var(Ix(1)), Unfold::Transparent);
        assert_ne!(
            one.map(|found| found.globals),
            two.map(|found| found.globals)
        );
    }

    #[test]
    fn a_global_counts_what_it_names_by_its_identity() {
        let g = GlobalId::new(0);
        let (store, signature, f) = run(1, Term::own_global(g), Unfold::Transparent);
        let mut known = Identities::new();
        assert_eq!(identity_of(&store, &signature, f, "m.f", &known), None);
        let one = Hash([1; 32]);
        assert!(known.set(Thing::Global(g), one));
        let first = identity_of(&store, &signature, f, "m.f", &known);
        let mut other = Identities::new();
        assert!(other.set(Thing::Global(g), Hash([2; 32])));
        let second = identity_of(&store, &signature, f, "m.f", &other);
        assert!(first.is_some());
        assert_ne!(first, second);
    }

    #[test]
    fn an_identity_names_one_thing_until_the_run_goes_back() {
        let mut known = Identities::new();
        let identity = Hash([3; 32]);
        assert!(known.set(Thing::Global(GlobalId::new(2)), identity));
        assert!(!known.set(Thing::Global(GlobalId::new(3)), identity));
        assert_eq!(known.find(&identity), Some(Thing::Global(GlobalId::new(2))));
        known.truncate(2, 0, 0);
        assert_eq!(known.find(&identity), None);
        assert_eq!(known.of(Thing::Global(GlobalId::new(2))), None);
        assert!(known.set(Thing::Global(GlobalId::new(3)), identity));
    }
}
