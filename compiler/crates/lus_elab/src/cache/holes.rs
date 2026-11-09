//! Records of decided goals (`docs/compiler.md` 3.10).
//!
//! A goal is keyed by what its decision reads, each thing by its identity
//! (`super::known`), and its record is the closed term its decision gave,
//! as a portable piece: its goal, the hypotheses the decision read and the
//! evidence. Taking it adds the piece to the store; the kernel checks the
//! evidence again where the hole stands, as it checks any decided hole.
//!
//! The key holds the goal as closed over the binders of its site. A
//! decision also reads the hypotheses and the local definitions of its
//! site, as values; until they have a canonical form, a goal asked at a
//! site has no key and is decided.

use lus_core::eval::Cx;
use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};
use lus_term::identity::Thing;
use lus_term::ids::{DecidedId, LevelId, Name, TermId};
use lus_term::store::portable::{Export, Outside, PieceImage};

use super::State;
use super::known::{equation_identity, lowest_identity};
use crate::ctx::HoleSite;
use crate::holes::{GoalKind, HoleRecords};

/// A decided goal as the store keeps it.
#[derive(Clone, PartialEq, Eq, Debug)]
struct HoleRecord {
    kind: GoalKind,
    /// The piece of the closed term, its outside things by their identity:
    /// a kind (0 global, 1 type former, 2 constructor, 3 level, 5 decided
    /// hole of the table of builtins) and an identity, or a name by text.
    outside: Vec<(u8, Hash)>,
    root: u32,
    piece: lus_image::Bytes,
}

lus_image::image_struct!(HoleRecord {
    kind,
    outside,
    root,
    piece
});

/// The text of a name as the holes print it.
fn text(texts: &[String], name: Name) -> String {
    texts
        .get(name.0 as usize)
        .cloned()
        .unwrap_or_else(|| "_".to_owned())
}

impl State {
    /// The identity of a thing a kept goal names outside itself.
    fn hole_outside(&self, cx: &Cx<'_>, outside: Outside, lowest: Option<LevelId>) -> Option<Hash> {
        match outside {
            Outside::Global(id) => self.elab.things.of(Thing::Global(id)),
            Outside::TypeCon(id) => self.elab.things.of(Thing::TypeCon(id)),
            Outside::Ctor(id) => self.elab.things.of(Thing::Ctor(id)),
            Outside::Level(id) if Some(id) == lowest => Some(lowest_identity()),
            Outside::Level(id) => self.elab.levels.get(&id).copied(),
            Outside::Decided(id) => equations_of(cx)
                .iter()
                .position(|found| *found == id)
                .map(equation_identity),
            Outside::Name(_) => None,
        }
    }
}

/// The decided holes the table of builtins holds by their ids.
fn equations_of(cx: &Cx<'_>) -> Vec<DecidedId> {
    super::equations_in(cx.signature().builtins())
        .into_iter()
        .filter_map(|(_, found)| found)
        .collect()
}

impl<'r> HoleRecords<'r> for State {
    fn key(
        &self,
        cx: &Cx<'r>,
        texts: &[String],
        closed: TermId,
        site: Option<&HoleSite<'r>>,
        budget: u64,
        lowest: Option<LevelId>,
    ) -> Option<Hash> {
        if site.is_some() {
            return None;
        }
        let paused = lus_term::read_set::pause();
        let table = equations_of(cx);
        let identified = |id: DecidedId| table.contains(&id);
        let name_text = |name: Name| text(texts, name);
        let identify = |outside: Outside| self.hole_outside(cx, outside, lowest);
        let mut export =
            Export::new(cx.store(), &name_text, &identified).with_identities(&identify);
        let found = export.term(closed).ok().and_then(|at| export.hash_of(at));
        let unidentified = export.unidentified();
        lus_term::read_set::resume(paused);
        let goal = found.filter(|_| !unidentified)?;
        Some(
            Hasher::new("luminus hole key")
                .u64(budget)
                .hash(&goal)
                .finish_hash(),
        )
    }

    fn take(
        &self,
        cx: &mut Cx<'r>,
        key: &Hash,
        lowest: Option<LevelId>,
    ) -> Option<(TermId, GoalKind)> {
        let bytes = self.cache.store.result(key)?;
        let mut reader = Reader::new(&bytes);
        let record = HoleRecord::get(&mut reader).ok()?;
        let table = equations_of(cx);

        let mut outside = Vec::with_capacity(record.outside.len());
        for (kind, identity) in &record.outside {
            let index = match kind {
                // A name is for printing: a goal taken prints its binders
                // with no name.
                4 => 0,
                3 if *identity == lowest_identity() => lowest?.index(),
                3 => self.elab.level_of.get(identity)?.index(),
                5 => table
                    .get((0..table.len()).find(|at| equation_identity(*at) == *identity)?)?
                    .index(),
                _ => match self.elab.things.find(identity)? {
                    Thing::Global(id) if *kind == 0 => id.index(),
                    Thing::TypeCon(id) if *kind == 1 => id.index(),
                    Thing::Ctor(id) if *kind == 2 => id.index(),
                    _ => return None,
                },
            };
            outside.push(index);
        }
        let piece = PieceImage::read(&record.piece.0)?;
        let imported = cx.store_mut().import_image(piece, &outside, &[]).ok()?;
        Some((imported.term(record.root), record.kind))
    }

    fn keep(
        &self,
        cx: &Cx<'r>,
        texts: &[String],
        key: &Hash,
        term: TermId,
        kind: GoalKind,
        lowest: Option<LevelId>,
    ) {
        let paused = lus_term::read_set::pause();
        let table = equations_of(cx);
        let identified = |id: DecidedId| table.contains(&id);
        let name_text = |name: Name| text(texts, name);
        let mut export = Export::new(cx.store(), &name_text, &identified).without_hashes();
        let root = export.term(term).ok();
        let mut outside = Vec::new();
        let mut known = true;
        for found in export.outside_list() {
            match *found {
                Outside::Name(_) => outside.push((4, Hash::default())),
                other => {
                    let kind = match other {
                        Outside::Global(_) => 0,
                        Outside::TypeCon(_) => 1,
                        Outside::Ctor(_) => 2,
                        Outside::Level(_) => 3,
                        _ => 5,
                    };
                    match self.hole_outside(cx, other, lowest) {
                        Some(identity) => outside.push((kind, identity)),
                        None => known = false,
                    }
                }
            }
        }
        let piece = export.finish();
        lus_term::read_set::resume(paused);
        let (Some(root), true) = (root, known) else {
            return;
        };
        let mut image = Writer::new();
        piece.put(&mut image);
        let Ok(piece) = image.finish() else {
            return;
        };
        let record = HoleRecord {
            kind,
            outside,
            root,
            piece: lus_image::Bytes(piece),
        };
        let mut writer = Writer::new();
        record.put(&mut writer);
        if let Ok(bytes) = writer.finish() {
            self.cache.store.keep(key, bytes);
        }
    }
}
