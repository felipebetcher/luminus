//! Records of decided goals (`docs/compiler.md` 3.10).
//!
//! A goal is keyed by what its decision reads, each thing by its identity
//! (`super::known`), and its record is the closed term its decision gave,
//! as a portable piece: its goal, the hypotheses the decision read and the
//! evidence. Taking it adds the piece to the store; the kernel checks the
//! evidence again where the hole stands, as it checks any decided hole.
//!
//! The key holds what the decision reads, in the order of the scope: the
//! goal closed over the binders of its site, the proof and the type of each
//! hypothesis of the site, as terms over those binders, and the value of
//! each local definition a branch put in force, quoted there; a local is
//! its position, and every other thing is counted by its identity. A site
//! with local definitions of its own has no key.

use lus_core::eval::Cx;
use lus_core::quote::{QuoteMode, quote};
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
    /// The text of each name outside the piece, in order.
    names: Vec<String>,
    root: u32,
    piece: lus_image::Bytes,
}

lus_image::image_struct!(HoleRecord {
    kind,
    outside,
    names,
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
            Outside::Level(id) => match self.elab.levels.get(&id) {
                Some(found) if id.index() < lus_term::ids::WRITTEN_BASE => Some(*found),
                // A level of no block before, as one of the statement the
                // goal stands in, counts by where the goal first names it.
                _ => {
                    let mut seen = self.hole_levels.borrow_mut();
                    let at = match seen.iter().position(|level| *level == id) {
                        Some(at) => at,
                        None => {
                            seen.push(id);
                            seen.len() - 1
                        }
                    };
                    Some(hole_level(at))
                }
            },
            Outside::Decided(id) => equations_of(cx)
                .iter()
                .position(|found| *found == id)
                .map(equation_identity),
            Outside::Name(_) => None,
        }
    }
}

/// The identity of the level a goal names at `at` among the levels of no
/// block, in the order it first names them.
fn hole_level(at: usize) -> Hash {
    Hasher::new("luminus hole level")
        .u64(at as u64)
        .finish_hash()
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
        cx: &mut Cx<'r>,
        texts: &[String],
        closed: TermId,
        site: Option<&HoleSite<'r>>,
        budget: u64,
        lowest: Option<LevelId>,
    ) -> Option<Hash> {
        // What the decision reads beside the goal, as terms over the goal's
        // binders, in the order of the scope: the proof and the type of each
        // hypothesis, and the value of each local definition a branch put in
        // force. A local is its position, and the name a report writes is
        // no part of the key.
        let mut terms = vec![closed];
        let mut defs = Vec::new();
        if let Some(site) = site {
            if !site.defs.is_empty() {
                return None;
            }
            for hypothesis in &site.hypotheses {
                terms.extend([hypothesis.term, hypothesis.ty]);
            }
            for (level, value) in &site.defs_at {
                let term = quote(cx, site.arity, value, QuoteMode::Folded).ok()?;
                defs.push(level.0);
                terms.push(term);
            }
        }
        let paused = lus_term::read_set::pause();
        self.hole_levels.borrow_mut().clear();
        let table = equations_of(cx);
        let identified = |id: DecidedId| table.contains(&id);
        let name_text = |name: Name| text(texts, name);
        let identify = |outside: Outside| self.hole_outside(cx, outside, lowest);
        let mut export =
            Export::new(cx.store(), &name_text, &identified).with_identities(&identify);
        let mut hasher = Hasher::new("luminus hole key");
        hasher.u64(budget).u64(terms.len() as u64);
        let mut whole = true;
        for term in terms {
            match export.term(term).ok().and_then(|at| export.hash_of(at)) {
                Some(found) => {
                    hasher.hash(&found);
                }
                None => whole = false,
            }
        }
        for level in defs {
            hasher.u32(level);
        }
        let unidentified = export.unidentified();
        lus_term::read_set::resume(paused);
        (whole && !unidentified).then(|| hasher.finish_hash())
    }

    fn take(
        &self,
        cx: &mut Cx<'r>,
        texts: &[String],
        key: &Hash,
        lowest: Option<LevelId>,
    ) -> Option<(TermId, GoalKind)> {
        let bytes = self.cache.store.result(key)?;
        let mut reader = Reader::new(&bytes);
        let record = HoleRecord::get(&mut reader).ok()?;
        let table = equations_of(cx);

        let mut names = record.names.iter();
        let mut outside = Vec::with_capacity(record.outside.len());
        for (kind, identity) in &record.outside {
            let index = match kind {
                // A name is for printing: one of a text the run has no name
                // for prints as no name.
                4 => {
                    let text = names.next()?;
                    texts
                        .iter()
                        .position(|found| found == text)
                        .and_then(|at| u32::try_from(at).ok())
                        .unwrap_or(0)
                }
                3 if *identity == lowest_identity() => lowest?.index(),
                3 => match self.elab.level_of.get(identity) {
                    Some(level) => level.index(),
                    None => {
                        let seen = self.hole_levels.borrow();
                        let at = (0..seen.len()).find(|at| hole_level(*at) == *identity)?;
                        seen.get(at)?.index()
                    }
                },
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
        self.holes_taken.set(self.holes_taken.get() + 1);
        Some((imported.term(record.root), record.kind))
    }

    fn named_levels(&self) -> Vec<LevelId> {
        self.hole_levels.borrow().clone()
    }

    fn name_levels(&self, levels: Vec<LevelId>) {
        *self.hole_levels.borrow_mut() = levels;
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
        let mut names = Vec::new();
        let mut known = true;
        for found in export.outside_list() {
            match *found {
                Outside::Name(name) => {
                    outside.push((4, Hash::default()));
                    names.push(text(texts, name));
                }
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
            names,
            root,
            piece: lus_image::Bytes(piece),
        };
        let mut writer = Writer::new();
        record.put(&mut writer);
        if let Ok(bytes) = writer.finish() {
            self.cache.store.keep(key, bytes);
            self.holes_kept.set(self.holes_kept.get() + 1);
        }
    }
}
