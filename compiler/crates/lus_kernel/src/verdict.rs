//! Verdicts of the kernel kept from one run for another.
//!
//! A global the kernel checked and accepted leaves two things. What its
//! check read of the signature and of the answers of the checker, noted by
//! `lus_term::read_set` on the kernel's thread: a later run where all of it
//! reads the same would accept the global again. And what its check left in
//! the kernel for the checks after it and for the end of the check, its
//! [`Left`]: a later run that takes the verdict in place of the check puts
//! that back, so every other check reads what it would have read.
//!
//! What the kernel keeps from one global to the next falls in two parts.
//!
//! - What only spares work, and is computed again where it is missing: the
//!   values of the types and of the names of globals, the classes of types
//!   and of formers, the kinds of functions, the heights of globals, what
//!   evaluation learned of terms and of the bodies of loops, the holes and
//!   goals checked once, the cache of the global at hand. None of it is in
//!   a [`Left`]. Each answer is kept with the reads that found it
//!   (`lus_term::read_set::capture`), and a check that reads the answer
//!   notes those reads again, so a check that keeps its verdict notes what
//!   another check found for it.
//! - What later checks read: the calls with keys of each global typed,
//!   which the walk of the orders of a later global reads (`lang.md` 4.10).
//!   They hold values, which no record holds, so they are made again from
//!   the terms: a global taken is not typed, and the walk that reaches it
//!   types it then, as it types a global the run was not given. A check
//!   that read the calls of a global an earlier check had typed depends on
//!   that global, and its verdict holds only where that global was itself
//!   taken. The levels a check needs are checked against the context of
//!   its block, which no other check reads (`docs/compiler.md` 3.5), so
//!   a verdict holds none.
//!
//! What typing learned in the branches of a global, the tracked functions
//! it met, its bindings in code and whether it calls through a function
//! value that takes a value used once are read only by the check of that
//! global and of its cycle, which a verdict takes or checks whole, so none
//! of it is in a [`Left`] either.
//!
//! A [`Left`] also holds what it cannot take on trust: whether each member
//! is `main` (`lang.md` 4.2), and each answer of the checker about a
//! constructor or a type former the check read, which no read of the record
//! checks, so the kernel checks it again when it is offered. What the
//! checker says of a global is a read of its own, checked with the others.

use std::collections::{BTreeMap, BTreeSet};

use lus_image::{Image, Reader, Writer};
use lus_term::check::CheckInfo;
use lus_term::ids::{CtorId, GlobalId, LevelId, Relocate, TypeConId};
use lus_term::read_set::{self, Packed, Read};
use lus_term::signature::Signature;
use lus_term::store::Terms;

use crate::ending::Cycles;
use crate::{Kernel, Refusal};

/// A verdict an earlier run kept, offered for globals of this run.
pub struct Offered {
    /// The globals it is for, in the ids of this run: one, or the members
    /// of a cycle.
    pub globals: Vec<GlobalId>,
    /// The [`Left`] of the verdict, as [`Left::to_bytes`] wrote it, with the
    /// ids of the numbering it was kept in.
    pub payload: Vec<u8>,
    /// Moves the ids of `payload` into this run.
    pub relocate: Box<dyn Relocate + Send>,
}

/// A global, or a cycle, checked and accepted in this run, to keep.
pub struct Accepted {
    /// The globals: one, or the members of a cycle, in the order given.
    pub globals: Vec<GlobalId>,
    /// What their check read of the signature and of the answers of the
    /// checker, each once, in order.
    pub reads: Packed,
    /// The bytes of their [`Left`], with every id moved through the map it
    /// is given; `None` when an id does not move.
    pub payload: lus_term::ids::Relocated,
}

/// What the check of a global, or of a cycle, left for the checks after it
/// and for the end of the check, and what a run has to see as it was to take
/// it. It names ids and holds plain data only.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Left {
    /// Each member, in the order given.
    members: Vec<Member>,
    /// The globals of other verdicts whose calls with keys the check read:
    /// it holds only while each was taken in the same run.
    depends: Vec<GlobalId>,
    /// Each answer of the checker about a constructor or a type former the
    /// check read, as it read it.
    answers: Vec<Answer>,
}

/// What the check of one member left.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Member {
    /// The global.
    global: GlobalId,
    /// Whether it was `main` (`lang.md` 4.2): only `main` may start with
    /// the `Mask` of the first thread.
    main: bool,
    /// The level constraints its check derived (`docs/compiler.md` 3.5),
    /// `from + steps <= to`, the lowest level as `None`, sorted and each
    /// once: a later mention reads them, so a verdict taken gives them back.
    derived: Vec<(Option<LevelId>, Option<LevelId>, u32)>,
}

/// One answer of the checker a check read.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Answer {
    /// The fields of a constructor that only code that runs calls.
    Ctor {
        id: CtorId,
        fields: Option<Vec<bool>>,
    },
    /// The parameters of a type former used only strictly positively.
    Former {
        id: TypeConId,
        params: Option<Vec<bool>>,
    },
}

lus_image::image_struct!(Left {
    members,
    depends,
    answers
});
lus_image::image_struct!(Member {
    global,
    main,
    derived
});
lus_image::image_enum!(Answer {
    0 = Ctor { id, fields },
    1 = Former { id, params },
});

impl Left {
    /// The globals it is for, in order.
    pub fn globals(&self) -> Vec<GlobalId> {
        self.members.iter().map(|member| member.global).collect()
    }

    /// The same, with every id it names moved through `map`; `None` when
    /// one does not move.
    ///
    /// # Cost
    ///
    /// Linear in what it holds: one call of `map` for each id.
    pub fn relocate(&self, map: &mut dyn Relocate) -> Option<Left> {
        let mut members = Vec::with_capacity(self.members.len());
        for member in &self.members {
            let mut level = |named: Option<LevelId>| match named {
                Some(id) => map.level(id).map(Some),
                None => Some(None),
            };
            let mut derived = Vec::with_capacity(member.derived.len());
            for (from, to, steps) in &member.derived {
                derived.push((level(*from)?, level(*to)?, *steps));
            }
            members.push(Member {
                global: map.global(member.global)?,
                main: member.main,
                derived,
            });
        }
        let mut depends = Vec::with_capacity(self.depends.len());
        for id in &self.depends {
            depends.push(map.global(*id)?);
        }
        let mut answers = Vec::with_capacity(self.answers.len());
        for answer in &self.answers {
            answers.push(match answer {
                Answer::Ctor { id, fields } => Answer::Ctor {
                    id: map.ctor(*id)?,
                    fields: fields.clone(),
                },
                Answer::Former { id, params } => Answer::Former {
                    id: map.type_con(*id)?,
                    params: params.clone(),
                },
            });
        }
        Some(Left {
            members,
            depends,
            answers,
        })
    }

    /// Its bytes, or `None` when it cannot be written.
    ///
    /// # Cost
    ///
    /// Linear in what it holds.
    pub fn to_bytes(&self) -> Option<Vec<u8>> {
        let mut writer = Writer::new();
        self.put(&mut writer);
        writer.finish().ok()
    }

    /// What [`Left::to_bytes`] wrote, or `None` for bytes it did not write.
    ///
    /// # Cost
    ///
    /// Linear in the bytes.
    pub fn from_bytes(bytes: &[u8]) -> Option<Left> {
        let mut reader = Reader::new(bytes);
        let left = Left::get(&mut reader).ok()?;
        (reader.left() == 0).then_some(left)
    }

    /// True when each answer of the checker it read is the answer `info`
    /// gives now.
    ///
    /// # Cost
    ///
    /// One lookup for each answer, and a comparison of its list for a
    /// constructor or a former.
    fn holds(&self, info: &CheckInfo) -> bool {
        self.answers.iter().all(|answer| match answer {
            Answer::Ctor { id, fields } => {
                info.code_only.get(id.index() as usize) == fields.as_ref()
            }
            Answer::Former { id, params } => {
                info.positive_params.get(id.index() as usize) == params.as_ref()
            }
        })
    }
}

/// The steps with each id moved through `map`.
fn answers_of(info: &CheckInfo, reads: &Packed) -> Vec<Answer> {
    reads
        .iter()
        .filter_map(|read| match &read {
            Read::Ctor(id) => Some(Answer::Ctor {
                id: *id,
                fields: info.code_only.get(id.index() as usize).cloned(),
            }),
            Read::TypeCon(id) => Some(Answer::Former {
                id: *id,
                params: info.positive_params.get(id.index() as usize).cloned(),
            }),
            _ => None,
        })
        .collect()
}

/// What one part of the check of a global read and left: its typing, or
/// the rest of its check.
#[derive(Default)]
pub(crate) struct Run {
    /// What it read, each once, in order.
    reads: Packed,
    /// The globals whose calls with keys it read where an earlier check
    /// had typed them.
    depends: BTreeSet<GlobalId>,
    /// The globals a walk of the orders typed in it.
    typed_here: BTreeSet<GlobalId>,
}

/// The two parts of the check of one global.
#[derive(Default)]
pub(crate) struct Runs {
    /// Its typing.
    pub(crate) typing: Option<Run>,
    /// The rest of its check.
    pub(crate) rest: Option<Run>,
}

/// Runs `check` as one part of the check of a global whose verdict is kept,
/// and gives what it read, when `trace` asks, and what it left. A memo of the kernel that answers in it
/// notes again the reads that found the answer, so what was found in the
/// check of another global is read here too.
///
/// # Cost
///
/// One [`Kernel::start_global`], then `check`, then the reads it noted, put
/// in order.
///
/// # Called by
///
/// [`crate::Checking::module_offered`].
pub(crate) fn traced<'a, S: Terms, T>(
    kernel: &mut Kernel<'a, S>,
    trace: bool,
    check: impl FnOnce(&mut Kernel<'a, S>) -> T,
) -> (T, Run) {
    kernel.start_global();
    kernel.depends.clear();
    kernel.typed_here.clear();
    if !trace {
        let answer = check(kernel);
        let run = Run {
            reads: Packed::default(),
            depends: std::mem::take(&mut kernel.depends),
            typed_here: std::mem::take(&mut kernel.typed_here),
        };
        return (answer, run);
    }
    read_set::start();
    let answer = check(kernel);
    let reads = Packed::new(read_set::finish());
    let run = Run {
        reads,
        depends: std::mem::take(&mut kernel.depends),
        typed_here: std::mem::take(&mut kernel.typed_here),
    };
    (answer, run)
}

/// A verdict taken in place of a check.
pub(crate) struct Taking {
    /// What its check left, in the ids of this run.
    left: Left,
}

impl Taking {
    /// The globals it is for.
    pub(crate) fn globals(&self) -> Vec<GlobalId> {
        self.left.globals()
    }

    /// Gives back what the checks of its members derived, where those
    /// checks would have put it, so the end of their block and every later
    /// mention read it as after a check.
    ///
    /// # Cost
    ///
    /// One [`crate::level::Levels::take_derived`] for each member.
    pub(crate) fn give_back<S: Terms>(&self, kernel: &mut Kernel<'_, S>, signature: &Signature) {
        let named = |level: Option<LevelId>| match level {
            Some(level) => crate::level::Named::At(level),
            None => crate::level::Named::Lowest,
        };
        for member in &self.left.members {
            let edges = member
                .derived
                .iter()
                .map(|(from, to, steps)| crate::level::Edge {
                    from: named(*from),
                    to: named(*to),
                    steps: *steps,
                    global: member.global,
                    origin: lus_term::ids::Origin::CHECKER,
                })
                .collect();
            kernel.levels.take_derived(signature, member.global, edges);
        }
    }
}

/// The offers of one module that are taken, each as it stands in this run.
/// An offer is taken when its bytes read back and its ids move, its globals
/// are exactly one cycle of `cycles` (a global in no cycle is a cycle of
/// one), none of them is refused, taken, or in another offer taken, each is
/// `main` exactly where it was, and every answer of the checker it read is
/// the same; and then while every global it depends on is taken, in an
/// earlier module or in this one.
///
/// # Cost
///
/// For each offer, the read of its bytes, the move of its ids, and a scan of
/// `refusals` for each member; then rounds over the offers taken, each a
/// scan of their dependencies, until a round drops none.
///
/// # Called by
///
/// [`crate::Checking::module_offered`].
pub(crate) fn choose<S: Terms>(
    kernel: &Kernel<'_, S>,
    cycles: &Cycles,
    globals: &[GlobalId],
    refusals: &[Refusal],
    taken: &BTreeSet<GlobalId>,
    offered: Vec<Offered>,
) -> Vec<Taking> {
    let here: BTreeSet<GlobalId> = globals.iter().copied().collect();
    let mut claimed: BTreeSet<GlobalId> = BTreeSet::new();
    let mut chosen: Vec<Left> = Vec::new();
    for offer in offered {
        let Offered {
            globals: members,
            payload,
            mut relocate,
        } = offer;
        let Some(left) = Left::from_bytes(&payload).and_then(|left| left.relocate(&mut *relocate))
        else {
            continue;
        };
        let given: BTreeSet<GlobalId> = members.iter().copied().collect();
        let kept: BTreeSet<GlobalId> = left.members.iter().map(|member| member.global).collect();
        let cycle: BTreeSet<GlobalId> = members
            .first()
            .map(|first| cycles.cycle(*first).iter().copied().collect())
            .unwrap_or_default();
        let free = |id: &GlobalId| {
            here.contains(id)
                && !taken.contains(id)
                && !claimed.contains(id)
                && !refusals.iter().any(|refusal| refusal.global == *id)
        };
        let fits = !given.is_empty()
            && given.len() == left.members.len()
            && given == kept
            && given == cycle
            && given.iter().all(free)
            && left
                .members
                .iter()
                .all(|member| member.main == kernel.is_main(member.global))
            && left.holds(kernel.info);
        if fits {
            claimed.extend(given);
            chosen.push(left);
        }
    }
    // A verdict that depends on one dropped is dropped too, until none is.
    loop {
        let standing: BTreeSet<GlobalId> = chosen.iter().flat_map(Left::globals).collect();
        let before = chosen.len();
        chosen.retain(|left| {
            left.depends
                .iter()
                .all(|id| taken.contains(id) || standing.contains(id))
        });
        if chosen.len() == before {
            break;
        }
    }
    chosen.into_iter().map(|left| Taking { left }).collect()
}

/// What was checked and accepted in one module: one for each cycle of
/// `cycles`, or global in no cycle, whose members were all checked here, in
/// both parts, and none refused, in the order of `globals`.
///
/// # Cost
///
/// For each cycle, the union of what its parts read.
///
/// # Called by
///
/// [`crate::Checking::module_offered`].
pub(crate) fn accepted<S: Terms>(
    kernel: &Kernel<'_, S>,
    cycles: &Cycles,
    globals: &[GlobalId],
    refusals: &[Refusal],
    runs: &BTreeMap<GlobalId, Runs>,
) -> Vec<Accepted> {
    let mut seen: BTreeSet<GlobalId> = BTreeSet::new();
    let mut found = Vec::new();
    for &id in globals {
        if seen.contains(&id) {
            continue;
        }
        let unit: Vec<GlobalId> = match cycles.cycle(id) {
            [] => vec![id],
            cycle => cycle.to_vec(),
        };
        seen.extend(unit.iter().copied());
        if let Some(accepted) = accept(kernel, &unit, refusals, runs) {
            found.push(accepted);
        }
    }
    found
}

/// What one cycle, `unit`, left and read, when it can be kept.
fn accept<S: Terms>(
    kernel: &Kernel<'_, S>,
    unit: &[GlobalId],
    refusals: &[Refusal],
    runs: &BTreeMap<GlobalId, Runs>,
) -> Option<Accepted> {
    if unit
        .iter()
        .any(|id| refusals.iter().any(|refusal| refusal.global == *id))
    {
        return None;
    }
    let mut parts: Vec<(GlobalId, &Run, &Run)> = Vec::with_capacity(unit.len());
    for id in unit {
        let runs = runs.get(id)?;
        parts.push((*id, runs.typing.as_ref()?, runs.rest.as_ref()?));
    }
    let mut members = Vec::with_capacity(parts.len());
    let mut depends: BTreeSet<GlobalId> = BTreeSet::new();
    let mut typed_here: BTreeSet<GlobalId> = BTreeSet::new();
    for (id, typing, rest) in &parts {
        let named = |named: crate::level::Named| match named {
            crate::level::Named::Lowest => None,
            crate::level::Named::At(level) => Some(level),
        };
        let mut derived: Vec<(Option<LevelId>, Option<LevelId>, u32)> = kernel
            .levels
            .derived(*id)
            .iter()
            .map(|edge| (named(edge.from), named(edge.to), edge.steps))
            .collect();
        derived.sort_unstable();
        derived.dedup();
        members.push(Member {
            global: *id,
            main: kernel.is_main(*id),
            derived,
        });
        for run in [*typing, *rest] {
            depends.extend(run.depends.iter().copied());
            typed_here.extend(run.typed_here.iter().copied());
        }
    }
    let depends: Vec<GlobalId> = depends
        .into_iter()
        .filter(|id| !unit.contains(id) && !typed_here.contains(id))
        .collect();
    let reads = Packed::union(
        parts
            .iter()
            .flat_map(|(_, typing, rest)| [&typing.reads, &rest.reads]),
    );
    let left = Left {
        members,
        depends,
        answers: answers_of(kernel.info, &reads),
    };
    Some(Accepted {
        globals: unit.to_vec(),
        reads,
        payload: Box::new(move |map: &mut dyn Relocate| left.relocate(map)?.to_bytes()),
    })
}

#[cfg(test)]
mod tests {
    use lus_core::testing::Same;

    use super::*;
    use lus_term::ids::{LevelId, Origin};

    /// A map that moves every id but the global it keeps out.
    struct Without(GlobalId);

    impl Relocate for Without {
        fn global(&mut self, id: GlobalId) -> Option<GlobalId> {
            (id != self.0).then_some(GlobalId::new(id.index() + 10))
        }
        fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
            Some(TypeConId::new(id.index() + 10))
        }
        fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
            Some(CtorId::new(id.index() + 10))
        }
        fn level(&mut self, id: LevelId) -> Option<LevelId> {
            Some(LevelId::new(id.index() + 10))
        }
        fn term(&mut self, id: lus_term::ids::TermId) -> Option<lus_term::ids::TermId> {
            Some(id)
        }
        fn telescope(
            &mut self,
            id: lus_term::ids::TelescopeId,
        ) -> Option<lus_term::ids::TelescopeId> {
            Some(id)
        }
        fn let_id(&mut self, id: lus_term::ids::LetId) -> Option<lus_term::ids::LetId> {
            Some(id)
        }
        fn match_id(&mut self, id: lus_term::ids::MatchId) -> Option<lus_term::ids::MatchId> {
            Some(id)
        }
        fn fix(&mut self, id: lus_term::ids::FixId) -> Option<lus_term::ids::FixId> {
            Some(id)
        }
        fn decided(&mut self, id: lus_term::ids::DecidedId) -> Option<lus_term::ids::DecidedId> {
            Some(id)
        }
    }

    /// A share of every kind: two members, a dependency, and an answer of
    /// each kind.
    fn sample() -> Left {
        let (one, two) = (GlobalId::new(1), GlobalId::new(2));
        Left {
            members: vec![
                Member {
                    global: one,
                    main: false,
                    derived: vec![(None, Some(LevelId::new(3)), 1)],
                },
                Member {
                    global: two,
                    main: true,
                    derived: Vec::new(),
                },
            ],
            depends: vec![GlobalId::new(0)],
            answers: vec![
                Answer::Ctor {
                    id: CtorId::new(3),
                    fields: Some(vec![true, false]),
                },
                Answer::Former {
                    id: TypeConId::new(4),
                    params: None,
                },
            ],
        }
    }

    #[test]
    fn a_share_reads_back_as_it_was_written() {
        let left = sample();
        let bytes = left.to_bytes().expect("a share is written");
        assert_eq!(Left::from_bytes(&bytes), Some(left));
    }

    #[test]
    fn bytes_cut_short_or_with_more_after_are_not_a_share() {
        let bytes = sample().to_bytes().expect("a share is written");
        assert_eq!(Left::from_bytes(&bytes[..bytes.len() - 1]), None);
        let mut longer = bytes.clone();
        longer.push(0);
        assert_eq!(Left::from_bytes(&longer), None);
    }

    #[test]
    fn a_map_that_moves_nothing_keeps_the_share() {
        let left = sample();
        assert_eq!(left.relocate(&mut Same), Some(left));
    }

    #[test]
    fn every_id_moves() {
        let moved = sample()
            .relocate(&mut Without(GlobalId::new(99)))
            .expect("every id moves");
        assert_eq!(moved.globals(), vec![GlobalId::new(11), GlobalId::new(12)]);
        assert_eq!(moved.depends, vec![GlobalId::new(10)]);
        assert_eq!(
            moved.answers[0],
            Answer::Ctor {
                id: CtorId::new(13),
                fields: Some(vec![true, false]),
            }
        );
    }

    #[test]
    fn a_share_that_names_an_id_that_does_not_move_is_not_moved() {
        // The dependency does not move.
        assert_eq!(sample().relocate(&mut Without(GlobalId::new(0))), None);
        // A member does not move.
        assert_eq!(sample().relocate(&mut Without(GlobalId::new(2))), None);
    }

    #[test]
    fn a_share_holds_only_while_the_answers_it_read_are_the_same() {
        let left = sample();
        let mut info = CheckInfo {
            code_only: vec![Vec::new(), Vec::new(), Vec::new(), vec![true, false]],
            ..CheckInfo::default()
        };
        assert!(left.holds(&info));
        info.code_only[3] = vec![true, true];
        assert!(!left.holds(&info));
        info.code_only[3] = vec![true, false];
        info.positive_params = vec![Vec::new(); 5];
        // The former had no entry, and has one now.
        assert!(!left.holds(&info));
    }

    /// A program of three declarations with no body, each a cycle of one,
    /// and the globals.
    fn three() -> (crate::testing::Program, Vec<GlobalId>) {
        use lus_term::signature::{GlobalDecl, GlobalKind};
        use lus_term::term::{SortClass, Term, Unfold};
        let mut program = crate::testing::Program::new();
        let ty = program
            .store
            .add(Term::Sort(LevelId::new(0), SortClass::Any), Origin::CHECKER);
        let globals = (0..3)
            .map(|name| {
                program.signature.add_global(GlobalDecl::new(
                    lus_term::ids::Name(name),
                    ty,
                    None,
                    Unfold::Transparent,
                    GlobalKind::Extern,
                ))
            })
            .collect();
        (program, globals)
    }

    /// What the check of `members` left: no constraint, and what it read.
    fn left_of(members: &[GlobalId], depends: &[GlobalId], answers: Vec<Answer>) -> Left {
        Left {
            members: members
                .iter()
                .map(|global| Member {
                    global: *global,
                    main: false,
                    derived: Vec::new(),
                })
                .collect(),
            depends: depends.to_vec(),
            answers,
        }
    }

    /// The globals of each verdict `choose` takes of `offers`, beside
    /// `refusals`.
    fn chosen(
        program: &crate::testing::Program,
        globals: &[GlobalId],
        refusals: &[Refusal],
        offers: &[Left],
    ) -> Vec<Vec<GlobalId>> {
        let kernel = program.kernel();
        let cycles = Cycles::of(&kernel, globals).expect("declarations have cycles");
        let offered = offers
            .iter()
            .map(|left| Offered {
                globals: left.globals(),
                payload: left.to_bytes().expect("a share is written"),
                relocate: Box::new(Same),
            })
            .collect();
        choose(
            &kernel,
            &cycles,
            globals,
            refusals,
            &BTreeSet::new(),
            offered,
        )
        .iter()
        .map(Taking::globals)
        .collect()
    }

    #[test]
    fn a_verdict_that_reads_as_it_was_is_taken() {
        let (program, g) = three();
        let offers = [
            left_of(&[g[0]], &[], Vec::new()),
            left_of(&[g[1]], &[g[0]], Vec::new()),
        ];
        assert_eq!(
            chosen(&program, &g, &[], &offers),
            vec![vec![g[0]], vec![g[1]]]
        );
    }

    #[test]
    fn a_verdict_whose_answer_of_the_checker_changed_is_refused() {
        let (mut program, g) = three();
        let read = Answer::Ctor {
            id: CtorId::new(0),
            fields: Some(vec![true]),
        };
        let offers = [
            left_of(&[g[0]], &[], vec![read]),
            left_of(&[g[1]], &[], Vec::new()),
        ];
        // The checker has no entry for the constructor now.
        assert_eq!(chosen(&program, &g, &[], &offers), vec![vec![g[1]]]);
        program.info.code_only = vec![vec![false]];
        assert_eq!(chosen(&program, &g, &[], &offers), vec![vec![g[1]]]);
        program.info.code_only = vec![vec![true]];
        assert_eq!(
            chosen(&program, &g, &[], &offers),
            vec![vec![g[0]], vec![g[1]]]
        );
    }

    #[test]
    fn a_verdict_whose_dependency_is_dropped_is_dropped_too() {
        let (program, g) = three();
        // The first is not offered: the second depends on it, the third on
        // the second.
        let offers = [
            left_of(&[g[1]], &[g[0]], Vec::new()),
            left_of(&[g[2]], &[g[1]], Vec::new()),
        ];
        assert!(chosen(&program, &g, &[], &offers).is_empty());
    }

    #[test]
    fn a_verdict_for_another_cycle_is_refused() {
        let (program, g) = three();
        // Each declaration is a cycle of its own, not one of two.
        let offers = [left_of(&[g[0], g[1]], &[], Vec::new())];
        assert!(chosen(&program, &g, &[], &offers).is_empty());
        // Nor is a verdict taken for the globals it does not name.
        let mut renamed = left_of(&[g[2]], &[], Vec::new());
        renamed.members[0].global = g[1];
        let offered = Offered {
            globals: vec![g[2]],
            payload: renamed.to_bytes().expect("a share is written"),
            relocate: Box::new(Same),
        };
        let kernel = program.kernel();
        let cycles = Cycles::of(&kernel, &g).expect("declarations have cycles");
        assert!(choose(&kernel, &cycles, &g, &[], &BTreeSet::new(), vec![offered]).is_empty());
    }

    #[test]
    fn a_verdict_beside_a_refusal_of_its_global_is_refused() {
        let (program, g) = three();
        let refusal = Refusal {
            origin: Origin::CHECKER,
            global: g[0],
            why: crate::Why::Malformed,
            error: None,
        };
        let offers = [
            left_of(&[g[0]], &[], Vec::new()),
            left_of(&[g[1]], &[], Vec::new()),
        ];
        assert_eq!(chosen(&program, &g, &[refusal], &offers), vec![vec![g[1]]]);
    }

    #[test]
    fn a_verdict_of_main_for_a_global_that_is_not_main_is_refused() {
        let (program, g) = three();
        let mut left = left_of(&[g[0]], &[], Vec::new());
        left.members[0].main = true;
        assert!(chosen(&program, &g, &[], &[left]).is_empty());
    }
}
