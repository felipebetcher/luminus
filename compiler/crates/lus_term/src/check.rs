//! What the passes of the checker inferred about a run, which the kernel
//! checks and the backend reads. The passes are `lus_core::check`.

use crate::ids::{FixId, GlobalId, Mark, Origin};

/// What the passes inferred about a run. Each list is indexed by the id its
/// comment names, and a pass grows it to the ids it has seen.
///
/// # Invariants
///
/// Each list is indexed by an id of the program and may be shorter than the
/// number of ids until a pass grows it; a pass never shrinks a list.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct CheckInfo {
    /// The class of each `Let`, by `LetId`, as the mark it stands for: the
    /// class of its type, and `linear` for a binding of class `ghost` whose value may
    /// not end, which runs all the same (`lang.md` 2.8).
    pub let_marks: Vec<Mark>,
    /// The classes of the state of each loop, by `FixId`, as the marks they
    /// stand for. Empty for a function.
    pub loop_marks: Vec<Vec<Mark>>,
    /// The kind of each global, by `GlobalId`: whether it only works erased,
    /// is tracked, or runs (`lang.md` 1.2).
    pub erased: Vec<Kind>,
    /// Whether each global may not end, by `GlobalId`.
    pub may_not_end: Vec<bool>,
    /// Whether each global is a record that holds what may not end, by
    /// `GlobalId`: a constructor applied or a tuple, through the globals it
    /// is an alias of, with a field that names a definition that may not
    /// end or holds another such record (`lang.md` 2.8). Bit
    /// [`HOLDS_ALL`] counts every field; bit [`HOLDS_ENDING`] leaves out
    /// the fields only code that runs calls. A global the table does not
    /// reach holds nothing.
    pub holds_endless: Vec<u8>,
    /// For each constructor, by `CtorId`, whether each of its fields is
    /// declared of a function type that runs and takes or gives a value used
    /// once: only code that runs calls through it (rule 6 of `lang.md` 1.3),
    /// so a definition that may not end held there never runs where code
    /// has to end (`lang.md` 2.8). A constructor the table does not reach
    /// has no such field.
    pub code_only: Vec<Vec<bool>>,
    /// For each type former, by `TypeConId`, whether each of its parameters is
    /// only used strictly positively.
    pub positive_params: Vec<Vec<bool>>,
    /// What the checker gives the kernel of each global, by `GlobalId`, so
    /// that the kernel checks its tables and searches nothing
    /// (`compiler.md` 3.4). A global the list does not reach has none.
    pub certificates: Vec<Certificates>,
    /// The same for each local function or loop, by `FixId`.
    pub fix_certificates: Vec<FixCertificates>,
    /// For each definition that runs, by `GlobalId`, the sets of its `Type`
    /// binders that, all given types of class `ghost`, erase a value its body
    /// reads or matches on in the program, through the calls it makes too
    /// (`lang.md` 5, LUS6008). Each set is minimal. A call that gives every
    /// binder of one set such a type is refused. A definition the table does
    /// not reach has none.
    pub held: Vec<Vec<Held>>,
}

/// A set of `Type` binders of a definition that, all given types of class
/// `ghost` at an instance, erase what the body reads or matches on there
/// (`lang.md` 5).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Held {
    /// The places of the binders in the definition's signature, counted
    /// from zero, in order.
    pub binders: Vec<u32>,
    /// Where the read or the `match` stands, in this definition or in one
    /// it calls.
    pub origin: Origin,
    /// True for a `match` that reads a tag, false for a read.
    pub matched: bool,
}

/// What the checker gives the kernel of one global (`compiler.md` 3.4).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Certificates {
    /// The rank of each entry of the least tables that says yes.
    pub ranks: Ranks,
    /// The positions of the parameters the global recurses on, in
    /// lexicographic order (`lang.md` 2.8). Empty when it calls no member of
    /// its cycle, or is `unbounded`.
    pub decreasing: Vec<u32>,
    /// For a global that calls itself and gives a type, whether each of its
    /// parameters is used positively (`lang.md` 2.4). Empty reads as none.
    pub polarity: Vec<bool>,
    /// For a function, what is known of each of its binders for what the
    /// optimizer is told (`lang.md` 5), in order. Empty reads as nothing
    /// known of any.
    pub alias: Vec<Alias>,
}

lus_image::image_struct!(Certificates {
    ranks,
    decreasing,
    polarity,
    alias
});

/// What is known of one binder of a function for what the optimizer is told
/// (`lang.md` 5), and the rank of that answer among those of its cycle: an
/// answer rests only on answers of lower rank in its cycle (`compiler.md`
/// 3.4).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Alias {
    /// The binder's summary, when every use of the cells behind it goes
    /// through it; nothing otherwise.
    pub faithful: Option<Faithful>,
    /// Its rank.
    pub rank: u32,
}

lus_image::image_struct!(Alias { faithful, rank });

/// What the optimizer may be told of one binder of a function (`lang.md` 5).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Told {
    /// The function holds an access to a cell behind the address, and every
    /// use of those cells goes through the address.
    pub noalias: bool,
    /// And nothing writes through the address.
    pub readonly: bool,
    /// And one of the accesses is to the cell of the address itself, which
    /// is then there from entry to exit.
    pub held: bool,
}

impl Alias {
    /// What the optimizer may be told of the binder.
    pub fn told(&self) -> Told {
        let Some(faithful) = &self.faithful else {
            return Told::default();
        };
        let noalias = !faithful.tokens.is_empty();
        Told {
            noalias,
            readonly: noalias && !faithful.writes,
            held: noalias && faithful.exact,
        }
    }
}

/// What a binder of type `Pointer(T)` that every use of its cells goes
/// through gives its callers (`lang.md` 5).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Faithful {
    /// The places of the binders that are its tokens.
    pub tokens: Vec<u32>,
    /// One of them is an access at the binder itself.
    pub exact: bool,
    /// A token of it is written through.
    pub writes: bool,
    /// What the result is, with the binder as the address.
    pub result: Shape,
}

lus_image::image_struct!(Faithful {
    tokens,
    exact,
    writes,
    result
});

/// What a result is for one address.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum Shape {
    /// Nothing of the address is in it.
    #[default]
    Clean,
    /// An address made from it.
    Address,
    /// A token of it.
    Token,
    /// A tuple, field by field.
    Tuple(Vec<Shape>),
}

lus_image::image_enum!(Shape {
    0 = Clean,
    1 = Address,
    2 = Token,
    3 = Tuple(fields)
});

/// What the checker gives the kernel of one local function or loop.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct FixCertificates {
    /// As [`Certificates::decreasing`], over the binders of the `Fix`.
    pub decreasing: Vec<u32>,
    /// As [`Certificates::polarity`], over the binders of the `Fix`.
    pub polarity: Vec<bool>,
}

lus_image::image_struct!(FixCertificates {
    decreasing,
    polarity
});

/// The rank of a global in each least table whose entry for it says yes:
/// what the entry rests on in its own cycle has a lower rank
/// (`compiler.md` 3.4). Zero for an entry that says no.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Ranks {
    /// In the table of what may not end.
    pub may_not_end: u32,
    /// In the table of records that hold it, every field counted
    /// ([`HOLDS_ALL`]).
    pub holds_all: u32,
    /// In the same, the fields only code that runs calls left out
    /// ([`HOLDS_ENDING`]).
    pub holds_ending: u32,
    /// In the table of actions.
    pub action: u32,
}

lus_image::image_struct!(Ranks {
    may_not_end,
    holds_all,
    holds_ending,
    action
});

/// The bit of [`CheckInfo::holds_endless`] that counts every field of a
/// record: what mentions the record may run any of them where code runs.
pub const HOLDS_ALL: u8 = 1;

/// The bit of [`CheckInfo::holds_endless`] that leaves out the fields only
/// code that runs calls: what an erased position or a `constant` reads.
pub const HOLDS_ENDING: u8 = 2;

impl CheckInfo {
    /// The hash of what the tables say of the global `id`: its kind,
    /// whether it may not end, what record of it holds what may not end,
    /// each with whether the table reaches it, and its sets of `held`. Two
    /// runs whose tables say the same of a global give it the same hash,
    /// whatever its id.
    ///
    /// # Cost
    ///
    /// Four lookups and one hash of a few bytes and of the sets of `held`.
    pub fn global_hash(&self, id: GlobalId) -> lus_image::hash::Hash {
        let at = id.index() as usize;
        let mut hasher = lus_image::hash::Hasher::new("luminus cache 1 info");
        match self.erased.get(at) {
            None => hasher.u8(0),
            Some(Kind::Runs) => hasher.u8(1),
            Some(Kind::Tracked) => hasher.u8(2),
            Some(Kind::Erased) => hasher.u8(3),
        };
        match self.may_not_end.get(at) {
            None => hasher.u8(0),
            Some(false) => hasher.u8(1),
            Some(true) => hasher.u8(2),
        };
        match self.holds_endless.get(at) {
            None => hasher.u8(0),
            Some(bits) => hasher.u8(bits.saturating_add(1)),
        };
        if let Some(given) = self.certificates.get(at) {
            let ranks = given.ranks;
            hasher.u32(ranks.may_not_end).u32(ranks.holds_all);
            hasher.u32(ranks.holds_ending).u32(ranks.action);
            hasher.u32(given.decreasing.len() as u32);
            for place in &given.decreasing {
                hasher.u32(*place);
            }
            hasher.u32(given.polarity.len() as u32);
            for flag in &given.polarity {
                hasher.u8(u8::from(*flag));
            }
            let mut alias = lus_image::Writer::new();
            lus_image::Image::put(&given.alias, &mut alias);
            hasher.sized(&alias.finish().unwrap_or_default());
        }
        // What a caller is refused by: the sets, not where they stand.
        let held = self.held.get(at).map_or(&[][..], Vec::as_slice);
        hasher.u64(held.len() as u64);
        for set in held {
            hasher.u64(set.binders.len() as u64);
            for place in &set.binders {
                hasher.u64(u64::from(*place));
            }
            hasher.u8(u8::from(set.matched));
        }
        hasher.finish_hash()
    }

    /// The certificates of the global `id`, none past the end of the list.
    pub fn of_global(&self, id: GlobalId) -> Certificates {
        self.certificates
            .get(id.index() as usize)
            .cloned()
            .unwrap_or_default()
    }

    /// What the optimizer may be told of each binder of the function `id`,
    /// in order; nothing when the table says nothing of it.
    pub fn told(&self, id: GlobalId) -> Vec<Told> {
        self.certificates
            .get(id.index() as usize)
            .map(|given| given.alias.iter().map(Alias::told).collect())
            .unwrap_or_default()
    }

    /// The certificates of the global `id`, the list grown to reach it.
    pub fn of_global_mut(&mut self, id: GlobalId) -> &mut Certificates {
        let at = id.index() as usize;
        if self.certificates.len() <= at {
            self.certificates
                .resize(at.saturating_add(1), Certificates::default());
        }
        &mut self.certificates[at]
    }

    /// The certificates of the local function or loop `id`, none past the
    /// end of the list.
    pub fn of_fix(&self, id: FixId) -> FixCertificates {
        self.fix_certificates
            .get(id.index() as usize)
            .cloned()
            .unwrap_or_default()
    }

    /// The certificates of the local function or loop `id`, the list grown
    /// to reach it.
    pub fn of_fix_mut(&mut self, id: FixId) -> &mut FixCertificates {
        let at = id.index() as usize;
        if self.fix_certificates.len() <= at {
            self.fix_certificates
                .resize(at.saturating_add(1), FixCertificates::default());
        }
        &mut self.fix_certificates[at]
    }
}

/// The three kinds of a definition (`lang.md` 1.2).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Kind {
    /// It runs: it has code, and its uses are counted.
    #[default]
    Runs,
    /// It is tracked: it emits no code and counts its tokens.
    Tracked,
    /// It is erased: it only works erased, and counts nothing.
    Erased,
}

lus_image::image_enum!(Kind { 0 = Runs, 1 = Tracked, 2 = Erased });
