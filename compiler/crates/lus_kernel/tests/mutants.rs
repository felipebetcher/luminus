//! Mutants of every checked program of the corpus. Each mutant is one small
//! change to the core or to the answers of the checker, made on a copy. The
//! kernel is asked about each one.
//!
//! A mutant the kernel accepts may be another program that is just as well
//! typed, so the mutations come in two classes. A mutation that must be
//! refused breaks a rule the kernel checks, and a mutant of it that passes is
//! a failure. A mutation that may be accepted is only counted: refused,
//! accepted and convertible with the original, or accepted and different.
//! The table is printed with `--nocapture`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use lus_core::check::CheckInfo;
use lus_core::ids::{
    CertificateId, CtorId, DecidedId, FixId, GlobalId, Ix, Lvl, Mark, Name, TelescopeId, TermId,
    TypeConId,
};
use lus_core::signature::{GlobalDecl, Signature};
use lus_core::store::TermStore;
use lus_core::term::{Binder, FixKind, SOME_VALUE, Term, Unfold, Written};
use lus_core::testing::Builder;
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Kernel;
use lus_kernel::conv::conv;
use lus_kernel::eval::eval;
use lus_kernel::value::Env;

#[allow(dead_code)]
#[path = "refuse/fixture.rs"]
mod fixture;

#[allow(dead_code)]
#[path = "refuse/tokens.rs"]
mod tokens;

#[allow(dead_code)]
#[path = "refuse/forms.rs"]
mod forms;

// ---- the mutations ------------------------------------------------------------

/// Whether a mutation breaks a rule the kernel checks.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Class {
    /// Every mutant of it is refused.
    MustRefuse,
    /// A mutant of it may be another well-typed program.
    MayAccept,
}

/// One kind of change.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Mutation {
    DropBranch,
    OneToZero,
    LetToZero,
    LoopToZero,
    OpaqueToTransparent,
    DropPositive,
    MayNotEndFalse,
    DropHypothesisOfBranch,
    /// A branch whose unification solved every equation given the `Eq` of
    /// each index in place of the `Eq` of the scrutinee and its
    /// constructor (`lang.md` 2.6).
    IndexEquationsForSolved,
    SwapArgs,
    OtherBranchBody,
    OtherCertificate,
    DropHypothesis,
    NatSucc,
    OtherVar,
    MarkUp,
    TransparentToOpaque,
    /// The two sides of a hypothesis of a branch swapped. A branch refines a
    /// scrutinee that is a name to its constructor, and there the two sides
    /// are one value, so it is the same equation.
    EquationReversed,
    /// A write of a cell moved to where a reader of it, used later, is still
    /// alive (`lang.md` 4.6). No program of the corpus lends a cell yet, so
    /// the mutant is made by hand from a program that does.
    WriteUnderLend,
    /// The twin bound after an operation on a cell kept as a plain erased
    /// binding: the cell keeps the twin it had before the operation
    /// (`lang.md` 2.10).
    DropTwinRebind,
    /// A twin of a linear content bound to `.Uninit`: the content would be
    /// lost unseen (`lang.md` 2.10). The corpus holds no twin of a linear
    /// content, so the mutant is made by hand.
    TwinToUninit,
    /// A twin bound to `.Uninit` in place of what it holds. For a copyable
    /// content that is the forget, which the rules allow (`lang.md` 2.10).
    ForgetMany,
    /// A used binder written `tracked` written `0`: the tokens it owns would
    /// only be mentioned (`lang.md` 1.2).
    TrackedToZero,
    /// A binder written `tracked` with nothing written: it would be held as
    /// its type says. No mark makes a token `*`, so this is the one way to
    /// take a token out of the count from the term (`lang.md` 1.2).
    TrackedToMany,
    /// A token used again after the call that took it (`lang.md` 1.1). The
    /// corpus holds no token yet, so the mutant is made by hand.
    TokenUsedAgain,
    /// A piece of a mend swapped for an access to the same field at another
    /// part than the shell has (`lang.md` 2.10). The corpus cuts no record
    /// yet, so the mutant is made by hand, as the two after it are.
    MendOtherPart,
    /// A piece of a mend replaced by the access of another field.
    MendOtherField,
    /// The frame mark of one cell given to the end of another.
    EndOtherFrame,
}

const ALL: [Mutation; 28] = [
    Mutation::DropBranch,
    Mutation::OneToZero,
    Mutation::LetToZero,
    Mutation::LoopToZero,
    Mutation::OpaqueToTransparent,
    Mutation::DropPositive,
    Mutation::MayNotEndFalse,
    Mutation::DropHypothesisOfBranch,
    Mutation::IndexEquationsForSolved,
    Mutation::SwapArgs,
    Mutation::OtherBranchBody,
    Mutation::OtherCertificate,
    Mutation::DropHypothesis,
    Mutation::NatSucc,
    Mutation::OtherVar,
    Mutation::MarkUp,
    Mutation::TransparentToOpaque,
    Mutation::EquationReversed,
    Mutation::WriteUnderLend,
    Mutation::DropTwinRebind,
    Mutation::TwinToUninit,
    Mutation::ForgetMany,
    Mutation::TrackedToZero,
    Mutation::TrackedToMany,
    Mutation::TokenUsedAgain,
    Mutation::MendOtherPart,
    Mutation::MendOtherField,
    Mutation::EndOtherFrame,
];

impl Mutation {
    fn class(self) -> Class {
        match self {
            Mutation::DropBranch
            | Mutation::OneToZero
            | Mutation::LetToZero
            | Mutation::LoopToZero
            | Mutation::OpaqueToTransparent
            | Mutation::DropPositive
            | Mutation::MayNotEndFalse
            | Mutation::DropHypothesisOfBranch
            | Mutation::IndexEquationsForSolved
            | Mutation::WriteUnderLend
            | Mutation::DropTwinRebind
            | Mutation::TwinToUninit
            | Mutation::TrackedToZero
            | Mutation::TrackedToMany
            | Mutation::TokenUsedAgain
            | Mutation::MendOtherPart
            | Mutation::MendOtherField
            | Mutation::EndOtherFrame => Class::MustRefuse,
            Mutation::SwapArgs
            | Mutation::OtherBranchBody
            | Mutation::OtherCertificate
            | Mutation::DropHypothesis
            | Mutation::NatSucc
            | Mutation::OtherVar
            | Mutation::MarkUp
            | Mutation::TransparentToOpaque
            | Mutation::EquationReversed
            | Mutation::ForgetMany => Class::MayAccept,
        }
    }

    fn text(self) -> &'static str {
        match self {
            Mutation::DropBranch => "drop a branch",
            Mutation::OneToZero => "a used `1` binder at `0`",
            Mutation::LetToZero => "a used binding at `0`",
            Mutation::LoopToZero => "a used loop state at `0`",
            Mutation::OpaqueToTransparent => "an opaque loop transparent",
            Mutation::DropPositive => "drop a positive parameter",
            Mutation::MayNotEndFalse => "an unbounded loop said to end",
            Mutation::DropHypothesisOfBranch => "drop a hypothesis of a branch",
            Mutation::IndexEquationsForSolved => "a solved branch given its index equations",
            Mutation::SwapArgs => "swap two arguments",
            Mutation::OtherBranchBody => "another branch's body",
            Mutation::OtherCertificate => "another hole's certificate",
            Mutation::DropHypothesis => "drop a hypothesis",
            Mutation::NatSucc => "a literal's successor",
            Mutation::OtherVar => "another variable of the type",
            Mutation::MarkUp => "a mark upward",
            Mutation::TransparentToOpaque => "a transparent loop opaque",
            Mutation::EquationReversed => "a branch's equation reversed",
            Mutation::WriteUnderLend => "a write under a live reader",
            Mutation::DropTwinRebind => "a twin not bound again after its operation",
            Mutation::TwinToUninit => "a twin of a linear content bound to `.Uninit`",
            Mutation::ForgetMany => "a twin bound to `.Uninit`",
            Mutation::TrackedToZero => "a used `tracked` binder at `0`",
            Mutation::TrackedToMany => "a `tracked` binder at `*`",
            Mutation::TokenUsedAgain => "an old token used again",
            Mutation::MendOtherPart => "a piece of a mend at another part",
            Mutation::MendOtherField => "a piece of a mend from another field",
            Mutation::EndOtherFrame => "the frame mark of another cell at an end",
        }
    }
}

// ---- the place of a term --------------------------------------------------------

/// Which part of its holder a term is.
#[derive(Clone, Copy, Debug)]
enum Slot {
    Head,
    Arg(usize),
    Binder(usize),
    Body,
    TupleTy,
    Field(usize),
    Base,
    LetTy,
    LetValue,
    LetBody,
    Scrutinee,
    Motive,
    /// The type of a hypothesis of a branch: the branch, then the hypothesis.
    Hypothesis(usize, usize),
    Branch(usize),
    Default,
    FixResult,
    FixBody,
}

/// The holders of a term from the body of its global down, each with the
/// slot the next one stands in.
type Path = Vec<(TermId, Slot)>;

/// A change to one program.
enum Edit {
    /// The node at the end of the path, the global's body when the path is
    /// empty, is replaced by a node made by `make`.
    Node {
        global: GlobalId,
        path: Path,
        at: TermId,
        make: Make,
    },
    /// Only the answers of the checker change, about what the node names.
    Info(Node, Box<dyn Fn(&mut CheckInfo)>),
}

/// How the new node of a `Node` edit is made from the old one.
#[derive(Clone, Copy, Debug)]
enum Make {
    DropBranch(usize),
    BinderMark(usize, Mark),
    Unfold(Unfold),
    SwapArgs(usize),
    BranchBody(usize, usize),
    Certificate(CertificateId),
    DropHypothesis(usize),
    DropBranchHypothesis(usize, usize),
    SwapEquation(usize, usize),
    IndexEquations(usize),
    NatSucc,
    Var(Ix),
    /// The binding of a twin kept, with no cell named.
    DropTwin,
    /// The binding of a twin given `.Uninit` of its content type.
    ToUninit(CtorId, TermId),
}

/// One mutant: its kind and its edit.
struct Mutant {
    mutation: Mutation,
    edit: Edit,
}

// ---- the corpus ---------------------------------------------------------------

/// One checked program: its core and answers, the globals the kernel accepts
/// in it, and those whose mutants are made here (each module is mutated in
/// the first program that holds it).
struct Program {
    store: TermStore,
    signature: Signature,
    info: CheckInfo,
    globals: Vec<GlobalId>,
    targets: Vec<GlobalId>,
    formers: Vec<TypeConId>,
    /// Who mentions each global and each type former.
    readers: BTreeMap<Node, Vec<Node>>,
    /// The text of each name, at its number: the kernel is told which one
    /// is `self`, the value of a some-type (`lang.md` 2.3).
    names: Vec<String>,
}

/// A global or a type former, as the check of a global reads it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Node {
    Global(GlobalId),
    Former(TypeConId),
}

/// Who mentions each global and each type former of a program, in its type,
/// its body, or the telescopes of a type former and its constructors.
fn readers_of(store: &TermStore, signature: &Signature) -> BTreeMap<Node, Vec<Node>> {
    let mut readers: BTreeMap<Node, Vec<Node>> = BTreeMap::new();
    let mut note = |reader: Node, found: lus_kernel::Mentions| {
        let read = found
            .globals
            .into_iter()
            .map(Node::Global)
            .chain(found.formers.into_iter().map(Node::Former));
        for node in read {
            readers.entry(node).or_default().push(reader);
        }
    };
    for index in 0..signature.global_count() {
        let id = GlobalId::new(index);
        note(Node::Global(id), lus_kernel::mentions(store, signature, id));
    }
    for index in 0..signature.type_con_count() {
        let id = TypeConId::new(index);
        note(
            Node::Former(id),
            lus_kernel::former_mentions(store, signature, id),
        );
    }
    readers
}

/// True of the name of the value of a some-type, `self`, among the names of
/// `texts`, each at its number (`lang.md` 2.3).
fn is_self(texts: &[String]) -> impl Fn(Name) -> bool + '_ {
    |name| {
        texts
            .get(name.0 as usize)
            .is_some_and(|text| text == SOME_VALUE)
    }
}

/// The text of each name a builder made, at its number.
fn names_of(builder: &Builder) -> Vec<String> {
    (0..)
        .map(|number| builder.text(Name(number)))
        .take_while(|text| text != "?")
        .collect()
}

impl Program {
    /// The globals of the program whose check may read `node`: itself, and
    /// those that reach it through what they mention, in the order of
    /// `globals`.
    fn checked_with(&self, node: Node) -> Vec<GlobalId> {
        let mut reached = BTreeSet::from([node]);
        let mut todo = vec![node];
        while let Some(at) = todo.pop() {
            for reader in self.readers.get(&at).into_iter().flatten() {
                if reached.insert(*reader) {
                    todo.push(*reader);
                }
            }
        }
        self.globals
            .iter()
            .copied()
            .filter(|id| reached.contains(&Node::Global(*id)))
            .collect()
    }
}

fn load_program(paths: &[PathBuf], seen: &mut BTreeSet<String>) -> Program {
    let repo = lus_testkit::repo_root();
    let roots = vec![
        (
            "std".to_string(),
            repo.join("std").to_string_lossy().into_owned(),
        ),
        (
            "examples".to_string(),
            repo.join("examples").to_string_lossy().into_owned(),
        ),
    ];
    let inputs: Vec<String> = paths
        .iter()
        .map(|path| path.to_string_lossy().into_owned())
        .collect();
    let mut session = load(&DiskFiles, &roots, &inputs);
    collect(&mut session);
    let mut run = lus_elab::elaborate(&session);
    let _ = lus_elab::passes::run(&mut run);
    let cx = run.ctx().cx();
    let store = cx.store().clone();
    let signature = cx.signature().clone();
    let info = run.check_info().clone();
    let names = run.ctx().name_texts().to_vec();
    let mut globals: Vec<GlobalId> = Vec::new();
    let mut targets = Vec::new();
    let mut formers = Vec::new();
    for declared in run.declared() {
        let path = session.path_of(declared.module).to_string();
        let fresh = seen.insert(path);
        for index in declared.globals.0..declared.globals.1 {
            globals.push(GlobalId::new(index));
            if fresh {
                targets.push(GlobalId::new(index));
            }
        }
        if fresh {
            formers.extend((declared.type_cons.0..declared.type_cons.1).map(TypeConId::new));
        }
    }
    // The globals the kernel refuses as they are (the faults of the
    // elaborator it has found) are left out, so that every mutant starts
    // from a program the kernel accepts.
    loop {
        match lus_kernel::check_named(&store, &signature, &info, &globals, &is_self(&names)) {
            Ok(()) => break,
            Err(refusals) => {
                let before = globals.len();
                globals.retain(|id| !refusals.iter().any(|refusal| refusal.global == *id));
                assert!(globals.len() < before, "{refusals:?}");
            }
        }
    }
    targets.retain(|id| globals.contains(id));
    let readers = readers_of(&store, &signature);
    Program {
        store,
        signature,
        info,
        globals,
        targets,
        formers,
        readers,
        names,
    }
}

/// Every run of the corpus, as `lus_cli/tests/kernel.rs` makes them.
fn corpus() -> Vec<Vec<PathBuf>> {
    let repo = lus_testkit::repo_root();
    let tests = repo.join("compiler").join("tests");
    let mut runs = vec![vec![repo.join("std"), repo.join("examples")]];
    let listed = |dir: PathBuf, file: Option<&str>| -> Vec<PathBuf> {
        let mut found: Vec<PathBuf> = std::fs::read_dir(&dir)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", dir.display()))
            .filter_map(Result::ok)
            .map(|entry| match file {
                Some(file) => entry.path().join(file),
                None => entry.path(),
            })
            .filter(|path| path.is_file() && path.extension().is_some_and(|ext| ext == "lus"))
            .collect();
        found.sort();
        found
    };
    for dir in [tests.join("build"), tests.join("holes").join("ok")] {
        runs.extend(
            listed(dir, Some("main.lus"))
                .into_iter()
                .map(|path| vec![path]),
        );
    }
    runs.extend(
        listed(tests.join("elab").join("ladder"), None)
            .into_iter()
            .map(|path| vec![path]),
    );
    runs
}

// ---- finding the places ----------------------------------------------------------

/// The parts of a term, each with its slot, how many binders it stands under,
/// and the types of those binders when known (`None` for a binder whose type
/// the walk does not follow).
fn parts(store: &TermStore, term: Term) -> Vec<(Slot, TermId, Vec<Option<TermId>>)> {
    let tel = |id: TelescopeId| store.telescope(id).unwrap_or(&[]).to_vec();
    let mut out = Vec::new();
    match term {
        Term::Pi(id, body, _) | Term::Lam(id, body) => {
            let binders = tel(id);
            let mut under = Vec::new();
            for (at, binder) in binders.iter().enumerate() {
                out.push((Slot::Binder(at), binder.ty, under.clone()));
                under.push(Some(binder.ty));
            }
            out.push((Slot::Body, body, under));
        }
        Term::TupleTy(id, _) => {
            let mut under = Vec::new();
            for (at, binder) in tel(id).iter().enumerate() {
                out.push((Slot::Binder(at), binder.ty, under.clone()));
                under.push(Some(binder.ty));
            }
        }
        Term::App(head, args) => {
            out.push((Slot::Head, head, Vec::new()));
            for (at, arg) in store.terms(args).iter().enumerate() {
                out.push((Slot::Arg(at), *arg, Vec::new()));
            }
        }
        Term::Tuple(ty, fields) => {
            out.push((Slot::TupleTy, ty, Vec::new()));
            for (at, field) in store.terms(fields).iter().enumerate() {
                out.push((Slot::Field(at), *field, Vec::new()));
            }
        }
        Term::Proj(base, _, _) => out.push((Slot::Base, base, Vec::new())),
        Term::Let(id) => {
            if let Some(data) = store.let_data(id) {
                out.push((Slot::LetTy, data.ty, Vec::new()));
                out.push((Slot::LetValue, data.value, Vec::new()));
                out.push((Slot::LetBody, data.body, vec![Some(data.ty)]));
            }
        }
        Term::Match(id) => {
            if let Some(data) = store.match_data(id) {
                out.push((Slot::Scrutinee, data.scrutinee, Vec::new()));
                out.push((Slot::Motive, data.motive, vec![None]));
                for (at, branch) in store.branches(data.branches).iter().enumerate() {
                    // The hypotheses stand after the fields, and the body
                    // after them (`lang.md` 2.6).
                    let mut under = vec![None; fields(store, branch)];
                    for (number, hypothesis) in tel(branch.hypotheses).iter().enumerate() {
                        out.push((Slot::Hypothesis(at, number), hypothesis.ty, under.clone()));
                        under.push(Some(hypothesis.ty));
                    }
                    out.push((Slot::Branch(at), branch.body, under));
                }
                if let Some(default) = data.default {
                    out.push((Slot::Default, default, Vec::new()));
                }
            }
        }
        Term::Fix(id) => {
            if let Some(data) = store.fix_data(id) {
                let mut under = Vec::new();
                for (at, binder) in tel(data.telescope).iter().enumerate() {
                    out.push((Slot::Binder(at), binder.ty, under.clone()));
                    under.push(Some(binder.ty));
                }
                out.push((Slot::FixResult, data.result, under.clone()));
                under.push(None);
                out.push((Slot::FixBody, data.body, under));
            }
        }
        // A decided hole is closed: its goal and hypotheses see no variable
        // of the scope around, and nothing in them is mutated but the hole
        // itself.
        _ => {}
    }
    out
}

/// How many variables a branch binds: the fields of its constructor, or one
/// for each name of the one branch of a tuple.
fn fields(store: &TermStore, branch: &lus_core::term::BranchData) -> usize {
    match branch.ctor {
        Some(ctor) => SIGNATURE.with(|signature| {
            signature
                .borrow()
                .as_ref()
                .and_then(|signature| signature.ctor(ctor))
                .map_or(0, |decl| store.telescope_len(decl.fields) as usize)
        }),
        None => store.names(branch.names).len(),
    }
}

thread_local! {
    /// The signature of the program being walked, which says how many fields
    /// each constructor has.
    static SIGNATURE: std::cell::RefCell<Option<Signature>> = const { std::cell::RefCell::new(None) };
}

/// True when `term` holds no variable at all, so that it reads the same at
/// any depth.
fn closed(store: &TermStore, term: TermId) -> bool {
    let mut todo = vec![term];
    let mut seen = BTreeSet::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(node) = store.term(at) else {
            return false;
        };
        match node {
            Term::Var(_) | Term::Meta(_) => return false,
            Term::Decided(_) => return false,
            _ => todo.extend(parts(store, node).into_iter().map(|(_, part, _)| part)),
        }
    }
    true
}

/// Two closed terms that are the same tree.
fn same_tree(store: &TermStore, left: TermId, right: TermId) -> bool {
    if left == right {
        return true;
    }
    let (Some(a), Some(b)) = (store.term(left), store.term(right)) else {
        return false;
    };
    let shallow = match (a, b) {
        (Term::Global(x), Term::Global(y)) => x == y,
        (Term::TypeCon(x), Term::TypeCon(y)) => x == y,
        (Term::Ctor(x), Term::Ctor(y)) => x == y,
        (Term::U64(x), Term::U64(y)) => x == y,
        (Term::Nat(x), Term::Nat(y)) => store.nat(x) == store.nat(y),
        (Term::App(..), Term::App(..)) => true,
        (Term::Sort(..), Term::Sort(..)) => true,
        _ => false,
    };
    if !shallow {
        return false;
    }
    let left_parts = parts(store, a);
    let right_parts = parts(store, b);
    left_parts.len() == right_parts.len()
        && left_parts
            .iter()
            .zip(&right_parts)
            .all(|((_, x, _), (_, y, _))| same_tree(store, *x, *y))
}

/// True when the variable bound `depth` binders above `term` occurs in it.
fn occurs(store: &TermStore, term: TermId, depth: u32) -> bool {
    let Some(node) = store.term(term) else {
        return false;
    };
    match node {
        Term::Var(ix) => ix.0 == depth,
        Term::Decided(_) => false,
        _ => parts(store, node)
            .into_iter()
            .any(|(_, part, under)| occurs(store, part, depth + under.len() as u32)),
    }
}

/// The walk that lists every place of every mutation in one global's body.
struct Finder<'p> {
    program: &'p Program,
    global: GlobalId,
    certificates: &'p [(DecidedId, CertificateId)],
    out: Vec<Mutant>,
}

impl Finder<'_> {
    fn node(&mut self, mutation: Mutation, path: &Path, at: TermId, make: Make) {
        self.out.push(Mutant {
            mutation,
            edit: Edit::Node {
                global: self.global,
                path: path.clone(),
                at,
                make,
            },
        });
    }

    fn info(&mut self, mutation: Mutation, change: impl Fn(&mut CheckInfo) + 'static) {
        self.out.push(Mutant {
            mutation,
            edit: Edit::Info(Node::Global(self.global), Box::new(change)),
        });
    }

    fn walk(&mut self, term: TermId, path: &mut Path, scope: &mut Vec<Option<TermId>>) {
        let store = &self.program.store;
        let Some(node) = store.term(term) else {
            return;
        };
        self.here(term, node, path, scope);
        for (slot, part, under) in parts(store, node) {
            let base = scope.len();
            scope.extend(under);
            path.push((term, slot));
            self.walk(part, path, scope);
            path.pop();
            scope.truncate(base);
        }
    }

    /// The mutations of the node itself.
    fn here(&mut self, term: TermId, node: Term, path: &Path, scope: &[Option<TermId>]) {
        let store = &self.program.store;
        let info = &self.program.info;
        if let Term::Let(id) = node
            && let Some(data) = store.let_data(id)
            && data.twin_of.is_some()
        {
            self.node(Mutation::DropTwinRebind, path, term, Make::DropTwin);
            if let Some(make) = to_uninit(&self.program.signature, store, data.ty) {
                self.node(Mutation::ForgetMany, path, term, make);
            }
        }
        match node {
            Term::Var(ix) => {
                let depth = scope.len();
                let mine = depth
                    .checked_sub(ix.0 as usize + 1)
                    .and_then(|at| scope.get(at).copied().flatten());
                if let Some(mine) = mine.filter(|ty| closed(store, *ty)) {
                    for (at, other) in scope.iter().enumerate() {
                        let other_ix = depth - 1 - at;
                        if other_ix == ix.0 as usize {
                            continue;
                        }
                        if let Some(other) = other
                            && closed(store, *other)
                            && same_tree(store, mine, *other)
                        {
                            let make = Make::Var(Ix(other_ix as u32));
                            self.node(Mutation::OtherVar, path, term, make);
                        }
                    }
                }
            }
            Term::App(_, args) => {
                let args = store.terms(args);
                for at in 1..args.len() {
                    if args[at - 1] != args[at] {
                        self.node(Mutation::SwapArgs, path, term, Make::SwapArgs(at - 1));
                    }
                }
            }
            Term::Nat(_) => self.node(Mutation::NatSucc, path, term, Make::NatSucc),
            Term::Lam(id, body) => {
                let binders = store.telescope(id).unwrap_or(&[]).to_vec();
                self.binders(term, path, &binders, |store, at| {
                    occurs(store, body, (binders.len() - 1 - at) as u32)
                });
            }
            Term::Let(id) => {
                if let Some(&mark) = info.let_marks.get(id.index() as usize) {
                    let index = id.index() as usize;
                    if mark != Mark::Erased {
                        self.info(Mutation::LetToZero, move |info| {
                            info.let_marks[index] = Mark::Erased;
                        });
                    }
                    if let Some(up) = upward(mark) {
                        self.info(Mutation::MarkUp, move |info| info.let_marks[index] = up);
                    }
                }
            }
            Term::Match(id) => {
                let Some(data) = store.match_data(id) else {
                    return;
                };
                let count = store.branches(data.branches).len();
                if data.default.is_none() {
                    for at in 0..count {
                        self.node(Mutation::DropBranch, path, term, Make::DropBranch(at));
                    }
                }
                for at in 0..count {
                    for other in 0..count {
                        if at != other {
                            let make = Make::BranchBody(at, other);
                            self.node(Mutation::OtherBranchBody, path, term, make);
                        }
                    }
                }
                for (at, branch) in store.branches(data.branches).iter().enumerate() {
                    if index_parts(store, branch).is_some() {
                        let make = Make::IndexEquations(at);
                        self.node(Mutation::IndexEquationsForSolved, path, term, make);
                    }
                    let hypotheses = store.telescope(branch.hypotheses).unwrap_or(&[]);
                    for (number, hypothesis) in hypotheses.iter().enumerate() {
                        let make = Make::DropBranchHypothesis(at, number);
                        self.node(Mutation::DropHypothesisOfBranch, path, term, make);
                        if equation(store, hypothesis.ty).is_some() {
                            let make = Make::SwapEquation(at, number);
                            self.node(Mutation::EquationReversed, path, term, make);
                        }
                    }
                }
            }
            Term::Fix(id) => {
                let Some(data) = store.fix_data(id) else {
                    return;
                };
                let (mutation, flipped) = match data.unfold {
                    Unfold::Opaque => (Mutation::OpaqueToTransparent, Unfold::Transparent),
                    Unfold::Transparent => (Mutation::TransparentToOpaque, Unfold::Opaque),
                };
                self.node(mutation, path, term, Make::Unfold(flipped));
                let binders = store.telescope(data.telescope).unwrap_or(&[]).to_vec();
                if data.kind == FixKind::Function {
                    // The body stands under the binders and then the self name.
                    self.binders(term, path, &binders, |store, at| {
                        occurs(store, data.body, (binders.len() - at) as u32)
                    });
                } else if let Some(marks) = info.loop_marks.get(id.index() as usize) {
                    let index = id.index() as usize;
                    for (at, mark) in marks.iter().enumerate() {
                        if *mark != Mark::Erased {
                            self.info(Mutation::LoopToZero, move |info| {
                                info.loop_marks[index][at] = Mark::Erased;
                            });
                        }
                        if let Some(up) = upward(*mark) {
                            self.info(Mutation::MarkUp, move |info| {
                                info.loop_marks[index][at] = up;
                            });
                        }
                    }
                }
            }
            Term::Decided(id) => {
                let Some(data) = store.decided(id) else {
                    return;
                };
                for at in 0..store.terms(data.hypotheses).len() {
                    self.node(
                        Mutation::DropHypothesis,
                        path,
                        term,
                        Make::DropHypothesis(at),
                    );
                }
                if let Some(mine) = data.certificate {
                    let others: Vec<CertificateId> = self
                        .certificates
                        .iter()
                        .filter(|(hole, cert)| *hole != id && *cert != mine)
                        .map(|(_, cert)| *cert)
                        .collect();
                    // The next hole's certificate, so that each hole makes one
                    // mutant.
                    let next = self
                        .certificates
                        .iter()
                        .skip_while(|(hole, _)| *hole != id)
                        .skip(1)
                        .map(|(_, cert)| *cert)
                        .find(|cert| *cert != mine)
                        .or_else(|| others.first().copied());
                    if let Some(other) = next {
                        let make = Make::Certificate(other);
                        self.node(Mutation::OtherCertificate, path, term, make);
                    }
                }
            }
            _ => {}
        }
    }

    /// The mark mutations of the binders of a function or a local function.
    fn binders(
        &mut self,
        term: TermId,
        path: &Path,
        binders: &[Binder],
        used: impl Fn(&TermStore, usize) -> bool,
    ) {
        for (at, binder) in binders.iter().enumerate() {
            if binder.mark_shim() == Mark::One && used(&self.program.store, at) {
                let make = Make::BinderMark(at, Mark::Erased);
                self.node(Mutation::OneToZero, path, term, make);
            }
            if let Some(up) = upward(binder.mark_shim()) {
                self.node(Mutation::MarkUp, path, term, Make::BinderMark(at, up));
            }
            if binder.mark_shim() == Mark::Tracked {
                if used(&self.program.store, at) {
                    let make = Make::BinderMark(at, Mark::Erased);
                    self.node(Mutation::TrackedToZero, path, term, make);
                }
                let make = Make::BinderMark(at, Mark::Many);
                self.node(Mutation::TrackedToMany, path, term, make);
            }
        }
    }
}

/// The next mark up: `0` to `1`, `1` to `*`. Nothing is above `*`, and a
/// binder written `tracked` has mutations of its own.
fn upward(mark: Mark) -> Option<Mark> {
    match mark {
        Mark::Erased => Some(Mark::One),
        Mark::One => Some(Mark::Many),
        Mark::Many | Mark::Tracked => None,
    }
}

/// Every mutant of a program, in a fixed order: the globals in order, each
/// body in pre-order, then the tables.
fn mutants(program: &Program) -> Vec<Mutant> {
    let store = &program.store;
    let mut certificates = Vec::new();
    let mut index = 0u32;
    while let Some(data) = store.decided(DecidedId::new(index)) {
        if let Some(cert) = data.certificate {
            certificates.push((DecidedId::new(index), cert));
        }
        index += 1;
    }
    let mut out = Vec::new();
    for &global in &program.targets {
        let Some(body) = program.signature.global(global).and_then(|decl| decl.body) else {
            continue;
        };
        let mut finder = Finder {
            program,
            global,
            certificates: &certificates,
            out: Vec::new(),
        };
        finder.walk(body, &mut Vec::new(), &mut Vec::new());
        out.extend(finder.out);
        // What may not end, said to end, when the body holds an unbounded
        // loop.
        let index = global.index() as usize;
        if program.info.may_not_end.get(index) == Some(&true) && has_opaque(store, body) {
            out.push(Mutant {
                mutation: Mutation::MayNotEndFalse,
                edit: Edit::Info(
                    Node::Global(global),
                    Box::new(move |info| info.may_not_end[index] = false),
                ),
            });
        }
    }
    for &type_con in &program.formers {
        for param in relied_on(program, type_con) {
            let index = type_con.index() as usize;
            out.push(Mutant {
                mutation: Mutation::DropPositive,
                edit: Edit::Info(
                    Node::Former(type_con),
                    Box::new(move |info| {
                        info.positive_params[index][param] = false;
                    }),
                ),
            });
        }
    }
    out
}

/// True when an opaque local function or loop stands in `term`.
fn has_opaque(store: &TermStore, term: TermId) -> bool {
    let Some(node) = store.term(term) else {
        return false;
    };
    if let Term::Fix(id) = node
        && store
            .fix_data(id)
            .is_some_and(|data| data.unfold == Unfold::Opaque)
    {
        return true;
    }
    parts(store, node)
        .into_iter()
        .any(|(_, part, _)| has_opaque(store, part))
}

/// The parameters of `type_con` marked positive that some field of a
/// constructor relies on: it applies `type_con` with, at that parameter, a
/// type that mentions the former the field belongs to (`lang.md` 2.4).
fn relied_on(program: &Program, type_con: TypeConId) -> Vec<usize> {
    let (store, signature) = (&program.store, &program.signature);
    let Some(marks) = program.info.positive_params.get(type_con.index() as usize) else {
        return Vec::new();
    };
    let mut found = BTreeSet::new();
    for owner in 0..signature.type_con_count() {
        let owner = TypeConId::new(owner);
        let Some(decl) = signature.type_con(owner) else {
            continue;
        };
        for ctor in &decl.ctors {
            let Some(fields) = signature
                .ctor(*ctor)
                .and_then(|c| store.telescope(c.fields))
            else {
                continue;
            };
            for field in fields {
                applications(store, field.ty, type_con, &mut |args: &[TermId]| {
                    for (at, arg) in args.iter().enumerate() {
                        if marks.get(at) == Some(&true) && mentions(store, *arg, owner) {
                            found.insert(at);
                        }
                    }
                });
            }
        }
    }
    found.into_iter().collect()
}

/// Calls `each` with the arguments of every application of `type_con` in
/// `term`.
fn applications(
    store: &TermStore,
    term: TermId,
    type_con: TypeConId,
    each: &mut dyn FnMut(&[TermId]),
) {
    let Some(node) = store.term(term) else {
        return;
    };
    if let Term::App(head, args) = node
        && store.term(head) == Some(Term::TypeCon(type_con))
    {
        each(store.terms(args));
    }
    for (_, part, _) in parts(store, node) {
        applications(store, part, type_con, each);
    }
}

/// True when `term` mentions the former `type_con`.
fn mentions(store: &TermStore, term: TermId, type_con: TypeConId) -> bool {
    let Some(node) = store.term(term) else {
        return false;
    };
    node == Term::TypeCon(type_con)
        || parts(store, node)
            .into_iter()
            .any(|(_, part, _)| mentions(store, part, type_con))
}

/// The head and the three arguments of a hypothesis written `Eq(A, l, r)`,
/// an application of a type former to three arguments.
fn equation(store: &TermStore, ty: TermId) -> Option<(TermId, [TermId; 3])> {
    let Some(Term::App(head, args)) = store.term(ty) else {
        return None;
    };
    if !matches!(store.term(head), Some(Term::TypeCon(_))) {
        return None;
    }
    match store.terms(args) {
        [a, l, r] => Some((head, [*a, *l, *r])),
        _ => None,
    }
}

/// What the index equations of a branch are made of: a constructor branch
/// whose one hypothesis is `Eq(T(params, indices), e, .C(fields))`, as a
/// branch whose unification solved every equation has it, on a type with at
/// least one index. Every term is one the walk below can move, with no
/// binder in it.
struct IndexParts {
    /// The one hypothesis.
    binder: Binder,
    /// The head of its `Eq`.
    head: TermId,
    /// The parameters of `T`, in the scope of the hypothesis.
    params: Vec<TermId>,
    /// The indices of `T`, in the scope of the hypothesis.
    indices: Vec<TermId>,
    /// The type of each index, under the parameters and the indices before
    /// it.
    types: Vec<TermId>,
    /// The result indices of the constructor, under the parameters and its
    /// fields.
    results: Vec<TermId>,
    /// How many fields the constructor has.
    fields: u32,
}

fn index_parts(store: &TermStore, branch: &lus_core::term::BranchData) -> Option<IndexParts> {
    let ctor = branch.ctor?;
    let [binder] = store.telescope(branch.hypotheses)? else {
        return None;
    };
    let (head, [ty, _, _]) = equation(store, binder.ty)?;
    let Term::App(former, args) = store.term(ty)? else {
        return None;
    };
    let Term::TypeCon(type_con) = store.term(former)? else {
        return None;
    };
    let args = store.terms(args).to_vec();
    let parts = SIGNATURE.with(|signature| {
        let signature = signature.borrow();
        let signature = signature.as_ref()?;
        let decl = signature.type_con(type_con)?;
        let params = store.telescope_len(decl.params) as usize;
        let index_binders = store.telescope(decl.indices)?;
        let ctor_decl = signature.ctor(ctor)?;
        let results = store.terms(ctor_decl.result_indices).to_vec();
        let fits = !index_binders.is_empty()
            && args.len() == params + index_binders.len()
            && ctor_decl.type_con == type_con
            && results.len() == index_binders.len();
        fits.then(|| IndexParts {
            binder: *binder,
            head,
            params: args[..params].to_vec(),
            indices: args[params..].to_vec(),
            types: index_binders.iter().map(|binder| binder.ty).collect(),
            results,
            fields: store.telescope_len(ctor_decl.fields),
        })
    })?;
    let every = [&parts.params, &parts.indices, &parts.types, &parts.results];
    every
        .iter()
        .all(|list| list.iter().all(|term| movable(store, *term)))
        .then_some(parts)
}

/// True when `term` is made of variables, applications, tuples and parts
/// with no variable, so that [`moved`] can read it in another scope.
fn movable(store: &TermStore, term: TermId) -> bool {
    match store.term(term) {
        Some(Term::Var(_) | Term::Global(_) | Term::TypeCon(_) | Term::Ctor(_))
        | Some(Term::Nat(_) | Term::U64(_) | Term::Str(_) | Term::Sort(..)) => true,
        Some(Term::App(head, args)) => {
            movable(store, head) && store.terms(args).iter().all(|arg| movable(store, *arg))
        }
        Some(Term::Tuple(ty, fields)) => {
            movable(store, ty)
                && store
                    .terms(fields)
                    .iter()
                    .all(|field| movable(store, *field))
        }
        _ => false,
    }
}

/// `term`, a [`movable`] term under exactly `env.len()` binders, with the
/// variable of each binder replaced by the term `env` gives it, the last one
/// for the innermost.
fn moved(store: &mut TermStore, term: TermId, env: &[TermId]) -> Option<TermId> {
    let origin = store.origin(term)?;
    let node = store.term(term)?;
    let made = match node {
        Term::Var(ix) => return env.len().checked_sub(ix.0 as usize + 1).map(|at| env[at]),
        Term::App(head, args) => {
            let head = moved(store, head, env)?;
            let list = store.terms(args).to_vec();
            let list: Vec<TermId> = list
                .into_iter()
                .map(|arg| moved(store, arg, env))
                .collect::<Option<_>>()?;
            Term::App(head, store.add_terms(&list))
        }
        Term::Tuple(ty, fields) => {
            let ty = moved(store, ty, env)?;
            let list = store.terms(fields).to_vec();
            let list: Vec<TermId> = list
                .into_iter()
                .map(|field| moved(store, field, env))
                .collect::<Option<_>>()?;
            Term::Tuple(ty, store.add_terms(&list))
        }
        _ => return movable(store, term).then_some(term),
    };
    Some(store.add(made, origin))
}

/// `term`, a [`movable`] term of the scope of the hypothesis, read under
/// `by` more binders.
fn shifted(store: &mut TermStore, term: TermId, by: u32, depth: u32) -> Option<TermId> {
    let env: Vec<TermId> = (0..depth)
        .rev()
        .map(|ix| store.add(Term::Var(Ix(ix + by)), lus_core::ids::Origin::CHECKER))
        .collect();
    moved(store, term, &env)
}

/// The `Eq` of each index of the branch of `parts`, read under `by` more
/// binders than its hypothesis: `Eq(I, index, result)`, with `I` the type
/// of the index at the indices of `T` before it.
fn index_equations(
    store: &mut TermStore,
    parts: &IndexParts,
    by: u32,
    origin: lus_core::ids::Origin,
) -> Option<Vec<TermId>> {
    let depth = parts
        .params
        .iter()
        .chain(&parts.indices)
        .map(|term| free_depth(store, *term))
        .max()
        .unwrap_or(0);
    let mut params = Vec::with_capacity(parts.params.len());
    for &param in &parts.params {
        params.push(shifted(store, param, by, depth)?);
    }
    let mut indices = Vec::with_capacity(parts.indices.len());
    for &index in &parts.indices {
        indices.push(shifted(store, index, by, depth)?);
    }
    let fields: Vec<TermId> = (0..parts.fields)
        .rev()
        .map(|ix| store.add(Term::Var(Ix(ix + by)), origin))
        .collect();
    let mut out = Vec::with_capacity(parts.results.len());
    for (number, (&ty, &result)) in parts.types.iter().zip(&parts.results).enumerate() {
        let mut env = params.clone();
        env.extend_from_slice(&indices[..number]);
        let ty = moved(store, ty, &env)?;
        let mut env = params.clone();
        env.extend_from_slice(&fields);
        let result = moved(store, result, &env)?;
        let args = store.add_terms(&[ty, indices[number], result]);
        out.push(store.add(Term::App(parts.head, args), origin));
    }
    Some(out)
}

/// One more than the largest variable free in a [`movable`] term, so that a
/// walk that replaces every variable below it misses none.
fn free_depth(store: &TermStore, term: TermId) -> u32 {
    match store.term(term) {
        Some(Term::Var(ix)) => ix.0 + 1,
        Some(Term::App(head, args)) => store
            .terms(args)
            .iter()
            .map(|arg| free_depth(store, *arg))
            .fold(free_depth(store, head), u32::max),
        Some(Term::Tuple(ty, fields)) => store
            .terms(fields)
            .iter()
            .map(|field| free_depth(store, *field))
            .fold(free_depth(store, ty), u32::max),
        _ => 0,
    }
}

// ---- making a mutant ------------------------------------------------------------

/// A copy of a node with one part replaced, added to the store. A new `let`
/// or local function gets the answers of the one it copies.
fn replaced(
    store: &mut TermStore,
    info: &mut CheckInfo,
    holder: TermId,
    slot: Slot,
    part: TermId,
) -> TermId {
    let origin = store
        .origin(holder)
        .unwrap_or(lus_core::ids::Origin::CHECKER);
    let node = store.term(holder).unwrap_or(Term::Var(Ix(0)));
    let with_list = |store: &mut TermStore, list: &[TermId], at: usize| {
        let mut list = list.to_vec();
        list[at] = part;
        store.add_terms(&list)
    };
    let with_binder = |store: &mut TermStore, id: TelescopeId, at: usize| {
        let mut binders = store.telescope(id).unwrap_or(&[]).to_vec();
        binders[at].ty = part;
        store.add_telescope(&binders)
    };
    let term = match (node, slot) {
        (Term::App(_, args), Slot::Head) => Term::App(part, args),
        (Term::App(head, args), Slot::Arg(at)) => {
            let list = store.terms(args).to_vec();
            Term::App(head, with_list(store, &list, at))
        }
        (Term::Pi(id, body, class), Slot::Binder(at)) => {
            Term::Pi(with_binder(store, id, at), body, class)
        }
        (Term::Pi(id, _, class), Slot::Body) => Term::Pi(id, part, class),
        (Term::Lam(id, body), Slot::Binder(at)) => Term::Lam(with_binder(store, id, at), body),
        (Term::Lam(id, _), Slot::Body) => Term::Lam(id, part),
        (Term::TupleTy(id, name), Slot::Binder(at)) => {
            Term::TupleTy(with_binder(store, id, at), name)
        }
        (Term::Tuple(_, fields), Slot::TupleTy) => Term::Tuple(part, fields),
        (Term::Tuple(ty, fields), Slot::Field(at)) => {
            let list = store.terms(fields).to_vec();
            Term::Tuple(ty, with_list(store, &list, at))
        }
        (Term::Proj(_, field, name), Slot::Base) => Term::Proj(part, field, name),
        (Term::Let(id), slot) => {
            let mut data = store.let_data(id).unwrap_or_else(|| panic!("no let"));
            match slot {
                Slot::LetTy => data.ty = part,
                Slot::LetValue => data.value = part,
                _ => data.body = part,
            }
            let copy = store.add_let(data);
            copy_entry(&mut info.let_marks, id.index(), copy.index(), Mark::Many);
            Term::Let(copy)
        }
        (Term::Match(id), slot) => {
            let mut data = store.match_data(id).unwrap_or_else(|| panic!("no match"));
            match slot {
                Slot::Scrutinee => data.scrutinee = part,
                Slot::Motive => data.motive = part,
                Slot::Default => data.default = Some(part),
                Slot::Branch(at) => {
                    let mut branches = store.branches(data.branches).to_vec();
                    branches[at].body = part;
                    data.branches = store.add_branches(&branches);
                }
                Slot::Hypothesis(at, number) => {
                    let mut branches = store.branches(data.branches).to_vec();
                    branches[at].hypotheses = with_binder(store, branches[at].hypotheses, number);
                    data.branches = store.add_branches(&branches);
                }
                _ => panic!("no such part of a match"),
            }
            Term::Match(store.add_match(data))
        }
        (Term::Fix(id), slot) => {
            let mut data = store.fix_data(id).unwrap_or_else(|| panic!("no fix"));
            match slot {
                Slot::Binder(at) => data.telescope = with_binder(store, data.telescope, at),
                Slot::FixResult => data.result = part,
                _ => data.body = part,
            }
            Term::Fix(add_fix(store, info, id, data))
        }
        (node, slot) => panic!("{node:?} has no part {slot:?}"),
    };
    store.add(term, origin)
}

/// A copy of a local function, with the loop marks of the one it copies.
fn add_fix(
    store: &mut TermStore,
    info: &mut CheckInfo,
    old: FixId,
    data: lus_core::term::FixData,
) -> FixId {
    let copy = store.add_fix(data);
    let marks = info
        .loop_marks
        .get(old.index() as usize)
        .cloned()
        .unwrap_or_default();
    let at = copy.index() as usize;
    if info.loop_marks.len() <= at {
        info.loop_marks.resize(at + 1, Vec::new());
    }
    info.loop_marks[at] = marks;
    copy
}

/// Gives the entry `to` of a table the value of the entry `from`.
fn copy_entry(table: &mut Vec<Mark>, from: u32, to: u32, fill: Mark) {
    let value = table.get(from as usize).copied().unwrap_or(fill);
    if table.len() <= to as usize {
        table.resize(to as usize + 1, fill);
    }
    table[to as usize] = value;
}

/// The node the edit makes in place of `at`.
fn made(store: &mut TermStore, info: &mut CheckInfo, at: TermId, make: Make) -> TermId {
    let origin = store.origin(at).unwrap_or(lus_core::ids::Origin::CHECKER);
    let node = store.term(at).unwrap_or(Term::Var(Ix(0)));
    let term = match (node, make) {
        (Term::Match(id), Make::DropBranch(drop)) => {
            let mut data = store.match_data(id).unwrap_or_else(|| panic!("no match"));
            let mut branches = store.branches(data.branches).to_vec();
            branches.remove(drop);
            data.branches = store.add_branches(&branches);
            Term::Match(store.add_match(data))
        }
        (Term::Match(id), Make::DropBranchHypothesis(at, drop)) => {
            let mut data = store.match_data(id).unwrap_or_else(|| panic!("no match"));
            let mut branches = store.branches(data.branches).to_vec();
            let mut binders = store
                .telescope(branches[at].hypotheses)
                .unwrap_or(&[])
                .to_vec();
            binders.remove(drop);
            branches[at].hypotheses = store.add_telescope(&binders);
            data.branches = store.add_branches(&branches);
            Term::Match(store.add_match(data))
        }
        (Term::Match(id), Make::SwapEquation(at, number)) => {
            let mut data = store.match_data(id).unwrap_or_else(|| panic!("no match"));
            let mut branches = store.branches(data.branches).to_vec();
            let mut binders = store
                .telescope(branches[at].hypotheses)
                .unwrap_or(&[])
                .to_vec();
            let Some((head, [ty, left, right])) = equation(store, binders[number].ty) else {
                panic!("the hypothesis is no equation");
            };
            let swapped = store.add_terms(&[ty, right, left]);
            binders[number].ty = store.add(Term::App(head, swapped), origin);
            branches[at].hypotheses = store.add_telescope(&binders);
            data.branches = store.add_branches(&branches);
            Term::Match(store.add_match(data))
        }
        (Term::Match(id), Make::IndexEquations(at)) => {
            let mut data = store.match_data(id).unwrap_or_else(|| panic!("no match"));
            let mut branches = store.branches(data.branches).to_vec();
            let Some(parts) = index_parts(store, &branches[at]) else {
                panic!("the branch has no index equations");
            };
            // Each equation stands under the ones before it.
            let mut binders = Vec::with_capacity(parts.results.len());
            for number in 0..parts.results.len() {
                let Some(list) = index_equations(store, &parts, number as u32, origin) else {
                    panic!("the index equations cannot be made");
                };
                binders.push(Binder {
                    ty: list[number],
                    ..parts.binder
                });
            }
            branches[at].hypotheses = store.add_telescope(&binders);
            data.branches = store.add_branches(&branches);
            Term::Match(store.add_match(data))
        }
        (Term::Match(id), Make::BranchBody(to, from)) => {
            let mut data = store.match_data(id).unwrap_or_else(|| panic!("no match"));
            let mut branches = store.branches(data.branches).to_vec();
            branches[to].body = branches[from].body;
            data.branches = store.add_branches(&branches);
            Term::Match(store.add_match(data))
        }
        (Term::Lam(id, body), Make::BinderMark(at, mark)) => {
            let mut binders = store.telescope(id).unwrap_or(&[]).to_vec();
            binders[at].written = Written::from_mark(mark);
            Term::Lam(store.add_telescope(&binders), body)
        }
        (Term::Fix(id), Make::BinderMark(at, mark)) => {
            let mut data = store.fix_data(id).unwrap_or_else(|| panic!("no fix"));
            let mut binders = store.telescope(data.telescope).unwrap_or(&[]).to_vec();
            binders[at].written = Written::from_mark(mark);
            data.telescope = store.add_telescope(&binders);
            Term::Fix(add_fix(store, info, id, data))
        }
        (Term::Fix(id), Make::Unfold(unfold)) => {
            let mut data = store.fix_data(id).unwrap_or_else(|| panic!("no fix"));
            data.unfold = unfold;
            Term::Fix(add_fix(store, info, id, data))
        }
        (Term::App(head, args), Make::SwapArgs(first)) => {
            let mut list = store.terms(args).to_vec();
            list.swap(first, first + 1);
            Term::App(head, store.add_terms(&list))
        }
        (Term::Decided(id), Make::Certificate(cert)) => {
            let mut data = store.decided(id).unwrap_or_else(|| panic!("no hole"));
            data.certificate = Some(cert);
            Term::Decided(store.add_decided(data))
        }
        (Term::Decided(id), Make::DropHypothesis(drop)) => {
            let mut data = store.decided(id).unwrap_or_else(|| panic!("no hole"));
            let mut list = store.terms(data.hypotheses).to_vec();
            list.remove(drop);
            data.hypotheses = store.add_terms(&list);
            Term::Decided(store.add_decided(data))
        }
        (Term::Nat(id), Make::NatSucc) => {
            let next = store.nat(id).cloned().unwrap_or_default() + 1u32;
            Term::Nat(store.add_nat(next))
        }
        (Term::Var(_), Make::Var(ix)) => Term::Var(ix),
        (Term::Let(id), Make::DropTwin) => {
            let data = store.let_data(id).unwrap_or_else(|| panic!("no let"));
            Term::Let(store.add_let(lus_core::term::LetData {
                twin_of: None,
                ..data
            }))
        }
        (Term::Let(id), Make::ToUninit(uninit, elem)) => {
            let data = store.let_data(id).unwrap_or_else(|| panic!("no let"));
            let range = store.add_terms(&[elem]);
            let head = store.add(Term::Ctor(uninit), origin);
            let value = store.add(Term::App(head, range), origin);
            Term::Let(store.add_let(lus_core::term::LetData { value, ..data }))
        }
        (node, make) => panic!("{make:?} does not apply to {node:?}"),
    };
    store.add(term, origin)
}

/// `.Uninit` for a twin of type `Content(T)`, when the prelude has it.
fn to_uninit(signature: &Signature, store: &TermStore, ty: TermId) -> Option<Make> {
    let builtins = signature.builtins();
    let (content, uninit) = (builtins.content?, builtins.uninit?);
    let Term::App(head, args) = store.term(ty)? else {
        return None;
    };
    if store.term(head)? != Term::TypeCon(content) {
        return None;
    }
    let elem = *store.terms(args).first()?;
    Some(Make::ToUninit(uninit, elem))
}

/// The signature with the body of one global replaced.
fn with_body(signature: &Signature, global: GlobalId, body: TermId) -> Signature {
    let mut out = Signature::new();
    for index in 0..signature.global_count() {
        let id = GlobalId::new(index);
        let Some(decl) = signature.global(id) else {
            continue;
        };
        let mut decl: GlobalDecl = *decl;
        if id == global {
            decl.body = Some(body);
        }
        let added = out.add_global(decl);
        // What the signature says of the global beside its declaration.
        if signature.is_ghost(id) {
            let _ = out.set_ghost(added);
        }
        if signature.runs_in_checker(id) {
            let _ = out.set_runs_in_checker(added);
        }
        if signature.is_action(id) {
            let _ = out.set_action(added);
        }
    }
    for index in 0..signature.type_con_count() {
        if let Some(decl) = signature.type_con(TypeConId::new(index)) {
            out.add_type_con(decl.clone());
        }
    }
    for index in 0..signature.ctor_count() {
        if let Some(decl) = signature.ctor(CtorId::new(index)) {
            let _ = out.add_ctor(*decl);
        }
    }
    *out.builtins_mut() = *signature.builtins();
    out.set_resources_act(signature.resources_act());
    out
}

// ---- asking the kernel -----------------------------------------------------------

/// What the kernel said of one mutant.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    Refused,
    Convertible,
    Different,
}

/// Whether the kernel refuses a mutant whose change is to `node`. Only the
/// globals whose check may read the node are checked first: the others are
/// checked as they were, and were accepted. A universe cycle may still close
/// through the constraints of a global that does not read the change, so a
/// mutant that must be refused is only called accepted once the whole
/// program is; one that may be accepted is counted on the first answer.
fn refused(
    program: &Program,
    (store, signature, info): (&TermStore, &Signature, &CheckInfo),
    node: Node,
    mutation: Mutation,
) -> bool {
    let some = program.checked_with(node);
    let some_value = is_self(&program.names);
    if lus_kernel::check_named(store, signature, info, &some, &some_value).is_err() {
        return true;
    }
    mutation.class() == Class::MustRefuse
        && some.len() < program.globals.len()
        && lus_kernel::check_named(store, signature, info, &program.globals, &some_value).is_err()
}

/// Asks the kernel about one mutant, made on `store`, a copy of the
/// program's store that every mutant of the program adds its nodes to. The
/// nodes of one mutant are never reached from another's.
fn judge(program: &Program, store: &mut TermStore, mutant: &Mutant) -> Verdict {
    let mut info = program.info.clone();
    match &mutant.edit {
        Edit::Info(node, change) => {
            change(&mut info);
            let asked = (&*store, &program.signature, &info);
            if refused(program, asked, *node, mutant.mutation) {
                Verdict::Refused
            } else {
                Verdict::Convertible
            }
        }
        Edit::Node {
            global,
            path,
            at,
            make,
        } => {
            let mut part = made(store, &mut info, *at, *make);
            for (holder, slot) in path.iter().rev() {
                part = replaced(store, &mut info, *holder, *slot, part);
            }
            let Some(original) = program.signature.global(*global).and_then(|decl| decl.body)
            else {
                panic!("the global has no body");
            };
            let signature = with_body(&program.signature, *global, part);
            let asked = (&*store, &signature, &info);
            if refused(program, asked, Node::Global(*global), mutant.mutation) {
                return Verdict::Refused;
            }
            let mut kernel = Kernel::new(store, &signature, &info);
            let same = eval(&mut kernel, &Env::new(), original).and_then(|left| {
                let right = eval(&mut kernel, &Env::new(), part)?;
                conv(&mut kernel, Lvl(0), &left, &right)
            });
            if same == Ok(true) {
                Verdict::Convertible
            } else {
                Verdict::Different
            }
        }
    }
}

// ---- the test --------------------------------------------------------------------

#[test]
#[ignore = "waits for the corpus"]
fn every_mutant_that_breaks_a_rule_is_refused() {
    let table = lus_testkit::with_big_stack(|| {
        let mut seen = BTreeSet::new();
        // Refused, convertible, different, for each mutation.
        let mut counts = [[0usize; 3]; ALL.len()];
        let mut failures: Vec<String> = Vec::new();
        for paths in corpus() {
            let program = load_program(&paths, &mut seen);
            SIGNATURE.with(|slot| *slot.borrow_mut() = Some(program.signature.clone()));
            let list = mutants(&program);
            let mut store = program.store.clone();
            for mutant in &list {
                let verdict = judge(&program, &mut store, mutant);
                let row = ALL.iter().position(|m| *m == mutant.mutation).unwrap_or(0);
                let column = match verdict {
                    Verdict::Refused => 0,
                    Verdict::Convertible => 1,
                    Verdict::Different => 2,
                };
                counts[row][column] += 1;
                if mutant.mutation.class() == Class::MustRefuse && verdict != Verdict::Refused {
                    let place = match &mutant.edit {
                        Edit::Node { global, at, .. } => {
                            let origin = program.store.origin(*at);
                            format!("{global:?} at {origin:?}")
                        }
                        Edit::Info(..) => "a table".to_string(),
                    };
                    failures.push(format!(
                        "{}: {} in {paths:?}, {place}",
                        mutant.mutation.text(),
                        if verdict == Verdict::Convertible {
                            "accepted"
                        } else {
                            "accepted, different"
                        },
                    ));
                }
            }
        }
        (counts, failures)
    });
    let (counts, failures) = table;
    println!(
        "{:<34} {:>8} {:>8} {:>8}  class",
        "mutation", "refused", "same", "other"
    );
    for (mutation, row) in ALL.iter().zip(counts.iter()) {
        let class = match mutation.class() {
            Class::MustRefuse => "must refuse",
            Class::MayAccept => "may accept",
        };
        println!(
            "{:<34} {:>8} {:>8} {:>8}  {class}",
            mutation.text(),
            row[0],
            row[1],
            row[2]
        );
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The mutants of the hypotheses of the branches of `global`, the one
/// global of the fixture's program, each with the verdict of the kernel.
fn hypothesis_mutants(fx: &fixture::Fx, global: GlobalId) -> Vec<(Mutation, Verdict)> {
    let info = fx.info();
    assert_eq!(fx.run(&info), Ok(()));
    let globals: Vec<GlobalId> = (0..fx.b.signature.global_count())
        .map(GlobalId::new)
        .collect();
    let program = Program {
        store: fx.b.store.clone(),
        signature: fx.b.signature.clone(),
        info,
        globals,
        targets: vec![global],
        formers: Vec::new(),
        readers: readers_of(&fx.b.store, &fx.b.signature),
        names: names_of(&fx.b),
    };
    SIGNATURE.with(|slot| *slot.borrow_mut() = Some(program.signature.clone()));
    let mut store = program.store.clone();
    let mut out = Vec::new();
    for mutant in mutants(&program) {
        if matches!(
            mutant.mutation,
            Mutation::DropHypothesisOfBranch
                | Mutation::EquationReversed
                | Mutation::IndexEquationsForSolved
        ) {
            out.push((mutant.mutation, judge(&program, &mut store, &mutant)));
        }
    }
    out
}

/// `function (n: Nat, k: Nat) -> Nat { match n { zero => k, succ(p) => p }
/// }`, each branch with its hypothesis, as a program of its own: every
/// hypothesis dropped is refused. An equation read the other way is
/// accepted as the same program: the branch refines `n` to its constructor,
/// so both sides are one value there. `Nat` has no index, so no branch has
/// index equations.
#[test]
fn the_hypotheses_of_a_branch_are_mutated() {
    let mut fx = fixture::Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let k = fx.many("k", nat);
    let ty = fx.b.pi(&[n, k], nat);
    // `zero` under [n, k], `succ` under [n, k, p].
    let k_in_zero = fx.var(0);
    let p = fx.var(0);
    let scrutinee = fx.var(1);
    let matched = fx.b.match_on(
        scrutinee,
        fx.nat,
        nat,
        &[(fx.zero, k_in_zero), (fx.succ, p)],
    );
    let matched = fx.with_eq(matched, nat);
    let value = fx.b.lam(&[n, k], matched);
    let global = fx.define("f", ty, value, true);
    let found = hypothesis_mutants(&fx, global);
    let expected = vec![
        (Mutation::DropHypothesisOfBranch, Verdict::Refused),
        (Mutation::EquationReversed, Verdict::Convertible),
        (Mutation::DropHypothesisOfBranch, Verdict::Refused),
        (Mutation::EquationReversed, Verdict::Convertible),
    ];
    assert_eq!(found, expected);
}

/// `Count = type Count(n: Nat) { at_zero: Count(zero); at_succ(k: Nat):
/// Count(succ(k)); }` and `function (n: Nat, c: Count(n)) -> Nat { match c
/// { at_zero => zero, at_succ(k) => k } }`. Each branch solves `n`, so its
/// hypothesis is `Eq(Count(zero), c, at_zero)` or `Eq(Count(succ(k)), c,
/// at_succ(k))`, the type read under what it solved. Given the `Eq` of its
/// index in place of that one, it is refused (`lang.md` 2.6).
#[test]
fn a_solved_branch_given_its_index_equations_is_refused() {
    let mut fx = fixture::Fx::new();
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let count = fx.b.declare_type("Count", &[], &[n]);
    let zero = fx.ctor(fx.zero);
    let at_zero = fx.b.declare_ctor(count, "at_zero", &[], &[zero]);
    let k = fx.erased("k", nat);
    let k_var = fx.var(0);
    let succ_k = fx.succ_of(k_var);
    let at_succ = fx.b.declare_ctor(count, "at_succ", &[k], &[succ_k]);
    let n_in_c = fx.var(0);
    let c_ty = fx.type_app(count, &[n_in_c]);
    let c = fx.erased("c", c_ty);
    let ty = fx.b.pi(&[n, c], nat);
    // `at_zero` under [n, c, same], `at_succ` under [n, c, k, same].
    let zero_body = fx.ctor(fx.zero);
    let k_body = fx.var(1);
    let scrutinee = fx.var(0);
    let matched = fx.b.match_on(
        scrutinee,
        count,
        nat,
        &[(at_zero, zero_body), (at_succ, k_body)],
    );
    // The type of the scrutinee in each branch is read under what the
    // branch solved: `Count(zero)`, `Count(succ(k))`.
    let zero = fx.ctor(fx.zero);
    let count_zero = fx.type_app(count, &[zero]);
    let c_in_zero = fx.var(0);
    let taken = fx.ctor(at_zero);
    let own = fx.eq_of(count_zero, c_in_zero, taken);
    let own = fx.erased("same", own);
    let matched = fx.b.with_hypotheses(matched, 0, &[own]);
    let k_in_succ = fx.var(0);
    let succ_k = fx.succ_of(k_in_succ);
    let count_succ = fx.type_app(count, &[succ_k]);
    let c_in_succ = fx.var(1);
    let k_in_succ = fx.var(0);
    let taken = fx.ctor_app(at_succ, &[k_in_succ]);
    let own = fx.eq_of(count_succ, c_in_succ, taken);
    let own = fx.erased("same", own);
    let matched = fx.b.with_hypotheses(matched, 1, &[own]);
    let value = fx.b.lam(&[n, c], matched);
    let global = fx.define("f", ty, value, true);
    let found = hypothesis_mutants(&fx, global);
    let expected = vec![
        (Mutation::IndexEquationsForSolved, Verdict::Refused),
        (Mutation::DropHypothesisOfBranch, Verdict::Refused),
        (Mutation::EquationReversed, Verdict::Convertible),
        (Mutation::IndexEquationsForSolved, Verdict::Refused),
        (Mutation::DropHypothesisOfBranch, Verdict::Refused),
        (Mutation::EquationReversed, Verdict::Convertible),
    ];
    assert_eq!(found, expected);
}

/// `function (x: u64) -> u64 { r = ref x; v = read r.deref; write x = 5; v }`,
/// and with the write moved before the read of `r`, so that a reader used
/// later is alive at the write. The kernel accepts the first and refuses the
/// second, whatever the checker said of it (`lang.md` 4.6).
fn reader_and_write(write_first: bool) -> (fixture::Fx, GlobalId) {
    let mut fx = fixture::Fx::new();
    let word = fx.u64_ty();
    let x = fx.many("x", word);
    let Some(unit) = fx.b.signature.builtins().unit else {
        panic!("the fixture has Unit");
    };
    let unit_ty = fx.b.type_con(unit);
    // `r` under [x].
    let (held, at_x) = (fx.u64_ty(), fx.b.cell(0));
    let reader_ty = fx.b.ref_ty(held, at_x);
    let at_x = fx.b.cell(0);
    let reader = fx.b.lend(lus_core::term::LendKind::Ref, at_x);
    let (word, five) = (fx.u64_ty(), fx.u64_lit(5));
    let body = if write_first {
        // The write under [x, r], the read under [x, r, _], the tail under
        // [x, r, _, v].
        let at_x = fx.b.cell(1);
        let write = fx.b.write(at_x, five);
        let write = fx.here(write);
        let at_r = fx.b.cell(1);
        let behind = fx.b.val_place(at_r);
        let read = fx.b.read(behind);
        let tail = fx.var(0);
        let inner = fx.binding("v", Written::None, word, read, tail);
        let inner = fx.binding("_", Written::None, unit_ty, write, inner);
        fx.binding("r", Written::None, reader_ty, reader, inner)
    } else {
        // The read under [x, r], the write under [x, r, v], the tail under
        // [x, r, v, _].
        let at_r = fx.b.cell(0);
        let behind = fx.b.val_place(at_r);
        let read = fx.b.read(behind);
        let at_x = fx.b.cell(2);
        let write = fx.b.write(at_x, five);
        let write = fx.here(write);
        let tail = fx.var(1);
        let inner = fx.binding("_", Written::None, unit_ty, write, tail);
        let inner = fx.binding("v", Written::None, word, read, inner);
        fx.binding("r", Written::None, reader_ty, reader, inner)
    };
    let result = fx.u64_ty();
    let ty = fx.b.pi(&[x], result);
    let value = fx.b.lam(&[x], body);
    let global = fx.define("f", ty, value, false);
    (fx, global)
}

#[test]
fn a_write_under_a_live_reader_is_refused() {
    assert_eq!(Mutation::WriteUnderLend.class(), Class::MustRefuse);
    let (fx, _) = reader_and_write(false);
    assert_eq!(fx.run(&fx.info()), Ok(()));
    let (fx, global) = reader_and_write(true);
    match fx.run(&fx.info()) {
        Ok(()) => panic!("the kernel accepted a write under a live reader"),
        Err(refusals) => assert!(
            refusals
                .iter()
                .any(|r| r.global == global && r.why == lus_kernel::Why::LendWrite),
            "{refusals:?}"
        ),
    }
}

// ---- tokens (`lang.md` 1.1, 1.2) --------------------------------------------------

/// The verdicts of the mutants of `global` that change how a binder written
/// `tracked` is held, in the program of the fixture of the four classes.
fn tracked_mutants(tk: &tokens::Tk, global: GlobalId) -> Vec<(Mutation, Verdict)> {
    tk.accepted();
    let (store, signature) = (&tk.t.b.store, &tk.t.b.signature);
    let globals: Vec<GlobalId> = (0..signature.global_count()).map(GlobalId::new).collect();
    let program = Program {
        store: store.clone(),
        signature: signature.clone(),
        info: tk.info(),
        globals,
        targets: vec![global],
        formers: Vec::new(),
        readers: readers_of(store, signature),
        names: names_of(&tk.t.b),
    };
    SIGNATURE.with(|slot| *slot.borrow_mut() = Some(program.signature.clone()));
    let mut store = program.store.clone();
    let mut out = Vec::new();
    for mutant in mutants(&program) {
        if matches!(
            mutant.mutation,
            Mutation::TrackedToZero | Mutation::TrackedToMany
        ) {
            out.push((mutant.mutation, judge(&program, &mut store, &mutant)));
        }
    }
    out
}

/// `f = function (xs: tracked List(Heap)) -> Heap { merge(xs, fresh()) }`:
/// `List` is a `0 type`, so the binder holds the tokens of the list only
/// while it writes `tracked`. Written `0`, or with nothing written, it only
/// mentions them, and both mutants are refused.
#[test]
fn a_tracked_binder_made_zero_or_copyable_is_refused() {
    use lus_core::check::Kind;
    assert_eq!(Mutation::TrackedToZero.class(), Class::MustRefuse);
    assert_eq!(Mutation::TrackedToMany.class(), Class::MustRefuse);
    let mut tk = tokens::Tk::new();
    let heap_ty = tk.t.heap_ty;
    let heaps = tk.t.list_of(heap_ty);
    let xs = tk.tracked("xs", heaps);
    let list = tk.var(0);
    let spare = tk.call(tk.fresh, &[]);
    let body = tk.call(tk.merge, &[list, spare]);
    let f = tk.function("f", &[xs], heap_ty, body, Kind::Runs);
    tk.action(f);
    let expected = vec![
        (Mutation::TrackedToZero, Verdict::Refused),
        (Mutation::TrackedToMany, Verdict::Refused),
    ];
    assert_eq!(tracked_mutants(&tk, f), expected);
}

/// `f = function (heap: Heap) -> Heap { next: Heap = renew(heap, 0);
/// join(next, <other>) }`, where the other token is `fresh()`, or `heap`
/// again after `renew` took it.
fn token_after_its_call(again: bool) -> (tokens::Tk, GlobalId) {
    use lus_core::check::Kind;
    let mut tk = tokens::Tk::new();
    let heap_ty = tk.t.heap_ty;
    let heap = tk.plain("heap", heap_ty);
    // The call under [heap], the rest under [heap, next].
    let (token, at) = (tk.var(0), tk.lit(0));
    let renewed = tk.call(tk.t.renew, &[token, at]);
    let next = tk.var(0);
    let other = if again {
        let old = tk.var(1);
        tk.here(old)
    } else {
        tk.call(tk.fresh, &[])
    };
    let rest = tk.call(tk.t.join, &[next, other]);
    let body = tk.binding(Written::None, "next", heap_ty, renewed, rest);
    let f = tk.function("f", &[heap], heap_ty, body, Kind::Runs);
    tk.action(f);
    (tk, f)
}

#[test]
fn an_old_token_used_again_is_refused() {
    assert_eq!(Mutation::TokenUsedAgain.class(), Class::MustRefuse);
    token_after_its_call(false).0.accepted();
    let (tk, f) = token_after_its_call(true);
    tk.refused(f, lus_kernel::Why::Marks);
}

#[test]
fn a_part_swapped_in_a_mend_is_refused() {
    use forms::{Point, half, point, whole};
    assert_eq!(Mutation::MendOtherPart.class(), Class::MustRefuse);
    for part in [whole(), half()] {
        point(part.clone(), Point::Same).0.accepted();
        let (fm, f) = point(part, Point::AnotherPart);
        fm.refused(f, lus_kernel::Why::Mend);
    }
}

#[test]
fn a_field_of_a_mend_replaced_by_the_access_of_another_field_is_refused() {
    use forms::{Point, point, whole};
    assert_eq!(Mutation::MendOtherField.class(), Class::MustRefuse);
    point(whole(), Point::Same).0.accepted();
    let (fm, f) = point(whole(), Point::OneFieldTwice);
    fm.refused(f, lus_kernel::Why::Mend);
    let (fm, f) = point(whole(), Point::PiecesSwapped);
    fm.refused(f, lus_kernel::Why::Mend);
}

#[test]
fn the_frame_mark_of_one_cell_given_to_the_end_of_another_is_refused() {
    use forms::{TwoCells, two_cells};
    assert_eq!(Mutation::EndOtherFrame.class(), Class::MustRefuse);
    two_cells(TwoCells::Kept).0.accepted();
    let (fm, f) = two_cells(TwoCells::MarkOfTheOther);
    fm.refused(f, lus_kernel::Why::Mismatch);
}
