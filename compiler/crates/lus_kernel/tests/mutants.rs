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
//!
//! The test that runs with the others makes each mutation that must be
//! refused once in each definition where it applies, one test for each run
//! of the corpus. The whole table, every mutant of every mutation, takes
//! hours, so it is the test `the_whole_table`, ignored unless asked for. It
//! prints the table and fails when a mutant that breaks a rule passes:
//!
//! ```text
//! cargo test --release -p lus_kernel --test mutants -- --ignored the_whole_table --nocapture
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use libtest_mimic::{Arguments, Trial};
use lus_core::nat::BigUint;
use lus_core::testing::Builder;
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Kernel;
use lus_kernel::conv::conv;
use lus_kernel::eval::eval;
use lus_kernel::value::Env;
use lus_term::check::CheckInfo;
use lus_term::ids::{
    CertificateId, Class as Held, CtorId, DecidedId, FixId, GlobalId, Ix, LetId, Lvl, Mark, Name,
    TelescopeId, TermId, TypeConId,
};
use lus_term::integer::IntegerType;
use lus_term::library::Known;
use lus_term::signature::{GlobalKind, Signature};
use lus_term::store::TermStore;
use lus_term::term::{Binder, FixKind, Form, SOME_VALUE, SortClass, Term, Unfold, Written};

#[allow(dead_code)]
#[path = "lus_kernel/refuse/fixture.rs"]
mod fixture;

#[allow(dead_code)]
#[path = "lus_kernel/refuse/tokens.rs"]
mod tokens;

#[allow(dead_code)]
#[path = "lus_kernel/refuse/forms.rs"]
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
    /// A binding read where the program runs, written `ghost` (`lang.md` 1.2).
    LetToZero,
    /// A state of a loop read where the loop runs, written `ghost`.
    LoopToZero,
    OpaqueToTransparent,
    DropPositive,
    MayNotEndFalse,
    DropHypothesisOfBranch,
    /// A branch whose unification solved every equation given the `Equal` of
    /// each index in place of the `Equal` of the scrutinee and its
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
    /// The two sides of a hypothesis of a branch swapped. The hypothesis is
    /// read before the branch refines the scrutinee (`lang.md` 2.6), so it
    /// is another equation, but where the value the scrutinee had already
    /// computes to the constructor: there the two sides are one value.
    EquationReversed,
    /// A used binder written `tracked` written `ghost`: the tokens it owns would
    /// only be mentioned (`lang.md` 1.2).
    TrackedToZero,
    /// A binder written `tracked` with nothing written: it would be held as
    /// its type says. No mark makes a token `free`, so this is the one way to
    /// take a token out of the count from the term (`lang.md` 1.2).
    TrackedToMany,
    /// A token used again after the call that took it (`lang.md` 1.1): a
    /// use of what the call gave, given the token it took.
    TokenUsedAgain,
    /// A piece of a mend swapped for an access to the same field at another
    /// part than the shell has (`lang.md` 2.10). The corpus cuts no record
    /// yet, so the mutant is made by hand, as the two after it are.
    MendOtherPart,
    /// A piece of a mend replaced by the access of another field.
    MendOtherField,
    /// The frame mark of one cell given to the end of another.
    EndOtherFrame,
    /// A fact of `lang.md` 4.6 given a token a call already took.
    FactFromUsedToken,
    /// A part given to a call replaced by another part (`lang.md` 2.10).
    PartSwapped,
    /// A list given for an array with the proof of the length of another
    /// list (`lang.md` 2.10).
    SizedOtherProof,
    /// A `retype` to a type larger than its size premise says (`lang.md`
    /// 2.10).
    RetypeLarger,
    /// A proof of `Lexicographic` from the larger pair to the smaller one, the order
    /// reversed (`lang.md` 2.8).
    LexReversed,
    /// An atomic instruction given, at its call or through the keys that
    /// pass its order on, an order it does not admit in place of the one
    /// written (`lang.md` 2.15, 4.10).
    OrderNotAdmitted,
    /// A key given, at a call that runs, a variable bound by a function or a
    /// loop in place of its closed term (`lang.md` 2.15).
    KeyFromVariable,
    /// A `constant` that carries another value form than its term computes to
    /// (`lang.md` 2.15).
    ConstOtherValue,
    /// The entry of a definition in the table of actions turned over (rule 6
    /// of `lang.md` 1.3).
    ActionFlipped,
}

const ALL: [Mutation; 33] = [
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
    Mutation::TrackedToZero,
    Mutation::TrackedToMany,
    Mutation::TokenUsedAgain,
    Mutation::MendOtherPart,
    Mutation::MendOtherField,
    Mutation::EndOtherFrame,
    Mutation::FactFromUsedToken,
    Mutation::PartSwapped,
    Mutation::SizedOtherProof,
    Mutation::RetypeLarger,
    Mutation::LexReversed,
    Mutation::OrderNotAdmitted,
    Mutation::KeyFromVariable,
    Mutation::ConstOtherValue,
    Mutation::ActionFlipped,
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
            | Mutation::TrackedToZero
            | Mutation::TrackedToMany
            | Mutation::TokenUsedAgain
            | Mutation::MendOtherPart
            | Mutation::MendOtherField
            | Mutation::EndOtherFrame
            | Mutation::FactFromUsedToken
            | Mutation::PartSwapped
            | Mutation::SizedOtherProof
            | Mutation::RetypeLarger
            | Mutation::LexReversed
            | Mutation::OrderNotAdmitted
            | Mutation::KeyFromVariable
            | Mutation::ConstOtherValue
            | Mutation::ActionFlipped => Class::MustRefuse,
            Mutation::SwapArgs
            | Mutation::OtherBranchBody
            | Mutation::OtherCertificate
            | Mutation::DropHypothesis
            | Mutation::NatSucc
            | Mutation::OtherVar
            | Mutation::MarkUp
            | Mutation::TransparentToOpaque
            | Mutation::EquationReversed => Class::MayAccept,
        }
    }

    fn text(self) -> &'static str {
        match self {
            Mutation::DropBranch => "drop a branch",
            Mutation::OneToZero => "a used `linear` binder at `ghost`",
            Mutation::LetToZero => "a used binding at `ghost`",
            Mutation::LoopToZero => "a used loop state at `ghost`",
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
            Mutation::TrackedToZero => "a used `tracked` binder at `ghost`",
            Mutation::TrackedToMany => "a `tracked` binder at `free`",
            Mutation::TokenUsedAgain => "an old token used again",
            Mutation::MendOtherPart => "a piece of a mend at another part",
            Mutation::MendOtherField => "a piece of a mend from another field",
            Mutation::EndOtherFrame => "the frame mark of another cell at an end",
            Mutation::FactFromUsedToken => "a fact taken from a used token",
            Mutation::PartSwapped => "another part given to a call",
            Mutation::SizedOtherProof => "a list with another list's length",
            Mutation::RetypeLarger => "a retype past its size premise",
            Mutation::LexReversed => "a lexicographic order reversed",
            Mutation::OrderNotAdmitted => "an order its instruction does not admit",
            Mutation::KeyFromVariable => "a key given a variable",
            Mutation::ConstOtherValue => "a `constant` with another value form",
            Mutation::ActionFlipped => "an entry of the table of actions turned",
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
    Info(Node, Box<dyn Fn(&mut CheckInfo) + Send + Sync>),
    /// The entry of the global in the table of actions the signature
    /// carries is turned over.
    Action(GlobalId),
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
    /// The node replaced by a term of an outer scope, read under that many
    /// more binders.
    Replace(TermId, u32),
    /// The part given at that argument replaced by another one.
    PartArg(usize),
    /// The proof of a `Sized` form replaced by a proof of an outer scope,
    /// read under that many more binders.
    SizedProof(TermId, u32),
    /// The target type of a `retype` made an array of two of it.
    RetypeLarger,
    /// A binding written `ghost`.
    LetGhost,
    /// The order given at that argument replaced by the order that
    /// constructor is, a value form.
    ArgOrder(usize, CtorId),
    /// The argument at that place replaced by a variable.
    ArgVar(usize, Ix),
    /// The value form of a `constant` replaced by that constructor, or by the
    /// next number where there is none.
    ConstValue(Option<CtorId>),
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
    /// The definitions named `main`, each the `main` of its program
    /// (`lang.md` 4.2).
    mains: Vec<GlobalId>,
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

/// The globals of `signature` named `main`, by the text of each name at its
/// number: each is the `main` of its program (`lang.md` 4.2).
fn mains_of(signature: &Signature, texts: &[String]) -> Vec<GlobalId> {
    (0..signature.global_count())
        .map(GlobalId::new)
        .filter(|id| {
            signature
                .global(*id)
                .and_then(|decl| texts.get(decl.name.0 as usize))
                .is_some_and(|text| text == "main")
        })
        .collect()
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

/// The modules of a run, read and collected, before anything is elaborated.
fn session_of(run: &Run) -> lus_elab::Session {
    let repo = lus_testkit::repo_root();
    let roots = vec![
        ("std".to_string(), run.std.to_string_lossy().into_owned()),
        (
            "examples".to_string(),
            repo.join("examples").to_string_lossy().into_owned(),
        ),
    ];
    let inputs: Vec<String> = run
        .inputs
        .iter()
        .map(|path| path.to_string_lossy().into_owned())
        .collect();
    let mut session = load(&DiskFiles, &roots, &inputs);
    collect(&mut session);
    session
}

/// What a module is mutated once by: a module of the library by its name,
/// since a step of the ladder is the module `std.prelude` again, and any
/// other module by its file.
fn module_key(session: &lus_elab::Session, module: lus_elab::ModuleId) -> String {
    let name = session.name_of(module);
    match name.starts_with("std.") {
        true => name.to_string(),
        false => session.path_of(module).to_string(),
    }
}

/// The modules the runs of the corpus before the one at `at` hold: a module
/// is mutated in the first run that holds it.
fn seen_before(runs: &[Run], at: usize) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    for run in runs.iter().take(at) {
        let session = session_of(run);
        for module in 0..session.modules().len() {
            let module = lus_elab::ModuleId::new(module as u32);
            seen.insert(module_key(&session, module));
        }
    }
    seen
}

fn load_program(run: &Run, seen: &mut BTreeSet<String>) -> Program {
    let session = session_of(run);
    let mut run = lus_elab::elaborate(&session);
    let _ = lus_elab::passes::run(&mut run);
    let cx = run.ctx().cx();
    let store = cx.store().clone();
    let signature = cx.signature().clone();
    let info = run.check_info().clone();
    let names = run.ctx().name_texts().to_vec();
    let mains = mains_of(&signature, &names);
    let mut globals: Vec<GlobalId> = Vec::new();
    let mut targets = Vec::new();
    let mut formers = Vec::new();
    for declared in run.declared() {
        let fresh = seen.insert(module_key(&session, declared.module));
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
        match lus_kernel::check_program(
            &store,
            &signature,
            &info,
            &globals,
            &is_self(&names),
            &mains,
        ) {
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
        mains,
    }
}

/// One program of the corpus: the directory that is the root `std`, and the
/// files given.
struct Run {
    /// The name of its test: the folder of its case under `compiler/tests`,
    /// or `std+examples` for the library.
    name: String,
    std: PathBuf,
    inputs: Vec<PathBuf>,
}

/// Every run of the corpus, as `lus_cli/tests/kernel.rs` makes them: a step
/// of the ladder is the prelude it is a prefix of, the file `prelude.lus` of
/// a directory that is the root `std`.
fn corpus() -> Vec<Run> {
    let repo = lus_testkit::repo_root();
    let tests = repo.join("compiler").join("tests");
    let std = repo.join("std");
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
    let alone = |path: PathBuf| Run {
        name: path
            .parent()
            .and_then(|case| case.strip_prefix(&tests).ok())
            .map_or_else(String::new, |case| case.to_string_lossy().into_owned()),
        std: std.clone(),
        inputs: vec![path],
    };
    let mut runs = vec![Run {
        name: "std+examples".to_string(),
        std: std.clone(),
        inputs: vec![repo.join("std"), repo.join("examples")],
    }];
    runs.extend(
        listed(tests.join("build"), Some("main.lus"))
            .into_iter()
            .map(alone),
    );
    runs.extend(
        listed(tests.join("holes").join("ok"), Some("main.lus"))
            .into_iter()
            .map(alone),
    );
    for step in listed(tests.join("elab").join("ladder"), None) {
        let name = step
            .file_stem()
            .map_or_else(String::new, |stem| stem.to_string_lossy().into_owned());
        let std = std::env::temp_dir()
            .join(format!("lus-mutants-ladder-{}-{name}", std::process::id()))
            .join("std");
        std::fs::create_dir_all(&std)
            .unwrap_or_else(|error| panic!("cannot make {}: {error}", std.display()));
        let prelude = std.join("prelude.lus");
        std::fs::copy(&step, &prelude)
            .unwrap_or_else(|error| panic!("cannot copy {}: {error}", step.display()));
        runs.push(Run {
            name: format!("elab/ladder/{name}"),
            std,
            inputs: vec![prelude],
        });
    }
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
fn fields(store: &TermStore, branch: &lus_term::term::BranchData) -> usize {
    match branch.ctor {
        Some(ctor) => SIGNATURE.with(|signature| {
            signature
                .borrow()
                .as_ref()
                .and_then(|signature| signature.ctor(ctor))
                .map_or(0, |decl| store.telescope_len(decl.own_fields) as usize)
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
        (Term::Global(x, ..), Term::Global(y, ..)) => x == y,
        (Term::TypeCon(x, ..), Term::TypeCon(y, ..)) => x == y,
        (Term::Ctor(x, ..), Term::Ctor(y, ..)) => x == y,
        (Term::Integer(IntegerType::U64, x), Term::Integer(IntegerType::U64, y)) => x == y,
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
    /// For each binder in scope, the token the call that gave its value took,
    /// with the depth that token is written at.
    took: Vec<Option<(TermId, usize)>>,
    /// The binders whose old token was given again already, by mutation.
    retaken: BTreeSet<(usize, Mutation)>,
    /// Each list given for an array met so far whose scope is still in
    /// scope: its depth, the list and its proof.
    sized: Vec<(usize, TermId, TermId)>,
    /// How many erased positions the walk stands inside.
    erased: usize,
    /// For each binder of the definition itself, its first locals, whether
    /// it is a key (`lang.md` 2.15).
    keys: Vec<bool>,
    /// For each binder in scope, the value a `let` bound it to, under the
    /// binders before it.
    defined: Vec<Option<TermId>>,
    /// For each binder in scope that a branch of a `match` on a tuple bound,
    /// the level of the variable the `match` takes apart and the number of
    /// the field: in the branch that variable is the tuple of its fields
    /// (`lang.md` 2.6).
    field_of: Vec<Option<(usize, u32)>>,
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

    fn walk(&mut self, term: TermId, path: &mut Path, scope: &mut Vec<Option<TermId>>) {
        let store = &self.program.store;
        let Some(node) = store.term(term) else {
            return;
        };
        self.here(term, node, path, scope);
        for (slot, part, under) in parts(store, node) {
            let base = scope.len();
            let took = match (node, slot) {
                (Term::Let(id), Slot::LetBody) => self.token_taken(id, scope),
                _ => None,
            };
            scope.extend(under.iter().copied());
            self.defined.resize(base, None);
            let value = match (node, slot) {
                (Term::Let(id), Slot::LetBody) => store.let_data(id).map(|data| data.value),
                _ => None,
            };
            self.defined.extend(under.iter().map(|_| value));
            self.field_of.resize(base, None);
            let taken_apart = match (node, slot) {
                (Term::Match(id), Slot::Branch(at) | Slot::Hypothesis(at, _)) => {
                    tuple_taken_apart(store, id, at, base)
                }
                _ => None,
            };
            self.field_of
                .extend((0..under.len()).map(|number| match taken_apart {
                    Some((level, fields)) if number < fields => {
                        Some((level, u32::try_from(number).unwrap_or(u32::MAX)))
                    }
                    _ => None,
                }));
            self.took.resize(base, None);
            self.took.extend(under.iter().map(|_| None));
            if let Some(last) = self.took.last_mut()
                && took.is_some()
            {
                *last = took;
            }
            let hidden = erased_part(self.program, node, slot);
            self.erased += usize::from(hidden);
            path.push((term, slot));
            self.walk(part, path, scope);
            path.pop();
            self.erased -= usize::from(hidden);
            scope.truncate(base);
            self.took.truncate(base);
            self.defined.truncate(base);
            self.field_of.truncate(base);
            self.sized.retain(|(depth, _, _)| *depth <= base);
        }
    }

    /// The token a `let` takes: an argument of the call it binds, given to a
    /// binder of the callee that holds it, and of a type of class `tracked`.
    fn token_taken(&self, id: LetId, scope: &[Option<TermId>]) -> Option<(TermId, usize)> {
        let store = &self.program.store;
        let data = store.let_data(id)?;
        let Some(Term::App(head, args)) = store.term(data.value) else {
            return None;
        };
        let Some(Term::Global(callee, ..)) = store.term(head) else {
            return None;
        };
        let binders = callee_binders(self.program, callee)?;
        let depth = scope.len();
        for (binder, &arg) in binders.iter().zip(store.terms(args)) {
            if binder.mark_shim() == Mark::Erased {
                continue;
            }
            let of_var = |ix: Ix| {
                depth
                    .checked_sub(ix.0 as usize + 1)
                    .and_then(|level| scope.get(level).copied().flatten())
            };
            let ty = match store.term(arg) {
                Some(Term::Var(ix)) => of_var(ix),
                // A field of a tuple in scope, by its type there.
                Some(Term::Proj(base, field, _)) => match store.term(base) {
                    Some(Term::Var(ix)) => of_var(ix).and_then(|tuple| match store.term(tuple) {
                        Some(Term::TupleTy(id, _)) => store
                            .telescope(id)
                            .and_then(|fields| fields.get(field as usize))
                            .map(|field| field.ty),
                        _ => None,
                    }),
                    _ => None,
                },
                _ => None,
            };
            if ty.is_some_and(|ty| is_token_type(self.program, ty)) {
                return Some((arg, depth));
            }
        }
        None
    }

    /// The mutations of the node itself.
    fn here(&mut self, term: TermId, node: Term, path: &Path, scope: &[Option<TermId>]) {
        let store = &self.program.store;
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
                self.token_again(term, ix, path, depth);
            }
            Term::App(head, args) => {
                let args = store.terms(args);
                for at in 1..args.len() {
                    if args[at - 1] != args[at] {
                        self.node(Mutation::SwapArgs, path, term, Make::SwapArgs(at - 1));
                    }
                }
                self.call(term, head, args, path, scope);
            }
            Term::Form(id) => {
                // A hypothesis of a branch is compared with the equation the
                // match gives by conversion, which reads the list and not its
                // proof (`lang.md` 2.6, 2.10): no proof there is asked.
                let in_hypothesis = path
                    .iter()
                    .any(|(_, slot)| matches!(slot, Slot::Hypothesis(..)));
                if let Some(Form::Sized(list, proof)) = store.form(id)
                    && !in_hypothesis
                {
                    let depth = scope.len();
                    // Another list whose length is an atom as this one's is,
                    // so that the two lengths are not the same by computation.
                    let open = !length_computes(self.program, self.through((list, depth)).0);
                    let other = self
                        .sized
                        .iter()
                        .rev()
                        .find(|(at, other, proof_there)| {
                            open && !length_computes(self.program, *other)
                                && !self.same_list((*other, *at), (list, depth))
                                && !same_claim(store, proof, *proof_there)
                                && liftable(store, *proof_there)
                        })
                        .map(|&(at, _, proof)| (at, proof));
                    if let Some((at, other)) = other {
                        let by = u32::try_from(depth - at).unwrap_or(u32::MAX);
                        let make = Make::SizedProof(other, by);
                        self.node(Mutation::SizedOtherProof, path, term, make);
                    }
                    self.sized.push((depth, list, proof));
                }
            }
            Term::Nat(_) => self.node(Mutation::NatSucc, path, term, Make::NatSucc),
            Term::Const(_, value) => {
                if let Some(other) = other_value_form(self.program, value) {
                    let make = Make::ConstValue(other);
                    self.node(Mutation::ConstOtherValue, path, term, make);
                }
            }
            Term::Lam(id, body) => {
                let binders = store.telescope(id).unwrap_or(&[]).to_vec();
                self.binders(term, path, &binders, |store, at| {
                    occurs(store, body, (binders.len() - 1 - at) as u32)
                });
            }
            Term::Let(id) => {
                // A binding written `ghost` only mentions its value (`lang.md`
                // 1.2): where the program runs and reads it, it is refused.
                if self.running()
                    && let Some(data) = store.let_data(id)
                    && data.written != Written::Ghost
                    && runtime_type(self.program, data.ty)
                    && runtime_use(self.program, data.body, 0, None)
                {
                    self.node(Mutation::LetToZero, path, term, Make::LetGhost);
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
                } else if self.running() {
                    // A state of the loop written `ghost`, read where the loop
                    // runs, and not only given to the next turn. The body
                    // stands under the states and then the name of the loop.
                    for (at, binder) in binders.iter().enumerate() {
                        let ix = u32::try_from(binders.len() - at).unwrap_or(u32::MAX);
                        if binder.mark_shim() != Mark::Erased
                            && runtime_type(self.program, binder.ty)
                            && runtime_use(self.program, data.body, ix, Some(0))
                        {
                            let make = Make::BinderMark(at, Mark::Erased);
                            self.node(Mutation::LoopToZero, path, term, make);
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

impl Finder<'_> {
    /// Whether two lists, each with the depth it stands at, are one list:
    /// the same tree once each name a `let` bound is read as its value, and
    /// a list given for an array as that list (`lang.md` 2.10).
    /// A list as what it is bound to, through the bindings, outward: a
    /// value stands at the depth of its binder. A name the checker bound
    /// for an index is read as the index it names (`lang.md` 4.2).
    fn through(&self, (term, depth): (TermId, usize)) -> (TermId, usize) {
        let store = &self.program.store;
        let (mut term, mut depth) = (term, depth);
        loop {
            let list = match store.term(term) {
                Some(Term::Form(id)) => match store.form(id) {
                    Some(Form::Sized(list, _)) => Some(list),
                    _ => None,
                },
                _ => None,
            };
            if let Some(list) = list {
                term = list;
                continue;
            }
            let Some(Term::Var(ix)) = store.term(term) else {
                return (term, depth);
            };
            let Some(level) = depth.checked_sub(ix.0 as usize + 1) else {
                return (term, depth);
            };
            let Some(Some(value)) = self.defined.get(level).copied() else {
                return (term, depth);
            };
            (term, depth) = (value, level);
        }
    }

    fn same_list(&self, first: (TermId, usize), second: (TermId, usize)) -> bool {
        let store = &self.program.store;
        let through = |at: (TermId, usize)| self.through(at);
        let (a, at_a) = through(first);
        let (b, at_b) = through(second);
        let by = |outer: usize, inner: usize| u32::try_from(inner - outer).unwrap_or(u32::MAX);
        let fields = &self.field_of;
        if at_a <= at_b {
            same_lifted(store, fields, (a, at_a), b, by(at_a, at_b), 0)
        } else {
            same_lifted(store, fields, (b, at_b), a, by(at_b, at_a), 0)
        }
    }

    /// Whether the walk stands where the program runs: in the body of a
    /// definition that runs, neither erased nor tracked, and in no erased
    /// position of it (`lang.md` 1.2).
    fn running(&self) -> bool {
        self.erased == 0
            && self.program.info.erased.get(self.global.index() as usize)
                == Some(&lus_term::check::Kind::Runs)
    }

    /// A binder whose value a call gave after it took a token: the use at
    /// `term` given the old token again. Where the use is an argument of a
    /// fact of `lang.md` 4.6, the fact is taken from the used token.
    fn token_again(&mut self, term: TermId, ix: Ix, path: &Path, depth: usize) {
        let Some(level) = depth.checked_sub(ix.0 as usize + 1) else {
            return;
        };
        let Some(Some((old, at))) = self.took.get(level).copied() else {
            return;
        };
        let store = &self.program.store;
        let builtins = self.program.signature.builtins();
        let facts = [
            builtins.global(Known::MemoryBounded),
            builtins.global(Known::MemoryApart),
            builtins.global(Known::MemoryHeldRangesDoNotOverlap),
            builtins.global(Known::MemoryAgree),
            builtins.global(Known::MemoryBelowFrozen),
            builtins.global(Known::MemoryPlaced),
        ];
        // The argument of a fact, the variable itself or a field of it.
        let mut holders = path.iter().rev();
        let mut holder = holders.next();
        if let Some(&(base, Slot::Base)) = holder
            && matches!(store.term(base), Some(Term::Proj(..)))
        {
            holder = holders.next();
        }
        let in_fact = holder.is_some_and(|&(holder, slot)| {
            matches!(slot, Slot::Arg(_))
                && matches!(store.term(holder), Some(Term::App(head, _))
                    if matches!(store.term(head), Some(Term::Global(id, ..)) if facts.contains(&Some(id))))
        });
        let mutation = match in_fact {
            true => Mutation::FactFromUsedToken,
            false => Mutation::TokenUsedAgain,
        };
        if !self.retaken.insert((level, mutation)) {
            return;
        }
        let by = u32::try_from(depth - at).unwrap_or(u32::MAX);
        self.node(mutation, path, term, Make::Replace(old, by));
    }

    /// The mutations of a call by what it calls: a part given to it, its
    /// keys, the target type of a `retype`, and the order of a proof of
    /// `Lexicographic`.
    fn call(
        &mut self,
        term: TermId,
        head: TermId,
        args: &[TermId],
        path: &Path,
        scope: &[Option<TermId>],
    ) {
        let store = &self.program.store;
        let builtins = *self.program.signature.builtins();
        match store.term(head) {
            Some(Term::Global(callee, ..)) => {
                if Some(callee) == builtins.global(Known::MemoryRetype) && args.len() == 4 {
                    self.node(Mutation::RetypeLarger, path, term, Make::RetypeLarger);
                }
                let Some(binders) = callee_binders(self.program, callee) else {
                    return;
                };
                for (at, binder) in binders.iter().enumerate().take(args.len()) {
                    let is_part =
                        former_of(self.program, binder.ty) == builtins.type_con(Known::MemoryPart);
                    // Only a part written out is swapped: another part is
                    // then another value. A part that computes, a sum of
                    // two halves, may be the whole it would be swapped for.
                    let written = lus_core::part::of_term(store, &builtins, args[at]).is_some();
                    // Only the part of a token breaks a rule when swapped: a
                    // later binder of a token type names it. A part that is
                    // data, as a value kept in a ghost map, may be any part.
                    let of_a_token =
                        binders
                            .iter()
                            .enumerate()
                            .skip(at + 1)
                            .any(|(later, held)| {
                                let index = u32::try_from(later - at - 1).unwrap_or(u32::MAX);
                                is_token_type(self.program, held.ty)
                                    && names_var(store, held.ty, index)
                            });
                    if is_part && written && of_a_token {
                        self.node(Mutation::PartSwapped, path, term, Make::PartArg(at));
                    }
                }
                self.keys_of_call(term, callee, &binders, args, path, scope);
            }
            Some(Term::Ctor(ctor, ..))
                if (Some(ctor) == builtins.ctor(Known::PreludeLexicographicLexicographicFirst)
                    || Some(ctor)
                        == builtins.ctor(Known::PreludeLexicographicLexicographicSecond))
                    && args.len() > 5
                    && !same_term(store, args[4], args[5]) =>
            {
                self.node(Mutation::LexReversed, path, term, Make::SwapArgs(4));
            }
            _ => {}
        }
    }
}

impl Finder<'_> {
    /// The mutations of the keys a call gives where it runs (`lang.md` 2.15,
    /// 4.10): an order that the instruction the key reaches does not admit,
    /// and a variable in place of the closed term.
    fn keys_of_call(
        &mut self,
        term: TermId,
        callee: GlobalId,
        binders: &[Binder],
        args: &[TermId],
        path: &Path,
        scope: &[Option<TermId>],
    ) {
        let store = &self.program.store;
        let keys: Vec<usize> = (0..binders.len().min(args.len()))
            .filter(|at| binders[*at].key)
            .collect();
        for &at in &keys {
            // An order is a value form, or a `constant` that carries one.
            let given = match store.term(args[at]) {
                Some(Term::Const(_, value)) => store.term(value),
                other => other,
            };
            if self.running()
                && let Some(Term::Ctor(ctor, ..)) = given
                && let Some(outside) =
                    order_refused_at(self.program, callee, at, &mut BTreeSet::new())
                && ctor != outside
            {
                let make = Make::ArgOrder(at, outside);
                self.node(Mutation::OrderNotAdmitted, path, term, make);
            }
            if self.running()
                && closed(store, binders[at].ty)
                && let Some(ix) = self.variable_of(binders[at].ty, scope)
            {
                let make = Make::ArgVar(at, ix);
                self.node(Mutation::KeyFromVariable, path, term, make);
            }
        }
    }

    /// The innermost variable of the closed type `ty` that a function or a
    /// loop bound, and not as a key: a value of the program that no
    /// compile-time choice fixes.
    fn variable_of(&self, ty: TermId, scope: &[Option<TermId>]) -> Option<Ix> {
        let store = &self.program.store;
        let depth = scope.len();
        (0..depth).rev().find_map(|level| {
            let mine = scope[level]?;
            let key = self.keys.get(level).copied().unwrap_or(false);
            let by_let = self.defined.get(level).copied().flatten().is_some();
            (!key && !by_let && closed(store, mine) && same_tree(store, mine, ty))
                .then(|| Ix((depth - 1 - level) as u32))
        })
    }
}

/// An order that the key at `at` of `callee` does not admit, when that key
/// is the order of an atomic instruction, or is passed on in its body to a
/// key that is, through any number of definitions (`lang.md` 2.15, 4.10).
/// `seen` holds the keys already followed.
fn order_refused_at(
    program: &Program,
    callee: GlobalId,
    at: usize,
    seen: &mut BTreeSet<(GlobalId, usize)>,
) -> Option<CtorId> {
    let binders = callee_binders(program, callee)?;
    if !binders.get(at)?.key || !seen.insert((callee, at)) {
        return None;
    }
    if let Some(list) = refused_orders(program.signature.builtins(), callee) {
        let number = binders[..at].iter().filter(|binder| binder.key).count();
        return list.get(number).copied().flatten();
    }
    let body = program.signature.global(callee)?.body()?;
    let level = u32::try_from(at).ok()?;
    passed_on(program, body, 0, level, seen)
}

/// An order refused by a key that `term`, under `depth` binders, gives the
/// variable at `level` to, as [`order_refused_at`] finds it.
fn passed_on(
    program: &Program,
    term: TermId,
    depth: u32,
    level: u32,
    seen: &mut BTreeSet<(GlobalId, usize)>,
) -> Option<CtorId> {
    let store = &program.store;
    let node = store.term(term)?;
    if let Term::App(head, args) = node
        && let Some(Term::Global(callee, ..)) = store.term(head)
    {
        for (at, &arg) in store.terms(args).iter().enumerate() {
            let given = match store.term(arg) {
                Some(Term::Const(_, value)) => store.term(value),
                other => other,
            };
            let is_ours =
                matches!(given, Some(Term::Var(ix)) if depth.checked_sub(ix.0 + 1) == Some(level));
            if is_ours && let Some(order) = order_refused_at(program, callee, at, seen) {
                return Some(order);
            }
        }
    }
    parts(store, node).into_iter().find_map(|(_, part, under)| {
        let depth = depth + u32::try_from(under.len()).unwrap_or(u32::MAX);
        passed_on(program, part, depth, level, seen)
    })
}

/// For an atomic instruction of `lang.md` 4.10, an order each of its keys
/// does not admit, in the order of its keys: `None` for a key that admits
/// any. A load reads and admits no `.Release`, a store writes and admits no
/// `.Acquire`, a fence admits no `.Relaxed`.
fn refused_orders(
    builtins: &lus_term::signature::Builtins,
    callee: GlobalId,
) -> Option<[Option<CtorId>; 2]> {
    let at = builtins
        .globals(lus_term::library::Known::INSTRUCTIONS)
        .iter()
        .position(|one| *one == Some(callee))?;
    // `load`, `store`, `compare_exchange` (`success`, then `failure`),
    // `read_modify_write` (`operation`, then `order`), `fence`.
    Some(match at {
        0 => [builtins.ctor(Known::AtomicMemoryOrderRelease), None],
        1 => [builtins.ctor(Known::AtomicMemoryOrderAcquire), None],
        2 => [None, builtins.ctor(Known::AtomicMemoryOrderRelease)],
        3 => [None, None],
        _ => [builtins.ctor(Known::AtomicMemoryOrderRelaxed), None],
    })
}

/// Another value form of the type of `value`, a value form: another
/// constructor with no field of a type with no parameter (`None` when it
/// has none), or the next number (`Some(None)`).
fn other_value_form(program: &Program, value: TermId) -> Option<Option<CtorId>> {
    let store = &program.store;
    match store.term(value)? {
        Term::Nat(_) | Term::Integer(..) => Some(None),
        Term::Ctor(ctor, ..) => {
            let signature = &program.signature;
            let former = signature.type_con(signature.ctor(ctor)?.type_con)?;
            if store.telescope_len(former.own_params) != 0 {
                return None;
            }
            former
                .ctors
                .iter()
                .copied()
                .find(|other| {
                    *other != ctor
                        && signature
                            .ctor(*other)
                            .is_some_and(|decl| store.telescope_len(decl.own_fields) == 0)
                })
                .map(Some)
        }
        _ => None,
    }
}

/// Whether a part of a node stands in an erased position: a type, a
/// motive, a hypothesis, an argument of an erased definition or one given
/// to an erased binder (`lang.md` 1.2).
fn erased_part(program: &Program, node: Term, slot: Slot) -> bool {
    match (node, slot) {
        (
            _,
            Slot::LetTy
            | Slot::Motive
            | Slot::Binder(_)
            | Slot::Hypothesis(..)
            | Slot::TupleTy
            | Slot::FixResult,
        ) => true,
        (Term::App(head, _), Slot::Arg(at)) => erased_arg(program, head, at),
        (Term::Let(id), Slot::LetValue) => program
            .store
            .let_data(id)
            .is_some_and(|data| data.written == Written::Ghost),
        _ => false,
    }
}

/// Whether the argument at `at` of a call of `head` is erased: the callee
/// is an erased definition, or its binder there is held at `ghost`, or it
/// is a decided hole, a proof applied to the locals of its site.
fn erased_arg(program: &Program, head: TermId, at: usize) -> bool {
    match program.store.term(head) {
        // A decided hole is a proof: nothing of it runs, and the locals it
        // is applied to are only mentioned (`lang.md` 1.2, 3.1).
        Some(Term::Decided(_)) => true,
        Some(Term::Global(callee, ..)) => {
            program.info.erased.get(callee.index() as usize) == Some(&lus_term::check::Kind::Erased)
                || callee_binders(program, callee)
                    .and_then(|binders| binders.get(at).copied())
                    .is_some_and(|binder| {
                        binder.mark_shim() == Mark::Erased || zero_type(program, binder.ty)
                    })
        }
        Some(Term::Ctor(ctor, ..)) => {
            let signature = &program.signature;
            let Some(decl) = signature.ctor(ctor) else {
                return true;
            };
            // A constructor of a type of class `ghost` is an erased callee: none
            // of its arguments is in the program (`lang.md` 2.3).
            if signature
                .type_con(decl.type_con)
                .is_some_and(|former| matches!(former.class, Some(Held::Zero)))
            {
                return true;
            }
            let params = signature.type_con(decl.type_con).map_or(0, |former| {
                program.store.telescope_len(former.own_params) as usize
            });
            match at.checked_sub(params) {
                None => true,
                Some(field) => program
                    .store
                    .telescope(decl.own_fields)
                    .and_then(|fields| fields.get(field))
                    .is_none_or(|field| {
                        field.written == Written::Ghost || zero_type(program, field.ty)
                    }),
            }
        }
        _ => false,
    }
}

/// True of a type whose former is of class `ghost`, which nothing of the program
/// holds (`lang.md` 1.2): a declared type written so, a declared function to
/// `ghost Type`, and a sort.
fn zero_type(program: &Program, ty: TermId) -> bool {
    let store = &program.store;
    let mut head = ty;
    while let Some(Term::App(inner, _)) = store.term(head) {
        head = inner;
    }
    match store.term(head) {
        Some(Term::Sort(..)) => true,
        Some(Term::TypeCon(id, ..)) => program
            .signature
            .type_con(id)
            .is_some_and(|decl| decl.class == Some(Held::Zero)),
        Some(Term::Global(id, ..)) => {
            let Some(mut at) = program.signature.global(id).map(|decl| decl.ty) else {
                return false;
            };
            while let Some(Term::Pi(_, body, _)) = store.term(at) {
                at = body;
            }
            matches!(store.term(at), Some(Term::Sort(_, SortClass::Zero)))
        }
        _ => false,
    }
}

/// Whether the variable `var` (a de Bruijn index at `term`) is read in a
/// position of `term` that runs. A form, a hole and a type read nothing that
/// runs; a part this reading does not know is taken to read nothing, so a
/// mutant is made only where the read is sure. A call of the variable
/// `skip`, the name of a loop, reads nothing of its arguments: it gives them
/// to the next turn.
fn runtime_use(program: &Program, term: TermId, var: u32, skip: Option<u32>) -> bool {
    let store = &program.store;
    let Some(node) = store.term(term) else {
        return false;
    };
    let one = match node {
        Term::Var(ix) => return ix.0 == var,
        Term::App(head, _) => {
            if skip
                .is_some_and(|skip| matches!(store.term(head), Some(Term::Var(ix)) if ix.0 == skip))
            {
                return false;
            }
            // A call of a `tracked` definition emits no code, so it reads
            // nothing of its arguments that runs (`lang.md` 1.2).
            if matches!(store.term(head), Some(Term::Global(callee, ..))
                if program.info.erased.get(callee.index() as usize)
                    == Some(&lus_term::check::Kind::Tracked))
            {
                return false;
            }
            false
        }
        // A `match` of one branch reads no tag, and is allowed on an erased
        // value (rule 5 of `lang.md` 1.3): its scrutinee is no read here.
        Term::Match(id) => store
            .match_data(id)
            .is_some_and(|data| store.branches(data.branches).len() < 2 && data.default.is_none()),
        Term::Let(_) | Term::Lam(..) | Term::Fix(_) | Term::Tuple(..) | Term::Proj(..) => false,
        _ => return false,
    };
    parts(store, node).into_iter().any(|(slot, part, under)| {
        let by = u32::try_from(under.len()).unwrap_or(u32::MAX);
        let unread = one && matches!(slot, Slot::Scrutinee);
        !unread
            && !erased_part(program, node, slot)
            && runtime_use(program, part, var + by, skip.map(|skip| skip + by))
    })
}

/// The level of the variable a branch of a `match` on a tuple takes apart,
/// with the number of its fields, where the `match` stands at `depth`.
fn tuple_taken_apart(
    store: &TermStore,
    id: lus_term::ids::MatchId,
    at: usize,
    depth: usize,
) -> Option<(usize, usize)> {
    let data = store.match_data(id)?;
    let branch = store.branches(data.branches).get(at)?;
    if branch.ctor.is_some() {
        return None;
    }
    let Some(Term::Var(ix)) = store.term(data.scrutinee) else {
        return None;
    };
    Some((depth.checked_sub(ix.0 as usize + 1)?, fields(store, branch)))
}

/// True of a type whose former surely holds something of the program: a
/// declared type of class `free`, `linear` or `tracked`, a declared function to
/// such a sort, or a tuple type with such a field that is not written `ghost`.
fn runtime_type(program: &Program, ty: TermId) -> bool {
    let store = &program.store;
    if let Some(Term::TupleTy(id, _)) = store.term(ty) {
        return store.telescope(id).is_some_and(|fields| {
            fields
                .iter()
                .any(|field| field.written != Written::Ghost && runtime_type(program, field.ty))
        });
    }
    let mut head = ty;
    while let Some(Term::App(inner, _)) = store.term(head) {
        head = inner;
    }
    match store.term(head) {
        Some(Term::TypeCon(id, ..)) => program
            .signature
            .type_con(id)
            .is_some_and(|decl| matches!(decl.class, Some(Held::Many | Held::One | Held::Tracked))),
        Some(Term::Global(id, ..)) => {
            let Some(mut at) = program.signature.global(id).map(|decl| decl.ty) else {
                return false;
            };
            while let Some(Term::Pi(_, body, _)) = store.term(at) {
                at = body;
            }
            matches!(
                store.term(at),
                Some(Term::Sort(
                    _,
                    SortClass::Many | SortClass::One | SortClass::Tracked
                ))
            )
        }
        _ => false,
    }
}

/// Whether a list's length may compute: it is written out, or built by the
/// functions of the prelude from one written out, or a repeat of a count
/// that is a number. Two such lists may have the same length whatever they
/// are; two that are not have lengths that are atoms.
/// Whether two proofs of the lengths of lists, each a decided hole, claim
/// the same length: a list that a name or a field stands for is then given
/// a proof of what its length already is, and nothing is broken.
fn same_claim(store: &TermStore, one: TermId, other: TermId) -> bool {
    let claimed = |proof: TermId| {
        let Some(Term::Decided(id)) = store.term(proof) else {
            return None;
        };
        let goal = store.decided(id)?.goal;
        let Some(Term::App(_, args)) = store.term(goal) else {
            return None;
        };
        store.terms(args).last().copied()
    };
    match (claimed(one), claimed(other)) {
        (Some(one), Some(other)) => same_tree(store, one, other),
        _ => false,
    }
}

fn length_computes(program: &Program, list: TermId) -> bool {
    let store = &program.store;
    let builtins = program.signature.builtins();
    match store.term(list) {
        Some(Term::List(..) | Term::Repeat(..) | Term::Ctor(..)) => true,
        Some(Term::App(head, args)) => match store.term(head) {
            Some(Term::Ctor(..)) => true,
            Some(Term::Global(id, ..)) if Some(id) == builtins.global(Known::PreludeReplicate) => {
                true
            }
            // The bytes of a value are cut to the size of its type by `fit`,
            // so their length is that size (`lang.md` 3.5).
            Some(Term::Global(id, ..))
                if [
                    builtins.global(Known::BytesToBytes),
                    builtins.global(Known::BytesContentBytes),
                ]
                .contains(&Some(id)) =>
            {
                true
            }
            Some(Term::Global(id, ..))
                if [
                    builtins.global(Known::PreludeAppend),
                    builtins.global(Known::PreludeTake),
                    builtins.global(Known::PreludeDrop),
                    builtins.global(Known::PreludeUpdate),
                    builtins.global(Known::PreludeContents),
                    builtins.global(Known::PreludeSetNth),
                ]
                .contains(&Some(id)) =>
            {
                store
                    .terms(args)
                    .iter()
                    .any(|arg| length_computes(program, *arg))
            }
            _ => false,
        },
        Some(Term::Form(id)) => match store.form(id) {
            Some(Form::Sized(list, _)) => length_computes(program, list),
            _ => false,
        },
        // A binding in front of a list, such as the `Frozen` of a constant
        // whose address it holds (`lang.md` 2.15), is unfolded: the length
        // is that of the list under it.
        Some(Term::Let(id)) => store
            .let_data(id)
            .is_some_and(|data| length_computes(program, data.body)),
        // A type names a top-level constant by its name, which unfolds to
        // its value where a step needs what it holds (`lang.md` 2.10): its
        // length is the length of its body.
        Some(Term::Global(id, ..)) => program.signature.global(id).is_some_and(|decl| {
            decl.kind == GlobalKind::Def
                && decl.unfold == Unfold::Transparent
                && decl
                    .body()
                    .is_some_and(|body| length_computes(program, body))
        }),
        _ => false,
    }
}

/// Two terms that are the same tree, the first written `by` binders further
/// out than the second: a variable free in the first, past the `under`
/// binders it opens itself, is the one `by` higher in the second.
fn same_lifted(
    store: &TermStore,
    fields: &[Option<(usize, u32)>],
    (outer, depth): (TermId, usize),
    inner: TermId,
    by: u32,
    under: u32,
) -> bool {
    let (Some(a), Some(b)) = (store.term(outer), store.term(inner)) else {
        return false;
    };
    // A field of a variable that a `match` on a tuple took apart, and the
    // binder of that field in its branch, are one value there (`lang.md`
    // 2.6). `at` is the depth the term stands at.
    let field = |term: Term, at: usize| {
        let free = |ix: lus_term::ids::Ix| {
            (ix.0 >= under)
                .then(|| at.checked_sub(ix.0 as usize + 1))
                .flatten()
        };
        match term {
            Term::Proj(base, number, _) => match store.term(base)? {
                Term::Var(ix) => Some((free(ix)?, number)),
                _ => None,
            },
            Term::Var(ix) => fields.get(free(ix)?).copied().flatten(),
            _ => None,
        }
    };
    let at = depth + under as usize;
    if let (Some(x), Some(y)) = (field(a, at), field(b, at + by as usize)) {
        return x == y;
    }
    // A list given for an array is that list, of its length (`lang.md`
    // 2.10), on either side.
    let sized = |term: Term| match term {
        Term::Form(id) => match store.form(id) {
            Some(Form::Sized(list, _)) => Some(list),
            _ => None,
        },
        _ => None,
    };
    if let Some(list) = sized(a) {
        return same_lifted(store, fields, (list, depth), inner, by, under);
    }
    if let Some(list) = sized(b) {
        return same_lifted(store, fields, (outer, depth), list, by, under);
    }
    let shallow = match (a, b) {
        (Term::Var(x), Term::Var(y)) => {
            return if x.0 >= under {
                x.0 + by == y.0
            } else {
                x == y
            };
        }
        (Term::Decided(x), Term::Decided(y)) => x == y,
        (Term::Form(x), Term::Form(y)) => x == y,
        (Term::Proj(_, x, _), Term::Proj(_, y, _)) => x == y,
        (Term::Global(x, ..), Term::Global(y, ..)) => x == y,
        (Term::TypeCon(x, ..), Term::TypeCon(y, ..)) => x == y,
        (Term::Ctor(x, ..), Term::Ctor(y, ..)) => x == y,
        (Term::Integer(t, x), Term::Integer(u, y)) => t == u && x == y,
        (Term::Nat(x), Term::Nat(y)) => store.nat(x) == store.nat(y),
        (Term::App(..), Term::App(..)) | (Term::Tuple(..), Term::Tuple(..)) => true,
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
            .all(|((_, x, opened), (_, y, _))| {
                let opened = u32::try_from(opened.len()).unwrap_or(u32::MAX);
                same_lifted(store, fields, (*x, depth), *y, by, under + opened)
            })
}

/// The binders of the type of a declared global, when it is a function.
fn callee_binders(program: &Program, callee: GlobalId) -> Option<Vec<Binder>> {
    let ty = program.signature.global(callee)?.ty;
    match program.store.term(ty)? {
        Term::Pi(id, _, _) => Some(program.store.telescope(id)?.to_vec()),
        _ => None,
    }
}

/// True of a type whose former is of class `tracked`: a declared type
/// written so, or a declared function to `tracked Type` (`lang.md` 1.2).
fn is_token_type(program: &Program, ty: TermId) -> bool {
    let store = &program.store;
    let mut head = ty;
    while let Some(Term::App(inner, _)) = store.term(head) {
        head = inner;
    }
    match store.term(head) {
        Some(Term::TypeCon(id, ..)) => program
            .signature
            .type_con(id)
            .is_some_and(|decl| decl.class == Some(Held::Tracked)),
        Some(Term::Global(id, ..)) => {
            let Some(mut at) = program.signature.global(id).map(|decl| decl.ty) else {
                return false;
            };
            while let Some(Term::Pi(_, body, _)) = store.term(at) {
                at = body;
            }
            matches!(store.term(at), Some(Term::Sort(_, SortClass::Tracked)))
        }
        _ => false,
    }
}

/// Two terms that are the same tree, variables and holes included.
fn same_term(store: &TermStore, left: TermId, right: TermId) -> bool {
    if left == right {
        return true;
    }
    let (Some(a), Some(b)) = (store.term(left), store.term(right)) else {
        return false;
    };
    let shallow = match (a, b) {
        (Term::Var(x), Term::Var(y)) => x == y,
        (Term::Decided(x), Term::Decided(y)) => x == y,
        (Term::Form(x), Term::Form(y)) => {
            x == y
                || match (store.form(x), store.form(y)) {
                    (Some(Form::Sized(l, p)), Some(Form::Sized(m, q))) => {
                        return same_term(store, l, m) && same_term(store, p, q);
                    }
                    _ => false,
                }
        }
        (Term::Proj(_, x, _), Term::Proj(_, y, _)) => x == y,
        (Term::Global(x, ..), Term::Global(y, ..)) => x == y,
        (Term::TypeCon(x, ..), Term::TypeCon(y, ..)) => x == y,
        (Term::Ctor(x, ..), Term::Ctor(y, ..)) => x == y,
        (Term::Integer(t, x), Term::Integer(u, y)) => t == u && x == y,
        (Term::Nat(x), Term::Nat(y)) => store.nat(x) == store.nat(y),
        (Term::App(..), Term::App(..)) | (Term::Tuple(..), Term::Tuple(..)) => true,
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
            .all(|((_, x, _), (_, y, _))| same_term(store, *x, *y))
}

/// True of a term [`lifted`] moves.
fn liftable(store: &TermStore, term: TermId) -> bool {
    match store.term(term) {
        Some(
            Term::Var(_)
            | Term::Decided(_)
            | Term::Global(..)
            | Term::TypeCon(..)
            | Term::Ctor(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Sort(..),
        ) => true,
        Some(Term::App(head, args)) => {
            liftable(store, head) && store.terms(args).iter().all(|arg| liftable(store, *arg))
        }
        Some(Term::Proj(base, _, _)) => liftable(store, base),
        Some(Term::Tuple(ty, fields)) => {
            liftable(store, ty)
                && store
                    .terms(fields)
                    .iter()
                    .all(|field| liftable(store, *field))
        }
        _ => false,
    }
}

/// `term`, written at some depth, read under `by` more binders: each
/// variable free in it moves up by `by`. A decided hole is closed and
/// stays. `None` for a node the walk does not move.
fn lifted(store: &mut TermStore, term: TermId, by: u32, under: u32) -> Option<TermId> {
    let origin = store.origin(term)?;
    let node = store.term(term)?;
    let made = match node {
        Term::Var(ix) if ix.0 >= under => Term::Var(Ix(ix.0 + by)),
        Term::Var(_)
        | Term::Decided(_)
        | Term::Global(..)
        | Term::TypeCon(..)
        | Term::Ctor(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_)
        | Term::Sort(..) => return Some(term),
        Term::App(head, args) => {
            let head = lifted(store, head, by, under)?;
            let list = store.terms(args).to_vec();
            let list: Vec<TermId> = list
                .into_iter()
                .map(|arg| lifted(store, arg, by, under))
                .collect::<Option<_>>()?;
            Term::App(head, store.add_terms(&list))
        }
        Term::Proj(base, field, name) => Term::Proj(lifted(store, base, by, under)?, field, name),
        Term::Tuple(ty, fields) => {
            let ty = lifted(store, ty, by, under)?;
            let list = store.terms(fields).to_vec();
            let list: Vec<TermId> = list
                .into_iter()
                .map(|field| lifted(store, field, by, under))
                .collect::<Option<_>>()?;
            Term::Tuple(ty, store.add_terms(&list))
        }
        _ => return None,
    };
    Some(store.add(made, origin))
}

/// The next mark up: `ghost` to `linear`, `linear` to `free`. Nothing is above `free`, and a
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
        let Some(body) = program
            .signature
            .global(global)
            .and_then(|decl| decl.body())
        else {
            continue;
        };
        let mut finder = Finder {
            program,
            global,
            certificates: &certificates,
            out: Vec::new(),
            took: Vec::new(),
            retaken: BTreeSet::new(),
            sized: Vec::new(),
            erased: 0,
            keys: own_keys(store, body),
            defined: Vec::new(),
            field_of: Vec::new(),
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
    // The entry of the table of actions turned over (rule 6 of `lang.md`
    // 1.3): an action called none, and a definition that runs or is
    // tracked called one. An erased definition is never an action, and its
    // entry is not asked.
    for &global in &program.targets {
        let index = global.index() as usize;
        let erased = program.info.erased.get(index) == Some(&lus_term::check::Kind::Erased);
        let has_body = program
            .signature
            .global(global)
            .is_some_and(|decl| decl.has_body());
        if has_body && (program.signature.is_action(global) || !erased) {
            out.push(Mutant {
                mutation: Mutation::ActionFlipped,
                edit: Edit::Action(global),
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

/// For each binder of a definition whose body is `body`, whether it is a
/// key. Keys stand on the binders of a definition at the top level only
/// (`lang.md` 2.15), the first locals of its body.
fn own_keys(store: &TermStore, body: TermId) -> Vec<bool> {
    let telescope = match store.term(body) {
        Some(Term::Lam(id, _)) => Some(id),
        Some(Term::Fix(id)) => store.fix_data(id).map(|data| data.telescope),
        _ => None,
    };
    telescope
        .and_then(|id| store.telescope(id))
        .map(|binders| binders.iter().map(|binder| binder.key).collect())
        .unwrap_or_default()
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
                .and_then(|c| store.telescope(c.own_fields))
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
        && store.term(head) == Some(Term::own_type_con(type_con))
    {
        each(store.terms(args));
    }
    for (_, part, _) in parts(store, node) {
        applications(store, part, type_con, each);
    }
}

/// True when `term` names the variable of index `ix` where it stands.
fn names_var(store: &TermStore, term: TermId, ix: u32) -> bool {
    let Some(node) = store.term(term) else {
        return false;
    };
    if let Term::Var(found) = node {
        return found.0 == ix;
    }
    parts(store, node).into_iter().any(|(_, part, under)| {
        let shifted = ix.saturating_add(u32::try_from(under.len()).unwrap_or(u32::MAX));
        names_var(store, part, shifted)
    })
}

/// True when `term` mentions the former `type_con`.
fn mentions(store: &TermStore, term: TermId, type_con: TypeConId) -> bool {
    let Some(node) = store.term(term) else {
        return false;
    };
    node == Term::own_type_con(type_con)
        || parts(store, node)
            .into_iter()
            .any(|(_, part, _)| mentions(store, part, type_con))
}

/// The head and the three arguments of a hypothesis written `Equal(A, l, r)`,
/// an application of a type former to three arguments.
fn equation(store: &TermStore, ty: TermId) -> Option<(TermId, [TermId; 3])> {
    let Some(Term::App(head, args)) = store.term(ty) else {
        return None;
    };
    if !matches!(store.term(head), Some(Term::TypeCon(..))) {
        return None;
    }
    match store.terms(args) {
        [a, l, r] => Some((head, [*a, *l, *r])),
        _ => None,
    }
}

/// What the index equations of a branch are made of: a constructor branch
/// whose one hypothesis is `Equal(T(params, indices), e, .C(fields))`, as a
/// branch whose unification solved every equation has it, on a type with at
/// least one index. Every term is one the walk below can move, with no
/// binder in it.
struct IndexParts {
    /// The one hypothesis.
    binder: Binder,
    /// The head of its `Equal`.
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

fn index_parts(store: &TermStore, branch: &lus_term::term::BranchData) -> Option<IndexParts> {
    let ctor = branch.ctor?;
    let [binder] = store.telescope(branch.hypotheses)? else {
        return None;
    };
    let (head, [ty, _, _]) = equation(store, binder.ty)?;
    let Term::App(former, args) = store.term(ty)? else {
        return None;
    };
    let Term::TypeCon(type_con, ..) = store.term(former)? else {
        return None;
    };
    let args = store.terms(args).to_vec();
    let parts = SIGNATURE.with(|signature| {
        let signature = signature.borrow();
        let signature = signature.as_ref()?;
        let decl = signature.type_con(type_con)?;
        let params = store.telescope_len(decl.own_params) as usize;
        let index_binders = store.telescope(decl.own_indices)?;
        let ctor_decl = signature.ctor(ctor)?;
        let results = store.terms(ctor_decl.own_result_indices).to_vec();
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
            fields: store.telescope_len(ctor_decl.own_fields),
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
        Some(Term::Var(_) | Term::Global(..) | Term::TypeCon(..) | Term::Ctor(..))
        | Some(Term::Nat(_) | Term::Integer(IntegerType::U64, _) | Term::Str(_) | Term::Sort(..)) => {
            true
        }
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
        .map(|ix| store.add(Term::Var(Ix(ix + by)), lus_term::ids::Origin::CHECKER))
        .collect();
    moved(store, term, &env)
}

/// The `Equal` of each index of the branch of `parts`, read under `by` more
/// binders than its hypothesis: `Equal(I, index, result)`, with `I` the type
/// of the index at the indices of `T` before it.
fn index_equations(
    store: &mut TermStore,
    parts: &IndexParts,
    by: u32,
    origin: lus_term::ids::Origin,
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
        .unwrap_or(lus_term::ids::Origin::CHECKER);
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
    data: lus_term::term::FixData,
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
    let origin = store.origin(at).unwrap_or(lus_term::ids::Origin::CHECKER);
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
        (_, Make::Replace(old, by)) => {
            return lifted(store, old, by, 0).unwrap_or_else(|| panic!("cannot move {old:?}"));
        }
        (Term::App(head, args), Make::PartArg(at)) => {
            let mut list = store.terms(args).to_vec();
            list[at] = other_part(store, list[at], origin);
            Term::App(head, store.add_terms(&list))
        }
        (Term::Form(id), Make::SizedProof(proof, by)) => {
            let Some(Form::Sized(list, _)) = store.form(id) else {
                panic!("no list with a length");
            };
            let proof =
                lifted(store, proof, by, 0).unwrap_or_else(|| panic!("cannot move a proof"));
            Term::Form(store.add_form(Form::Sized(list, proof)))
        }
        (Term::Let(id), Make::LetGhost) => {
            let mut data = store.let_data(id).unwrap_or_else(|| panic!("no let"));
            data.written = Written::Ghost;
            let copy = store.add_let(data);
            copy_entry(&mut info.let_marks, id.index(), copy.index(), Mark::Many);
            Term::Let(copy)
        }
        (Term::App(head, args), Make::RetypeLarger) => {
            let mut list = store.terms(args).to_vec();
            let two = store.add_nat(BigUint::from(2u8));
            let two = store.add(Term::Nat(two), origin);
            list[1] = store.add(Term::Array(list[1], two), origin);
            Term::App(head, store.add_terms(&list))
        }
        (Term::App(head, args), Make::ArgOrder(at, order)) => {
            let mut list = store.terms(args).to_vec();
            list[at] = store.add(Term::own_ctor(order), origin);
            Term::App(head, store.add_terms(&list))
        }
        (Term::App(head, args), Make::ArgVar(at, ix)) => {
            let mut list = store.terms(args).to_vec();
            list[at] = store.add(Term::Var(ix), origin);
            Term::App(head, store.add_terms(&list))
        }
        (Term::Const(written, value), Make::ConstValue(other)) => {
            let other = match (other, store.term(value)) {
                (Some(ctor), _) => Term::own_ctor(ctor),
                (None, Some(Term::Nat(id))) => {
                    let next = store.nat(id).cloned().unwrap_or_default() + 1u32;
                    Term::Nat(store.add_nat(next))
                }
                // The lowest bit turned: another number of the same width.
                (None, Some(Term::Integer(ty, bits))) => Term::Integer(ty, bits ^ 1),
                (None, other) => panic!("no number in the value form {other:?}"),
            };
            Term::Const(written, store.add(other, origin))
        }
        (node, make) => panic!("{make:?} does not apply to {node:?}"),
    };
    store.add(term, origin)
}

/// The type former a type names: the former itself, or a definition whose
/// body names it, as the checker keeps a name as written.
fn former_of(program: &Program, ty: TermId) -> Option<TypeConId> {
    let mut ty = ty;
    // A chain of names is as long as the definitions that name one another.
    for _ in 0..=program.signature.global_count() {
        match program.store.term(ty)? {
            Term::TypeCon(id, ..) => return Some(id),
            Term::Global(id, ..) => ty = program.signature.global(id)?.body()?,
            _ => return None,
        }
    }
    None
}

/// A part that is not `part`, a part written out: the half where `part` is
/// the whole, and the whole otherwise (`lang.md` 2.10).
fn other_part(store: &mut TermStore, part: TermId, origin: lus_term::ids::Origin) -> TermId {
    let builtins = SIGNATURE.with(|signature| {
        signature
            .borrow()
            .as_ref()
            .map(|signature| *signature.builtins())
            .unwrap_or_else(|| panic!("no signature"))
    });
    let one = BigUint::from(1u8);
    let whole = lus_core::part::literal(store, &builtins, &one, &one, origin)
        .unwrap_or_else(|| panic!("the library has no `Part`"));
    if lus_core::part::of_term(store, &builtins, part) != Some((one.clone(), one.clone())) {
        return whole;
    }
    lus_core::part::literal(store, &builtins, &one, &BigUint::from(2u8), origin)
        .unwrap_or_else(|| panic!("the library has no `Part`"))
}

/// The signature with the body of one global replaced. It is a copy, so
/// every table the checker made of the program stays as it was.
fn with_body(signature: &Signature, global: GlobalId, body: TermId) -> Signature {
    let mut out = signature.clone();
    out.replace_global_body(global, body)
        .unwrap_or_else(|error| panic!("cannot replace the body of {global:?}: {error}"));
    out
}

/// The signature with the entry of one global in the table of actions
/// turned over.
fn with_action_turned(signature: &Signature, global: GlobalId) -> Signature {
    let mut out = signature.clone();
    if out.is_action(global) {
        out.unset_action(global);
    } else {
        out.set_action(global)
            .unwrap_or_else(|error| panic!("cannot make {global:?} an action: {error}"));
    }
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
    let some_value = is_self(&program.names);
    let mains = &program.mains;
    // The changed global alone first: most mutants are refused there.
    if let Node::Global(id) = node
        && lus_kernel::check_program(store, signature, info, &[id], &some_value, mains).is_err()
    {
        return true;
    }
    let some = program.checked_with(node);
    if lus_kernel::check_program(store, signature, info, &some, &some_value, mains).is_err() {
        return true;
    }
    mutation.class() == Class::MustRefuse
        && some.len() < program.globals.len()
        && lus_kernel::check_program(store, signature, info, &program.globals, &some_value, mains)
            .is_err()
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
        Edit::Action(global) => {
            let signature = with_action_turned(&program.signature, *global);
            let asked = (&*store, &signature, &info);
            if refused(program, asked, Node::Global(*global), mutant.mutation) {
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
            let Some(original) = program
                .signature
                .global(*global)
                .and_then(|decl| decl.body())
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

/// What a walk of the corpus gives: for each mutation, how many mutants
/// were refused, accepted as the same program, and accepted as another; and
/// each mutant that must be refused and was accepted.
type Judged = (Vec<[usize; 3]>, Vec<String>);

/// What a mutant changes: a global, or a type former.
fn changed(mutant: &Mutant) -> Node {
    match &mutant.edit {
        Edit::Node { global, .. } | Edit::Action(global) => Node::Global(*global),
        Edit::Info(node, _) => *node,
    }
}

/// Asks the kernel about the mutants of every program of the corpus that
/// `asked` keeps, and with `one_each` only the first of each mutation in
/// each global or type former.
fn judge_corpus(asked: impl Fn(&Mutant) -> bool + Send + 'static, one_each: bool) -> Judged {
    lus_testkit::with_big_stack(move || {
        let mut seen = BTreeSet::new();
        let mut judged = (vec![[0usize; 3]; ALL.len()], Vec::new());
        for run in corpus() {
            judge_run(&run, &mut seen, &asked, one_each, &mut judged);
        }
        judged
    })
}

/// The same walk for the one run at `at` of the corpus, with the modules
/// the runs before it hold already mutated.
fn judge_one(
    at: usize,
    asked: impl Fn(&Mutant) -> bool + Send + 'static,
    one_each: bool,
) -> Judged {
    lus_testkit::with_big_stack(move || {
        let runs = corpus();
        let mut seen = seen_before(&runs, at);
        let mut judged = (vec![[0usize; 3]; ALL.len()], Vec::new());
        if let Some(run) = runs.get(at) {
            judge_run(run, &mut seen, &asked, one_each, &mut judged);
        }
        judged
    })
}

/// Asks the kernel about the mutants `asked` keeps of one run, its modules
/// not in `seen`, and adds them to `judged`.
fn judge_run(
    run: &Run,
    seen: &mut BTreeSet<String>,
    asked: &impl Fn(&Mutant) -> bool,
    one_each: bool,
    (counts, failures): &mut Judged,
) {
    let paths = &run.inputs;
    let program = load_program(run, seen);
    SIGNATURE.with(|slot| *slot.borrow_mut() = Some(program.signature.clone()));
    let list = mutants(&program);
    let mut taken = BTreeSet::new();
    let chosen: Vec<&Mutant> = list
        .iter()
        .filter(|mutant| {
            asked(mutant) && (!one_each || taken.insert((mutant.mutation, changed(mutant))))
        })
        .collect();
    for (mutant, verdict) in chosen.iter().zip(judge_all(&program, &chosen)) {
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
                Edit::Action(global) => format!("the table of actions at {global:?}"),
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

/// The verdict on each mutant, in order. The mutants are judged apart, so
/// they are shared among threads, each with its own copy of the store that
/// its mutants add their nodes to.
fn judge_all(program: &Program, chosen: &[&Mutant]) -> Vec<Verdict> {
    let workers = std::thread::available_parallelism()
        .map_or(1, std::num::NonZero::get)
        .clamp(1, 4);
    let mut verdicts: Vec<(usize, Verdict)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|worker| {
                std::thread::Builder::new()
                    .stack_size(1 << 30)
                    .spawn_scoped(scope, move || {
                        SIGNATURE.with(|slot| *slot.borrow_mut() = Some(program.signature.clone()));
                        let mut store = program.store.clone();
                        chosen
                            .iter()
                            .enumerate()
                            .skip(worker)
                            .step_by(workers)
                            .map(|(at, mutant)| (at, judge(program, &mut store, mutant)))
                            .collect::<Vec<_>>()
                    })
                    .unwrap_or_else(|error| panic!("cannot start a thread: {error}"))
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| {
                handle
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    });
    verdicts.sort_by_key(|(at, _)| *at);
    verdicts.into_iter().map(|(_, verdict)| verdict).collect()
}

/// The table of a walk, one row for each mutation.
fn table((counts, _): &Judged) -> String {
    let mut out = format!(
        "{:<38} {:>8} {:>8} {:>8}  class\n",
        "mutation", "refused", "same", "other"
    );
    for (mutation, row) in ALL.iter().zip(counts.iter()) {
        let class = match mutation.class() {
            Class::MustRefuse => "must refuse",
            Class::MayAccept => "may accept",
        };
        out.push_str(&format!(
            "{:<38} {:>8} {:>8} {:>8}  {class}\n",
            mutation.text(),
            row[0],
            row[1],
            row[2]
        ));
    }
    out
}

/// The mutations that break a rule and that the corpus has a place for, so
/// each is made there.
const MADE: [Mutation; 15] = [
    Mutation::DropBranch,
    Mutation::LetToZero,
    Mutation::LoopToZero,
    Mutation::TrackedToZero,
    Mutation::TrackedToMany,
    Mutation::TokenUsedAgain,
    Mutation::FactFromUsedToken,
    Mutation::PartSwapped,
    Mutation::SizedOtherProof,
    Mutation::RetypeLarger,
    Mutation::LexReversed,
    Mutation::OrderNotAdmitted,
    Mutation::KeyFromVariable,
    Mutation::ConstOtherValue,
    Mutation::ActionFlipped,
];

/// Every mutation that breaks a rule, made once in each global and type
/// former of the run at `at` of the corpus where it applies, is refused.
/// The table of the run is printed with `--nocapture`.
fn every_mutant_of_the_run_that_breaks_a_rule_is_refused(at: usize) {
    let judged = judge_one(
        at,
        |mutant| mutant.mutation.class() == Class::MustRefuse,
        true,
    );
    println!("{}", table(&judged));
    let (_, failures) = &judged;
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The corpus has a place for each mutation of [`MADE`]: some run of it
/// makes a mutant of each, which the test of that run judges. The runs are
/// read in order, as the tests of the runs read them, until each is found.
fn every_mutation_that_breaks_a_rule_is_made_in_the_corpus() {
    lus_testkit::with_big_stack(|| {
        let mut seen = BTreeSet::new();
        let mut missing: BTreeSet<Mutation> = MADE.into_iter().collect();
        // The library comes first and holds a place for most mutations.
        // A program of a few lines is written around one form, and is
        // loaded in a fraction of the time a long one takes, so the rest
        // are read from the shortest up: the places that only one such
        // program holds come long before the corpus ends.
        let mut runs = corpus();
        let size = |run: &Run| -> u64 {
            run.inputs
                .iter()
                .filter_map(|path| std::fs::metadata(path).ok())
                .map(|meta| meta.len())
                .sum()
        };
        if let Some(rest) = runs.get_mut(1..) {
            rest.sort_by_cached_key(size);
        }
        for run in runs {
            if missing.is_empty() {
                break;
            }
            let program = load_program(&run, &mut seen);
            SIGNATURE.with(|slot| *slot.borrow_mut() = Some(program.signature.clone()));
            for mutant in mutants(&program) {
                missing.remove(&mutant.mutation);
            }
        }
        if let Some(mutation) = missing.first() {
            panic!("no mutant of `{}` in the corpus", mutation.text());
        }
    });
}

/// Every mutant of the corpus, those that may be another well-typed program
/// too, counted for a reader. The table is printed, then each mutant that
/// breaks a rule and passes, and the status is 1 when there is one.
fn the_whole_table() {
    let judged = judge_corpus(|_| true, false);
    println!("{}", table(&judged));
    assert!(judged.1.is_empty(), "{}", judged.1.join("\n"));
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
        mains: mains_of(&fx.b.signature, &names_of(&fx.b)),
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

/// `function (n: Natural, k: Natural) -> Natural { match n { zero => k, successor(p) => p }
/// }`, each branch with its hypothesis, as a program of its own: every
/// hypothesis dropped is refused, and so is an equation read the other way:
/// the hypothesis is read before the branch refines `n`, where `n` is no
/// constructor (`lang.md` 2.6). `Natural` has no index, so no branch has index
/// equations.
fn the_hypotheses_of_a_branch_are_mutated() {
    let mut fx = fixture::Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let k = fx.many("k", nat);
    let ty = fx.b.pi(&[n, k], nat);
    // `zero` under [n, k], `successor` under [n, k, p].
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
        (Mutation::EquationReversed, Verdict::Refused),
        (Mutation::DropHypothesisOfBranch, Verdict::Refused),
        (Mutation::EquationReversed, Verdict::Refused),
    ];
    assert_eq!(found, expected);
}

/// `Count = type Count(n: Natural) { at_zero: Count(zero); at_succ(k: Natural):
/// Count(succ(k)); }` and `function (n: Natural, c: Count(n)) -> Natural { match c
/// { at_zero => zero, at_succ(k) => k } }`. Each branch solves `n`, so its
/// hypothesis is `Equal(Count(zero), c, at_zero)` or `Equal(Count(successor(k)), c,
/// at_succ(k))`, the type read under what it solved. Given the `Eq` of its
/// index in place of that one, it is refused (`lang.md` 2.6).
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
    let c_here = fixture::shift(&mut fx.b, c_ty, 1);
    let matched = fx.traced(matched, c_here);
    // The type of the scrutinee in each branch is read under what the
    // branch solved: `Count(zero)`, `Count(successor(k))`.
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
        (Mutation::EquationReversed, Verdict::Refused),
        (Mutation::IndexEquationsForSolved, Verdict::Refused),
        (Mutation::DropHypothesisOfBranch, Verdict::Refused),
        (Mutation::EquationReversed, Verdict::Refused),
    ];
    assert_eq!(found, expected);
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
        mains: mains_of(signature, &names_of(&tk.t.b)),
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
/// `List` is a `ghost type`, so the binder holds the tokens of the list only
/// while it writes `tracked`. Written `ghost`, or with nothing written, it only
/// mentions them, and both mutants are refused.
fn a_tracked_binder_made_zero_or_copyable_is_refused() {
    use lus_term::check::Kind;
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
    use lus_term::check::Kind;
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

fn an_old_token_used_again_is_refused() {
    assert_eq!(Mutation::TokenUsedAgain.class(), Class::MustRefuse);
    token_after_its_call(false).0.accepted();
    let (tk, f) = token_after_its_call(true);
    tk.refused(f, lus_kernel::Why::Marks);
}

fn a_part_swapped_in_a_mend_is_refused() {
    use forms::{Point, half, point, whole};
    assert_eq!(Mutation::MendOtherPart.class(), Class::MustRefuse);
    for part in [whole(), half()] {
        point(part.clone(), Point::Same).0.accepted();
        let (fm, f) = point(part, Point::AnotherPart);
        fm.refused(f, lus_kernel::Why::Mend);
    }
}

fn a_field_of_a_mend_replaced_by_the_access_of_another_field_is_refused() {
    use forms::{Point, point, whole};
    assert_eq!(Mutation::MendOtherField.class(), Class::MustRefuse);
    point(whole(), Point::Same).0.accepted();
    let (fm, f) = point(whole(), Point::OneFieldTwice);
    fm.refused(f, lus_kernel::Why::Mend);
    let (fm, f) = point(whole(), Point::PiecesSwapped);
    fm.refused(f, lus_kernel::Why::Mend);
}

fn the_frame_mark_of_one_cell_given_to_the_end_of_another_is_refused() {
    use forms::{TwoCells, two_cells};
    assert_eq!(Mutation::EndOtherFrame.class(), Class::MustRefuse);
    two_cells(TwoCells::Kept).0.accepted();
    let (fm, f) = two_cells(TwoCells::MarkOfTheOther);
    fm.refused(f, lus_kernel::Why::Mismatch);
}

/// A test of its own, under its name.
fn plain(name: &str, check: fn()) -> Trial {
    Trial::test(name, move || {
        check();
        Ok(())
    })
}

/// The tests: one for each run of the corpus, named
/// `every_mutant_that_breaks_a_rule_is_refused::<run>`, the check that the
/// corpus makes each mutation it has a place for, the tests of their own,
/// and the whole table, ignored.
fn main() {
    let arguments = Arguments::from_args();
    let mut trials = vec![
        plain(
            "every_mutant_that_breaks_a_rule_is_refused",
            every_mutation_that_breaks_a_rule_is_made_in_the_corpus,
        ),
        plain(
            "the_hypotheses_of_a_branch_are_mutated",
            the_hypotheses_of_a_branch_are_mutated,
        ),
        plain(
            "a_solved_branch_given_its_index_equations_is_refused",
            a_solved_branch_given_its_index_equations_is_refused,
        ),
        plain(
            "a_tracked_binder_made_zero_or_copyable_is_refused",
            a_tracked_binder_made_zero_or_copyable_is_refused,
        ),
        plain(
            "an_old_token_used_again_is_refused",
            an_old_token_used_again_is_refused,
        ),
        plain(
            "a_part_swapped_in_a_mend_is_refused",
            a_part_swapped_in_a_mend_is_refused,
        ),
        plain(
            "a_field_of_a_mend_replaced_by_the_access_of_another_field_is_refused",
            a_field_of_a_mend_replaced_by_the_access_of_another_field_is_refused,
        ),
        plain(
            "the_frame_mark_of_one_cell_given_to_the_end_of_another_is_refused",
            the_frame_mark_of_one_cell_given_to_the_end_of_another_is_refused,
        ),
        plain("the_whole_table", the_whole_table).with_ignored_flag(true),
    ];
    for (at, run) in corpus().into_iter().enumerate() {
        let name = format!("every_mutant_that_breaks_a_rule_is_refused::{}", run.name);
        trials.push(Trial::test(name, move || {
            every_mutant_of_the_run_that_breaks_a_rule_is_refused(at);
            Ok(())
        }));
    }
    libtest_mimic::run(&arguments, trials).exit();
}
