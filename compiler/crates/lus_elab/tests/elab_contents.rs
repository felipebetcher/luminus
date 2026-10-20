//! The steps of the contents (`lang.md` 3.1, "Contents") against the real
//! prelude: the functions, the lemmas and `eq_nat` are the ones
//! `std/prelude.lus` defines, found by the names the checker knows
//! (`lang.md` 2.11), and every proof a step builds is typed by the core.
//!
//! The binders of each question are the parameters of `probe`, a function
//! of a source beside the library, so their types are elaborated from the
//! grammar of the language.

use lus_core::check::typing::{Locals, type_of};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{CtorId, GlobalId, Ix, Lvl, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::Builtins;
use lus_core::term::Term;
use lus_core::value::Value;
use lus_decide::contents::{ContentNames, Scope, full, normalize, proof_of};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, top};

/// The parameters every question stands under, and the hypotheses among
/// them: `in_bounds`, `fits` and `in_left`.
const PROBE: &str = "\
probe = function (
    T: Type,
    items: List(T),
    spare: Nat,
    index: Nat,
    x: T,
    in_bounds: Lt(index, length(items)),
    j: Nat,
    cut: Nat,
    fits: Le(cut, length(items)),
    in_left: Lt(j, cut),
) -> Eq(index, index) {
    .Refl
};
";

/// The parameters of `probe` in order, so that a test names them.
const BINDERS: [&str; 10] = [
    "T",
    "items",
    "spare",
    "index",
    "x",
    "in_bounds",
    "j",
    "cut",
    "fits",
    "in_left",
];

/// The parameters that are hypotheses of a question.
const HYPOTHESES: [&str; 3] = ["in_bounds", "fits", "in_left"];

/// The disk with one file that is not on it, beside the library, so that the
/// silent `import prelude` finds `std/prelude.lus`.
struct WithSource {
    path: String,
    text: String,
}

impl Files for WithSource {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.path {
            return Ok(self.text.clone());
        }
        DiskFiles.read(path)
    }

    fn identity(&self, path: &str) -> Option<String> {
        if path == self.path {
            return Some(self.path.clone());
        }
        DiskFiles.identity(path)
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let mut found = DiskFiles.list(dir)?;
        if let Some(name) = self.path.strip_prefix(&format!("{dir}/")) {
            found.push(name.to_string());
            found.sort();
        }
        Some(found)
    }
}

fn ok<X>(result: Result<X, CoreError>) -> X {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

fn set<X>(found: Option<X>, what: &str) -> X {
    match found {
        Some(value) => value,
        None => panic!("the prelude sets no `{what}`"),
    }
}

/// A term written with the ids of the prelude and the names of [`BINDERS`].
enum E {
    V(&'static str),
    G(GlobalId, Vec<E>),
    C(CtorId, Vec<E>),
    T(TypeConId, Vec<E>),
}

use E::{C, G, T, V};

/// What one question needs: the core of the run, the ids, and the scope of
/// the parameters of `probe`.
struct Fx<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    names: ContentNames,
    b: Builtins,
    locals: Locals,
    hypotheses: Vec<(TermId, Value)>,
}

impl Fx<'_> {
    fn term(&mut self, e: &E) -> TermId {
        let add = |cx: &mut Cx, term: Term| cx.store_mut().add(term, Origin::CHECKER);
        let (head, args) = match e {
            V(name) => {
                let at = BINDERS.iter().position(|b| b == name);
                let at = set(at, name);
                let depth = BINDERS.len();
                let ix = u32::try_from(depth - 1 - at).unwrap_or(0);
                return add(self.cx, Term::Var(Ix(ix)));
            }
            G(id, args) => (Term::Global(*id), args),
            C(id, args) => (Term::Ctor(*id), args),
            T(id, args) => (Term::TypeCon(*id), args),
        };
        let head = add(self.cx, head);
        if args.is_empty() {
            return head;
        }
        let args: Vec<TermId> = args.iter().map(|arg| self.term(arg)).collect();
        let range = self.cx.store_mut().add_terms(&args);
        add(self.cx, Term::App(head, range))
    }

    fn value(&mut self, e: &E) -> Value {
        let term = self.term(e);
        ok(eval(self.cx, self.locals.env(), term))
    }

    fn scoped<X>(
        &mut self,
        inside: impl FnOnce(&mut Cx, &mut Scope<'_>) -> Result<X, CoreError>,
    ) -> X {
        let mut scope = ok(Scope::new(
            self.cx,
            &self.names,
            self.levels,
            &mut self.locals,
            &self.hypotheses,
        ));
        ok(inside(self.cx, &mut scope))
    }

    fn same(&mut self, a: &Value, b: &Value) -> bool {
        let at = ConvAt {
            depth: self.locals.depth(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        ok(convert(self.cx, self.levels, at, a, b, &mut NoSolving)).is_equal()
    }

    /// Checks that the core types `proof` as `Eq(A, from, to)`, `A` the type
    /// of `from`.
    fn typed(&mut self, proof: TermId, from: &Value, to: &Value) {
        let proved = ok(type_of(self.cx, self.levels, &mut self.locals, proof));
        let depth = self.locals.depth();
        let from_term = ok(quote(self.cx, depth, from, QuoteMode::Folded));
        let ty = ok(type_of(self.cx, self.levels, &mut self.locals, from_term));
        let eq = set(self.b.eq, "Eq");
        let head = self.cx.store_mut().add(Term::TypeCon(eq), Origin::CHECKER);
        let args = [
            ok(quote(self.cx, depth, &ty, QuoteMode::Folded)),
            from_term,
            ok(quote(self.cx, depth, to, QuoteMode::Folded)),
        ];
        let range = self.cx.store_mut().add_terms(&args);
        let wanted = self
            .cx
            .store_mut()
            .add(Term::App(head, range), Origin::CHECKER);
        let wanted = ok(eval(self.cx, self.locals.env(), wanted));
        assert!(
            self.same(&proved, &wanted),
            "the proof proves another equation"
        );
    }

    // Shorthands over the prelude.
    fn cell(&self, t: E) -> E {
        T(self.names.content, vec![t])
    }
    fn cells(&self, items: E) -> E {
        G(self.names.contents, vec![V("T"), items])
    }
    fn at(&self, c: E, i: E) -> E {
        G(self.names.content_at, vec![V("T"), c, i])
    }
    fn update(&self, c: E, i: E, v: E) -> E {
        G(self.names.update, vec![V("T"), c, i, v])
    }
    fn init(&self, v: E) -> E {
        C(self.names.init, vec![V("T"), v])
    }
    fn uninit(&self) -> E {
        C(self.names.uninit, vec![V("T")])
    }
    fn append(&self, l: E, r: E) -> E {
        G(self.names.append, vec![self.cell(V("T")), l, r])
    }
    fn replicate(&self, n: E, v: E) -> E {
        G(self.names.replicate, vec![self.cell(V("T")), n, v])
    }
    fn take(&self, n: E, c: E) -> E {
        G(self.names.take, vec![self.cell(V("T")), n, c])
    }
    fn length(&self, t: E, list: E) -> E {
        G(self.names.length, vec![t, list])
    }
    fn add(&self, a: E, b: E) -> E {
        G(set(self.b.add, "add"), vec![a, b])
    }
    /// The content of a `Vec` after `set(index, x)`.
    fn vec_after_set(&self) -> E {
        self.update(
            self.append(
                self.cells(V("items")),
                self.replicate(V("spare"), self.uninit()),
            ),
            V("index"),
            self.init(V("x")),
        )
    }
}

/// Elaborates the library with `probe` beside it and runs `test` in the scope
/// of the parameters of `probe`.
fn with_prelude(test: impl FnOnce(&mut Fx<'_>) + Send) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_probe_of_the_contents.lus");
        let files = WithSource {
            path: path.clone(),
            text: PROBE.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        let ctx = run.ctx_mut();
        let probe = (0..ctx.cx().signature().global_count())
            .map(GlobalId::new)
            .find(|&id| {
                ctx.cx()
                    .signature()
                    .global(id)
                    .is_some_and(|decl| ctx.text_of(decl.name) == "probe")
            });
        let probe = set(probe, "probe");
        let (cx, levels) = ctx.core_mut();
        let b = *cx.signature().builtins();
        let names = set(ContentNames::from_builtins(&b), "names of the steps");
        let ty = set(cx.signature().global(probe).map(|decl| decl.ty), "probe");
        let Some(Term::Pi(telescope, _, _)) = cx.store().term(ty) else {
            panic!("`probe` is not a function");
        };
        let binders = set(cx.store().telescope(telescope), "telescope").to_vec();
        assert_eq!(binders.len(), BINDERS.len());
        let mut locals = Locals::new();
        for binder in &binders {
            let ty = ok(eval(cx, locals.env(), binder.ty));
            locals.push_bound(ty);
        }
        let mut fx = Fx {
            cx,
            levels,
            names,
            b,
            locals,
            hypotheses: Vec::new(),
        };
        for name in HYPOTHESES {
            let proof = fx.term(&V(name));
            let at = set(BINDERS.iter().position(|b| *b == name), name);
            let ty = set(
                fx.locals.ty(Lvl(u32::try_from(at).unwrap_or(0))).cloned(),
                name,
            );
            fx.hypotheses.push((proof, ty));
        }
        test(&mut fx);
    });
}

#[test]
fn the_prelude_sets_every_name_of_the_steps() {
    with_prelude(|fx| {
        let eq_nat = set(fx.b.eq_nat, "eq_nat");
        assert_eq!(fx.names.eq_nat, eq_nat);
        assert!(fx.cx.signature().global(eq_nat).is_some());
    });
}

#[test]
fn a_read_over_a_write_goes_through_the_lemmas_of_the_prelude() {
    with_prelude(|fx| {
        let content = fx.vec_after_set();
        let at_index = fx.at(fx.vec_after_set(), V("index"));
        let (content, index) = (fx.value(&content), fx.value(&V("index")));
        let got = fx.scoped(|cx, scope| full(cx, scope, &content, &index));
        let Some((value, proof)) = got else {
            panic!("the cell set is not full");
        };
        let x = fx.value(&V("x"));
        assert!(fx.same(&value, &x));
        let (read, init_x) = (fx.value(&at_index), fx.value(&fx.init(V("x"))));
        fx.typed(proof, &read, &init_x);
    });
}

#[test]
fn a_split_is_a_match_on_eq_nat_of_the_prelude() {
    with_prelude(|fx| {
        // x written at `index` and at `j`: the cell at `index` holds x
        // whether or not `j` is `index`.
        let twice = |fx: &Fx<'_>| {
            fx.update(
                fx.update(fx.cells(V("items")), V("index"), fx.init(V("x"))),
                V("j"),
                fx.init(V("x")),
            )
        };
        let content = fx.value(&twice(fx));
        let index = fx.value(&V("index"));
        let got = fx.scoped(|cx, scope| full(cx, scope, &content, &index));
        let Some((value, proof)) = got else {
            panic!("the cell written twice is not full");
        };
        let x = fx.value(&V("x"));
        assert!(fx.same(&value, &x));
        assert!(matches!(fx.cx.store().term(proof), Some(Term::Match(_))));
        let read = fx.at(twice(fx), V("index"));
        let (read, init_x) = (fx.value(&read), fx.value(&fx.init(V("x"))));
        fx.typed(proof, &read, &init_x);
    });
}

#[test]
fn a_length_goes_through_the_lemmas_of_the_prelude() {
    with_prelude(|fx| {
        let length = fx.length(fx.cell(V("T")), fx.vec_after_set());
        let length = fx.value(&length);
        let normal = fx.scoped(|cx, scope| normalize(cx, scope, &length));
        let wanted = fx.add(fx.length(V("T"), V("items")), V("spare"));
        let wanted = fx.value(&wanted);
        assert!(fx.same(&normal.term, &wanted));
        let proof = fx.scoped(|cx, scope| proof_of(cx, scope, &normal));
        let Some(proof) = proof else {
            panic!("no proof of the length");
        };
        fx.typed(proof, &length, &wanted);
    });
}

#[test]
fn a_read_of_the_left_piece_of_a_split_goes_through_the_lemmas_of_the_prelude() {
    with_prelude(|fx| {
        let piece = fx.take(V("cut"), fx.cells(V("items")));
        let read = fx.at(fx.take(V("cut"), fx.cells(V("items"))), V("j"));
        let (piece, j) = (fx.value(&piece), fx.value(&V("j")));
        let got = fx.scoped(|cx, scope| full(cx, scope, &piece, &j));
        let Some((value, proof)) = got else {
            panic!("the left piece is not full");
        };
        let read = fx.value(&read);
        let depth = fx.locals.depth();
        let t = fx.term(&V("T"));
        let value = ok(quote(fx.cx, depth, &value, QuoteMode::Folded));
        let init = fx
            .cx
            .store_mut()
            .add(Term::Ctor(fx.names.init), Origin::CHECKER);
        let range = fx.cx.store_mut().add_terms(&[t, value]);
        let init = fx
            .cx
            .store_mut()
            .add(Term::App(init, range), Origin::CHECKER);
        let init = ok(eval(fx.cx, fx.locals.env(), init));
        fx.typed(proof, &read, &init);
    });
}
