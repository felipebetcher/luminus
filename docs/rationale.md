# Luminus: rationale

The reasons behind the rules of `lang.md`, under the same section numbers.
`lang.md` says what holds. This file says why, and what was tried and
rejected. It is edited whenever a rule changes; git keeps the history.

Each entry names the decision, then the reason.

## 0. Principle

**The trusted parts of the checker are listed in section 0.** "`extern` and `axiom` are the only trust boundary" was true of a program and silent about the checker. Binary `Nat`, the record-in-a-cell rule, the certificate checker and the instruction table are all believed, and a reader should not have to find that out.

## 1. Core theory

### 1.1 Multiplicities

**A binder with no mark is erased, and `0` is never written.** 264 of the 445 marks in the library were `0`. Without them the marks of a signature are exactly what exists at runtime, which is the first thing a reader of low-level code wants to see. One spelling, and a forgotten mark fails safe: the first runtime use is an error.

### 1.2 Where marks are written and where they are inferred

**Marks written on signatures only.** A signature is what a caller reads, and most have no body. Bindings and erased definitions are inferred by counting; the token rule makes that safe.

**Erased inference: three kinds of error mean "erased", and a cycle is a fixpoint.** "Fails only because of erased-mode operations" needed the list. A runtime use of a `0` name belongs in it: without it a lemma with unmarked parameters that returns one of them is an error and not an erased definition.

**A function with a `1` or `*` parameter is never inferred erased.** Inference exists so that a lemma, whose parameters carry no mark, needs no keyword. A marked parameter says the opposite: uses are counted, so the function runs. Reporting the three erased kinds there puts the error at the mistake. Left to inference, the mistake would erase the function, then each caller in turn, and surface far away or never, since `main` itself takes `1 world`.

### 1.3 Rules

**QTT with multiplicity only on binders.** The older design classified types by multiplicity too; that duplicated what binders already say.

**No `Prop` universe; proofs are `0` values.** One concept fewer. What is lost is definitional irrelevance, and it shows where a proof is an argument inside an index: `nth(items, index, in_bounds)` in the result of `get`. Two reads of one index then speak of two proofs. A lemma per such function closes it, `nth_same` in the prelude, and it is proved once.

**`Type` always erased; monomorphization.** No runtime type descriptors.

**A runtime `match` with no branch on an erased value is allowed when no constructor fits.** The value cannot be, so there is nothing to look at and nothing to run: the match is the refutation, as `nth` refutes `Lt(n, zero)`. Which constructors fit is what section 2.6 already decides for every branch, so the rule reads that table and adds no new one.

### 1.4 Universes

**Universe levels: one constraint graph, no cycle through `<`, no level polymorphism.** It is the oldest algorithm that works (typical ambiguity in Coq) and fits in a page. Level polymorphism buys the use of one definition at two levels that depend on each other, which no library here does, and costs level variables in every signature of the core. Levels are erased, so a later change cannot reach a running program.

## 2. Syntax

### 2.1 Grammar

**`;` ends every statement, `,` separates lists.** One rule, trivially parsed.

**Tokens: `//` comments, decimal numbers, six string escapes, fifteen reserved words.** The grammar used all of them and defined none. One spelling for each thing: no block comment, no digit separator, no second base. Other bases come with the integer layer if bytes need them.

### 2.2 Definitions

**Two words for what is assumed: `extern` exists at runtime, `axiom` does not.** One word was tried. It left two facts outside the source: that `Heap` has no size and `u64` has, and that `split` is no instruction and `flush(world)` is a call. The checker needs the first for `NoSize`, so it cannot sit in a backend table, and neither can be read off a type. Both words are the trust boundary, and a search for them finds all of it. A `type` with a private constructor and no fields would need no word, and would hide an axiom about memory as ordinary code.

**No extern returns `Empty`; `abort` is a definition with an `unbounded` loop.** In an erased position every count is 0, so a proof could call such an extern on the shadow of a `World`. A definition that may not end is never erased, so its `Empty` only exists where it runs. A `match` with no branches agrees with any usage, which is what lets the owned values in scope stay where they are.

**A top-level name is in scope after it is written, imports come first, one `import` for each module.** The library was already written this way. One order to read a file in, and a name that is used before its line is a spelling mistake far more often than a plan. Mutual recursion has the forward declaration.

**In the size check of an axiom every binder of a list counts, whatever its order.** A call gives every argument of a list at once, so `content` before `flat` is the same fact as `flat` before `content` (section 2.2). Ordering by hand would make the writer reorder a signature for the checker's sake.

**An axiom that fails its size check keeps its declared type.** The error stands at the declaration, where the mark and the type are. Erasing the axiom as well would make every runtime call of it a second error, LUS4002, that only echoes the first, which is what one error per definition is meant to prevent (section 8). Reporting at the declaration alone and erasing would leave the callers unchecked, and their own errors unseen until the axiom is fixed.

### 2.3 Application and implicit parameters

**Implicit iff erased and mentioned later; type formers explicit.** What the checker can find, you do not write; what identifies a type, you always write.

**Constructors omit type parameters.** Otherwise every `nil` needs its type.

**Pattern unification, plus argument by argument on stuck calls for erased unknowns only.** `vec.lus` needs `append(left, right)` solved against a known `append`, and two checkers would disagree on it. The extra step can pick one solution among several, which is harmless where nothing runs and is never done where something does.

**Constructors are looked up in the type that is expected or matched.** Type parameters already came from there. It removes qualified constructor names, lets two types share a name, and stops an unrelated constructor in scope from capturing a pattern variable.

**The extra unification step is taken last, first equation in source order, left to right, never undone.** The earlier text said two checkers would disagree. Backtracking would find more solutions and make the result depend on the search. A fixed order gives one solution or one error, and the error names the equation.

**Where a constructor and a definition share a name, the expected type decides.** `half` is both in the library. Patterns already worked this way, and an expression that follows another rule would be the surprise. The definition stays reachable through its module.

**An argument by name may stand anywhere in the list, and the order of arguments by name does not matter.** The writer is a model; a rule "the argument that gives the type must come first" is one more thing to guess, and a wrong guess is an error that has nothing to do with the program. Agda and Lean postpone an argument whose type is not known yet for the same reason. The cost is nil: the term keeps the order of the parameters.

**An equation that waits to the end is "cannot infer", not a mismatch.** It waits because an unknown is open, and nothing showed its two sides different. "Type mismatch" between two types with unknowns in them sends the writer to repair a type that may be right. "Cannot infer", at the hole or the call that made the unknown, with the waiting equations, says what to write: the argument by name.

**A runtime unknown is solved only by what holds where it stands.** In the branch where `b` is `a`, `?m = succ(a)` and `?m = succ(b)` are the same equation, and outside it they are two programs. An erased unknown may take either: it is checked and never runs. A runtime one that takes either makes what runs depend on how an equation was spelled. So it waits, and "cannot infer" asks the writer for the value.

**Two lambdas are the same when their binders are.** A lambda's binders are its type: `function (1 x: Nat) { x }` has the type `function (1 x: Nat) -> Nat` and nothing else, and the type `function (* x: Nat) -> Nat` is another type (1.1). Comparing the two lambdas by their bodies alone, under one fresh variable, would call them equal and let a type that mentions one stand for a type that mentions the other. So the binders are compared as those of two function types are, and then the bodies. Rejected: comparing lambdas by their bodies only, with the marks left to the types around them. The checker did that, and a second checker written from this text did not; the text now says which is right.

### 2.4 Inductive types

**One `type` construct, constructor result type optional.** Record, variant and empty are the same thing with one, many or no constructors.

**`Self` inside another former: polarity is computed for a `type`, and a declared former is positive in its `Type` parameters only.** Coq and Agda compute it for nested inductives, and Agda lets a postulate declare it (`POLARITY`). Here the declaration already is "what the checker assumes", so it needs no annotation, and for `CellPerm` and `Ptr` it is true. Any other argument is rejected: `Share(region, R)` with `Self` inside `R` would let a pool hold its own last share and strand its content.

**Inside a constructor only the parameters of the type are names.** A field of a constructor is kept under the parameters, which every value of the type shares. An index differs from value to value, so its name in the header could only mean a hidden field of each constructor that uses it. Hidden fields are what this language does not have: the constructor writes `k: Nat` and the reader sees it.

### 2.5 Functions

**Lambdas stay in runtime code, with capture.** Most of what a body uses here is erased context. A named function restates every hypothesis in its signature; a lambda captures them for free.

**Capture follows multiplicity: `*` lambdas capture `*` and `0`, `1` lambdas capture anything.** The binder already says what Rust needs `Fn` and `FnOnce` for. `FnMut` is state in and out, because mutation is rebinding.

**`1` on a lambda means exactly once.** No implicit destructors: an unused owned lambda would strand its captures. In exchange `1 body` proves the body ran. "Maybe call" takes `* f` plus explicit state, and a choice between consuming paths is a `match`.

**A body belongs to the nearest `function`.** `function (x: A) -> function (y: B) -> C { ... }` has two readings and a parser has to pick one without looking at types. The inner one is what a reader expects of a closing brace, and parentheses say the other.

### 2.6 `match`

**Nested patterns as surface sugar.** Core stays one level.

**An unreachable branch is an error, and that covers a misspelled constructor.** With fields a misspelling is already an error. Without, it is a catch-all, and either a later branch is unreachable or it covers exactly the intended case with no refinement. A lexical class for constructors was the alternative: types and constructors share a namespace here, so it ends in `MkVec`. Rust denies `bindings_with_variant_name` by default for the same class of bug.

**Index unification has five rules, and an open equation is an error.** "A branch that cannot unify is omitted" and "a branch that can never be taken is an error" both need an exact answer. An incomplete procedure that guesses is unsound one way and rejects good code the other. The rules are Agda's without its extensions, and what they cannot decide goes to a helper function or a lemma, where the program says it.

**A name or a path is taken apart at its own mark; any other scrutinee is bound first.** One rule for `match e`, `pattern = e;` and a path: the mark of a temporary is inferred like the mark of any binding, so nothing new is learned for it. It also makes a catch-all name the value and not compute it twice.

**Inference sees through the patterns.** The fields a pattern binds are paths of the scrutinee, as the fields of a record are, so what a branch does with them is what decides the binding's mark. Rejected: taking a binding with no mark apart at `1` and reading its fields against that. Then `x: Option(u64) = some(3); match x { some(v) => v == 3 .. }` was refused, since `v` holds a `1` field and `==` reads it any number of times, and `some(_)` on a dropped payload was refused too. Every program had to write `some((v, _))` or use the payload exactly once.

**A constructor has one branch, and a nested pattern covers its type alone.** Branches that overlap on a constructor (`succ(zero)`, `succ(succ(k))`) need a pattern matrix, whose output no longer looks like what was written. One branch for each constructor keeps the core `match` the source `match`, and the writer of the inner case analysis sees it as a `match`.

**A branch that never returns counts what it reads and is excused only what it leaves.** The excuse is for an owned value the branch does not consume: control never gets past `abort`, so nothing is lost. It is not an excuse for what the branch does read. A read there runs, so it is a use on that path: it raises an inferred mark like any use, and it adds to the uses before it on the same path. Rejected: leaving such a branch out of the count altogether and reading its uses against the mark afterwards. Then a value read only on the way to `abort` came out `0` and that read was refused against the `0`, so a correct program failed; and a `1` value consumed once before the branch and once inside it passed, a double free on the way out.

### 2.7 Blocks

**Pattern bindings, with and without `else`.** Most nesting came from taking apart types with one constructor. Both forms are defined by `match`, so the core does not grow.

**No mutable variables.** The type of a resource is its state and changes at almost every operation: `perm` has four types in `push`. An assignment that may change the type is a rebind. Mutation that is real is in memory, through `write`.

### 2.8 Termination

**No keyword for non-termination on definitions; the loop says `unbounded`.** Totality is still the default and dropping it is still visible, at the loop that drops it. Whether a definition may not end follows from that and is inferred. Writing it on every caller up to `main` added nothing. A `function` recurses structurally or not at all.

**`decreases` is sugar over `Acc` in the prelude, and the proof is a hole.** The core keeps one kind of recursion, and the trusted base does not grow: termination is a library, like memory. The word is the one Dafny, Verus and F\* use, which is what the target writer has seen. A symbol was considered: the grammar grows by the same production, and `<-` already means bind or assign elsewhere.

**What may not end is never erased, as an expression too, and a mention counts like a call.** Both gaps gave a closed proof of `Empty`: an `unbounded` loop in a binding with no runtime use was inferred `0` and never ran, and `apply(spin)` mentions `spin` without calling it.

**`decreases` on a `function`, and `Acc` over any order.** The same sugar as on a loop. `Acc(T, less, x)` with `Lex` and `wf_lex` gives lexicographic measures as a library, which is how Coq and Lean do it.

**"A piece" is defined by patterns, paths, transparent bindings and applied function fields.** It is what stops erased code from proving `Empty`, so it cannot be a sketch. The definition is the syntactic one of Coq's guard without its special cases. What it rejects takes `decreases`, which is the general tool. The core checks the recursion and keeps it, because the backend needs the function as written.

**A binding whose value may not end is at least `1`.** The value runs, so what it returns exists. Dropping it without a word would be the one silent leak in the language. `match absurd { };` is one line.

### 2.9 Modules and visibility

**`pub` per name and per constructor, private by default.** Resources only leave through exported consumers.

**`import module (names);`, qualified by default, never everything.** No quotes and no extension: a module is a file. A form that imports everything makes adding a `pub` name a breaking change and hides where names come from. `.` serves for modules and fields, and a binding may not take a module's name, which is the one way Go gets that wrong. The prelude is always in scope because the checker already knows its names.

**No prefix on exported names; the module qualifies.** `rc_new` and `pool_new` had a prefix because there was no import, and `vec.lus` had none, so `push` of two libraries collided. Now it is `rc.new`, `pool.open`, `vec.push`, as in Go and Zig. A file lists the names it wants bare, which is how `vec.lus` uses the memory operations.

### 2.10 Records: field paths

**`Ptr(T)` is typed, and a record in memory is its fields in memory.** `p->next` has to be one load. Without it a field is read by reading the record, which costs instructions and needs `Copy` of the whole. As a library it takes one hand-written axiom per record saying where each field is, and a wrong offset there is a memory bug in the trusted base. VST (`field_at`) and RefinedC build it in for the same reason. The cost: the checker knows `Ptr` and `CellPerm` by name, and field order is a commitment, as in C.

**Record update is gone.** `v.field = e;` followed by `v` says the same, with no special rule for a listed owned field. No example used it.

**Field paths, with usage counted per path.** Taking a record apart and building it again to touch one field was most of the text in `vec.lus`. A record is its fields, so ownership splits by field. It is defined by the irrefutable binding and the constructor, and it closed a gap: record update did not say where a replaced owned field went.

**The core has projection, and paths are projections.** The first text made a path a hidden pattern binding, so that the core had nothing new. But a path inside a type, as in `Lt(nat(vector.len), nat(vector.cap))`, has no block to put a binding in, and a binding changes what the checker knows about `v` while a read of one field should not. Projection without an eta rule is the small addition: it computes on a constructor and is stuck on a variable.

**A path on a permission needs the stored value taken apart, and the core has no eta rule for records.** The other way was to make every record equal to its constructor applied to its fields, in the conversion check. That is a rule in the trusted core for the sake of one line, and the line (`node(item, next) = stored;`) is erased and says what the program relies on.

### 2.11 Literals

**Literals typed by expectation; `nat(literal)` reduces.** Removes the `zero_u64`/`nat_zero` axioms and their casts.

**`Nat` kept in binary by the checker.** Needed by decided arithmetic, and it turns `pow2_64` from an extern into a literal.

### 2.12 Operators

**Operators for machine integers only, fixed table.** Each is one instruction and none can be a user call, which was the reason operators were left out. `+` compiles only with a proof that it fits.

**Integers: one type per width, no implicit conversion, `Int` in the prelude, wrapping by name, `*` for the product.** C's promotions are a known source of bugs, and Zig, Rust, Austral and Verus have none. Wrapping is rare, so it is `add_wrap_u64` and not an operator. `*` cannot be confused with the mark: a mark starts a binder and an expression never starts with `*`. `/` and `%` by a literal stay decided; a product of two variables does not, and takes a proof or `mul_u64_checked`, as in Verus, which turns nonlinear arithmetic off by default. The library part is not written yet.

### 2.13 Tuples

**Tuple types replace the pair types of the library.** `Pair`, `Sigma`, `Exists`, `Refined` and `Pack` were one idea, fields with marks where a later one may depend on an earlier one, written five times with predicates encoded as lambdas. Signatures are what a person reads, and they were the ugliest part.

**A tuple field is named through the tuple's self name, never bare.** Rebinding makes results reuse parameter names, so a bare name would let a field hide a parameter silently. Same mechanism as `function self` and `type Self`.

**`tuple` is a keyword, not a form of `type`.** A `type` whose body lists fields was tried on paper and read as a nominal declaration; tuples are structural. Constructor fields keep bare names.

**No unnamed tuple fields, no `()` for `Unit`, no `in` clause on `match`.** Two spellings of one type; one more production for one line of prelude; indices are unified, and a helper function covers the stuck case.

### 2.14 `loop`

**`loop` is a function called where it is written; the back edge is a call.** A loop must give, at the back edge, the new value of every state variable and the new proof of every fact about them. There is no SMT solver to find those proofs again, so they are passed by hand, and an argument list is where they go. It is also what the backend builds: a block with parameters. ATS has both forms and recommends this one.

**The name of a `loop` is callable in tail position only, and that is checked.** Constant stack is what makes it a loop, so the reader must not have to check it. There are no implicit destructors, so nothing runs after the call and every syntactic tail call is a real one. A `function` may still recurse on the stack.

**Loop state carries no marks, and types only where they are the invariant.** Section 1.2 already says marks are written where there is no body. The type of the first value is right whenever it mentions no other state variable. A wrong guess is a type error at the first call, never unsound. A variable that is only passed on has no use to count, since that use counts at its own mark. It is `1` exactly when erasing it would strand its first value, which only a loop with no exit can do.

**Every loop says how it ends, and `decreases _` tries a fixed list of measures.** A loop with no clause is an error, so termination is never dropped by forgetting. Writing the width of a range on every loop is noise, so the checker may be asked. The list is finite and each check is decided: a hole like any other, filled or "cannot infer".

**No `for` and no iterator protocol in the language.** `for x in v` calls a user's `next` that nobody wrote down, and finding that `next` is instance search. An iterator over a `Vec` is a resource, so every exit has to say where it goes, and then it is loop state. The bounds check that iterators remove in Rust is already gone here. A protocol can be a library convention used inside a `loop`.

**No loop call that names only what changed.** A second spelling of a call. Repetition costs a language model little and ambiguity costs it a lot.

## 3. Proofs

**Lemmas are proved, not assumed.** An unproved lemma is an axiom in disguise.

**A hole of a function type to a proposition is decided under its parameters.** `pool.new` asks for `flat: function (shares: Nat) -> NoSize(R(shares))`, a fact about every `shares`. Writing a lambda around `_` says nothing the type does not say already, and the parameters are hypotheses like the variables in scope, which the decision already reads.

### 3.1 Decided arithmetic

**The checker decides linear arithmetic; nothing else is automated.** Bounds and overflow are most of what machine code proves, and the fragment is decidable: a proof or a counterexample, never a timeout. It lives in the erased layer, so it hides nothing that runs.

**The arithmetic procedure emits a certificate, and a small checker verifies it.** A unary derivation about `2^64` cannot be written down, and that was the reason to trust the whole procedure. A certificate needs no such derivation: it is sums, divisions and case splits over big integers. The complete search is thousands of lines and the certificate checker is a page, so the trusted part shrinks by that much. Rocq's `lia` is built the same way.

**A decided proof is written `_`; the keyword `arith` is gone.** `_` already meant "the checker finds it", and operators already asked for these proofs without a word. One spelling also covers a later procedure for `List`. In a runtime position a hole is still unification only, so no value that runs is ever guessed.

**`nat_inj` is assumed, and `Not(Eq(u64, a, b))` is read as numbers.** It is true of the machine and cannot be proved, since `u64` and `nat` are extern. Without it the `no` branch of `==` tells the arithmetic nothing.

**A `decided` term is equal to any other with the same goal.** The procedure can find different certificates for one goal, and a term that depended on which would make two reads of one index differ by luck. These goals are facts about numbers with nothing to tell their proofs apart, so nothing is lost. It is not a `Prop` universe: a proof written by hand is still compared as a term.

**The cost of `sub` is stated, and there is no limit on it.** A limit on case splits would be a third outcome next to the proof and the counterexample, and 3.1 promises two. Lazy splits and setting aside unrelated hypotheses keep every library goal small. A goal that is slow has many truncated subtractions in it, and the repair is visible: fewer hypotheses in scope, or a lemma.

### 3.2 Decided equality

**Equalities are decided by congruence closure and emit a term.** The chains of `trans`, `sym` and `cong` were the longest proofs in `vec.lus`, and language models do worst where every step is an explicit proof term: on the same tasks, 27% in Lean, 44% in Verus and 82% in Dafny (Bursuc et al., 2025). Verus has a solver and sits in the middle, so automation is not the whole story, but the routine steps are where it helps. Congruence closure is decidable and complete for ground equations, and its output is checked by the core. A normalizer with built-in `List` rules was considered: the rule set is a choice that can be wrong, and the closure needs none.

**Congruence only at positions that nothing depends on.** `cong` cannot be stated for a position that a later type mentions without an equality between values of two types, and that brings a second equality, its lemmas and uniqueness of identity proofs into the core. Lean pays that price. Here the dependent positions are the indices of `nth` and its kin, and a lemma for each was already the rule (`nth_same`).

### 3.3 No size

**`NoSize` is a judgment the checker decides, not a keyword on the type.** ATS has `dataview` and Verus has `tracked`. Here it is a proposition filled by a hole, like `Copy` and like arithmetic: written where it is demanded, so the error is there, and no new construct. The rule that constructors must not unify is what tells `Dec`, which needs its tag, from a permission with two shapes, which does not.

**A hypothesis about a family of types counts for each of its instances, found by first-order matching.** `pool.new` cannot name the one type its content has, only every `R(shares)` at once (section 3.3). Matching with the parameters of the hypothesis as the only unknowns is decided and never solves a name of the program; unification would, and "does this hypothesis cover this type" must not.

**`Self` is the former at the same type parameters.** Reading every application of the former as `Self` made `Box(Box(u64))` sizeless while `Box(u64)` had one word: the inner box is an argument, not the type being defined, and its `u64` is there at runtime. Value parameters and indices are left free: `Chain(next, tail)` inside `chain_node` has another `head` at every node, and comparing it would make the walk into a chain never end; a size cannot depend on an erased value, so only a `Type` or a family can change it.

**A parameter that the matching does not bind leaves the hypothesis out.** `function (absurd: Empty) -> NoSize(u64)` can always be written and can never be applied, so counting it would make `u64` sizeless. Whether a parameter can be supplied is a question about inhabitants that the size judgment does not ask; leaving the hypothesis out loses a proof at most and never makes one up.

### 3.4 Equal types

**A mismatch between equal types is closed by the checker.** It only acts where there was an error, only with decided procedures, and only on erased arguments, so nothing that runs is affected and failure is the old error plus the equation. It removes the casts whose target type is already written.

**An inserted cast goes one position at a time, and stops where a family is not a type.** Finding which occurrences to abstract is higher-order and has no best answer. One position at a time has one answer. Every cast that the library lets the checker insert has this shape.

## 4. Resources

### 4.2 Tokens

**Allocation consumes a `Heap` token, separate from `World`.** Closes the "resource from nothing" hole; keeps memory libraries independent of effects.

**Freeing takes a `Block` token next to the permission.** `split` cuts a permission into parts, and each part has the type of a small block. With the permission alone, `free_array` accepted one half and the other half still wrote into the freed memory. The token comes from the allocation, says how many cells it has, has no size, and cannot be cut. ATS does the same with `mfree_gc_v`.

### 4.3 Copyable data

**Copyable scalars via `*` binders.** The QTT-native way. `Copy(T)` stays a marker for `read`.

### 4.6 Reading without owning

**Fractions on memory permissions now, and no borrowing construct.** Two readers, static data and threads all need a read-only part of a permission. Adding the index later changes every memory signature and every client; now it costs the word `whole` in a type. Fractional permissions are settled theory (Boyland; VeriFast, Viper). A lambda that receives the borrowed value does not work here, because its body is never in tail position.

## 5. Compilation

**A function value is a code address plus captures by value; static dispatch is not guaranteed.** The C trade: what you read is what runs, and the optimizer removes the indirection when it sees the target. A keyword for compile-time parameters and placement rules in the style of Futhark were both considered and rejected as more language than the gain was worth.

**The backend's table only says which externs are instructions.** "One instruction" for `+` and "an extern becomes an external symbol" could not both hold. An instruction is something the backend knows how to emit, so that knowledge is its own. What produces nothing is an `axiom` and is in the source. An extern outside the table is a C symbol.

**Every runtime binder has a layout that erased values cannot change.** Without it "inductives get a fixed layout" and "`cast` compiles to its argument" do not follow: a type computed by `match` on an erased `Nat` has two sizes.

**A tail call inside a recursion cycle is a jump.** The stack only grows without bound through recursion, and the cycles are known from self names and forward declarations. No keyword and no new error.

**An owned parameter that is returned is updated in place.** Consume-and-return is the only way to read, so it has to be free for a record of any size. Ownership gives the exclusivity that `inout` needs in Swift and Hylo.

**Layout is the C struct of the target, padding included.** "Laid out as a C struct" already meant it. Said in full because `ptr.field` is an offset and an `extern` symbol reads the same bytes.

**A recursive call may not build a lambda over a function value.** The struct of a lambda is a type that monomorphization copies the callee for. A lambda that captures the function parameter it sits under has a larger type at each turn, which is polymorphic recursion in another form. Rust meets the same limit and reports it as a recursion depth.

**A `Type` field forbids a layout only where a runtime field's type mentions it.** What the rule guards is that a layout never depends on an erased value; a `Type` field that no runtime field mentions changes nothing about the bytes, so `tagged(T: Type, * n: u64)` is one word. Reading the rule as "any `Type` field" would refuse it for no gain.

**An `extern` type the backend does not know has no layout.** Section 2.2 says an `extern` type gets its layout from the backend, and the backend has a table (`u64`, `Ptr`, `Str`); a type outside it would need a size the source cannot state, and inventing one would be a memory bug inside the trusted base.

**A C symbol has one type, LUS6006.** The linker binds one name to one prototype; two prototypes for one name would be a call with the wrong arguments somewhere, which C leaves undefined. A generic `extern` called at two layouts is the same fact from inside the language.

**A function value with captures may not be stored or returned, and the lowering says so with LUS6007.** The rule was in section 5 from the start; the code is the lowering's, since whether a lambda has runtime captures is known only after erasure. Without the error a closure of two words in a field of one shifts every field after it and the program reads the wrong value: the mistake would be silent, which is the one thing the checker exists to prevent.

**A binder of a family of types is monomorphized like a `Type` binder, and a type's variables are not part of an instance.** `cast` binds `1 value: Family(from)`: with `Family` left out of the instance the value has no layout, and `cast` could not compile to its argument. A family is erased (rule 3 of 1.3), so keying on it costs nothing at runtime. A type argument such as `Vec(u64, items)` names `items`, an erased variable of the caller; the layout cannot depend on it (section 5, "every runtime binder has a layout that erased values cannot change"), so folding every such variable into one placeholder gives one instance where a literal reading would give one per call site.

**A type that holds itself by value in a runtime field has no layout.** `List(T)` and `Nat` are the specification of a program, not its data: a linked structure at runtime holds the address of its next node, and a count is a `u64`. A layout for them would need a hidden pointer or a hidden allocation, which the language never makes. The checker still accepts a loop over a `List` state (section 2.14 lists `length(x)` as a measure), and `lus build` refuses it with LUS6002: the split keeps the checker's rules about types and the backend's rules about memory apart.

**A type that holds itself at a larger type has no layout either.** `Nest(T)` holding `Nest(Pair(T))` has a finite value at each `T` and no finite layout for the family, and a layout is computed per type: the walk would build a struct for `Nest(Pair(Pair(..)))` without end. The test mirrors polymorphic recursion (LUS6004): the former met again at a `Type` argument that strictly contains the earlier one. A `Nat` index that grows and ends (`Down(k)` choosing `Unit` at `zero`) is finite and is not refused.

**Polymorphic recursion has its own code, LUS6004, found in two ways.** An instance larger at every position and strictly larger at one is the common case and is named exactly, with the two instances, so that the writer sees which call grows the type; `f(A, B)` calling `f(B, A)` is not larger and ends, so it is not refused. A growth that no pointwise test sees (`f(A, B)` calling `f(B, List(A))`) is caught by a bound on the depth of the chain of instances, which the error also names as this code: the text of section 5 promises that monomorphization ends, and a bound is the only test that promises it for every shape.

**`main` has one type, and a wrong one is LUS6005.** `function (1 world: World) -> World` is the whole contract with the world: every effect goes through the token, and a `main` of another type would have to be given something the runtime does not have.

## 6. System library

**`succ_u64` requires `succ(nat(x)) < 2^64`.** The earlier `nat(x) < 2^64` was always true and did not prevent overflow.

**Allocation returns an `Option`.** `malloc` can fail, so an extern that always returns a permission has a false type, and every guarantee rests on the externs being true. A primitive that reports failure also costs nothing over one that stops: stopping is `abort` in the `none` branch, and the reverse cannot be written.

**`close` in `pool.lus` needs a share outside.** A pool closed with none can never be opened again. With a content family that ignores its index that was a function that drops any owned value, and with it went "no leak", "the body ran" for `1 f`, and "a handle cannot be forgotten".

**Library names: `Ptr`, `CellPerm`, `ArrayPerm`, `CellState`, `as_cell`, `as_array`.** They were `Loc`, `PointsTo`, `Arr`, `Mem`, `cell`, `uncell`. A name says what the thing is, in the words of C, Rust, Lean or Verus where they have one. An address with no permission is a raw pointer, and `null` already said so. `Arr` read as the array itself, and it is a permission of no size. `PointsTo` is the name of a relation, and with `T` first it did not read as one. Every variable of these types was already called `perm`. `cell` is what a program calls a variable. The names of Lean, Coq, Agda and Rust stay as they are: `Eq`, `refl`, `Acc`, `Dec`, `Option`, `Vec`.

**The index of `split` and `join` is erased and implicit.** An axiom that produces no code takes no runtime value (section 2.2), and `split_at` is only read by the types. It is mentioned in a later parameter, so it is implicit (2.3): the proof `split_ok` names it when it is a lemma, and a call whose proof is a hole writes `split_at: vector.len`.

## 8. Errors

**Errors are part of the reference.** The writer is a language model, and what it reads back decides whether it can fix its code (section 8).

**One error for each definition, stable codes, JSON by line.** A model repairs a root cause better than its echoes, and most errors after the first in a dependently typed definition are echoes. Retries help little after the first few (DafnyBench), so the first message has to be complete. A code that never changes lets a model, and a test, name an error without matching prose.

**Three codes for "this only works erased".** A model has to tell "I forgot a mark" (LUS4001 at `0`) from "this lemma cannot run" (LUS4002) and from "this value is not there to look at" (LUS4003). The repairs differ: add a mark, move the call into a type or a proof argument, or pass a runtime test.

**One code for the kernel.** A second checker runs over the core after the checker, and infers nothing: it takes the core and the checker's answers and says yes or no (`compiler.md` 1). When it says no to a definition the checker accepted, one of the two is wrong, and the program is not: no repair by the writer is right. So the refusal is one code of a phase of its own, and its message says it is a bug in the compiler. Rejected: reporting the kernel's refusal under the code of the pass that disagreed, which would send the writer to repair a program that has no error.

**The kernel runs only on a run with no other error.** A definition that mentions a failed declaration is still checked, against the type that declaration claims, so that the run reports more (the paragraph above on what a run reports). That check reads a declaration the language refused as if it held: an axiom that hands over a `u64` at `*` keeps its type after its LUS6001, and a call to it is accepted against that type. The kernel has no notion of a failed declaration, and must not have one, since reading the axiom as declared is exactly what it refuses. So on a run with an error it would refuse the callers of every failed declaration, one LUS7001 each, in a run that already has the one error the writer must repair. Rejected: giving the kernel only the definitions that mention no failed declaration, transitively. That needs a walk over the mentions, and what it buys is a report of a compiler bug in a run the writer has to repair first anyway.

**Codes that start with 9 are limits of the compiler.** A model that reads LUS2001 repairs its program. One that reads "too deep" or "not built yet" must not: nothing in the program is wrong, and a repair would make it worse. A family of its own says so in the first digit.
