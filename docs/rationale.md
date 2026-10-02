# Luminus: rationale

The reasons behind the rules of `lang.md`, under the same section numbers.
`lang.md` says what holds. This file says why, and what was rejected. It is
edited whenever a rule changes; git keeps the history.

Each entry names the decision, then the reason, then what was rejected. A
reason is given once, in the section of its rule, and other sections cite it.

## 0. Principle

**The trusted parts of the checker are listed.** "`extern` is the only trust boundary" is true of a program and silent about the checker. Its parts that are believed are named, and a reader should not have to find that out. The equations of the machine externs are in both evaluators, the checker's and the kernel's, so they are believed as binary `Nat` is.

**Memory is a library, not a part of the theory.** The checker reads off the types of the externs that a read asks an access and that `free` takes the `Alloc`. It is the design of Verus, whose permissions are `tracked`, and of ATS, views. A token is the counting the theory already does, and the search that finds one only proposes, as the search of 3.1 does. What the checker knows of memory by itself is five forms, and everything else is an `extern`. The model refuted three of the externs as they were first stated, each by a derivation of `False`, and the rules that replace them are in 2.10 and 4.6.

**Each `extern` of memory and of concurrency is a lemma proved in a model.** Each is a sentence the checker believes, and if two of them disagree the checker proves anything. In Verus a rule of invariants stayed wrong for years. The model is in Rocq with Iris, where fractions, ghost state, prophecies and the weak memory orders are proved. Invariants by level are not, and are built in the model after PulseCore. The model stands on the machine and the logic of gpfsl, iRC11, unchanged: its accesses that are not atomic are stuck when they race, and its atomic accesses have the memory orders, so what is proved of a cell stays true when a second thread and a `.Relaxed` load come in, and nothing is proved twice. Rejected: Lean, where almost none of it exists; F\*, which has the invariants by level and not the weak orders; no model.

**The layouts, the order of bytes, LLVM's `load`, `store`, `memcpy` and `freeze`, and IEEE-754 are trusted.** A value in a cell is its bytes (2.10), and what those bytes are is not in the source: it is what the target and LLVM say.

## 1. Core theory

### 1.1 Classes

**A class is a property of a type, and a mark is written only where the type does not say it.** A `u64` is `*` everywhere and an `Access` is `tracked` everywhere, so a mark on each binder repeats the type. Rejected: the class on the binder, 445 marks in the library against about forty, where a generic `Option` could not know its `T`, held it as `1`, and forced `Copy(T)`, `Many` and `to_many` passed by hand; class variables, `m type (T: m Type)`, a variable in every signature for what substitution computes; one type per class, as ATS's `option` and `option_vt`; named universes, as Austral's `Free` and `Linear`; a wrapper for erased values with coercions, Verus's `Ghost<T>` and F\*'s `erased` with `hide` and `reveal`, a call at every use of one; a mark after the type, since a prefix is one position for every form.

**Four classes, one word each.** A class answers two questions: is the value in the program, and is it used once. Each of the four answers needs a spelling. The three multiplicities of QTT have one axis and cannot say "counted, and not in the program". Rejected: a second mark, `ghost`, written beside `1` and `*`, where `* ghost` and `0` are one class with two spellings, and which is no function on a type: `Entry` holds `at: Ref(Node)`, which is in the program, and inside a `List(Entry)` of a header it is not, so the position decides; no fourth class, with "has bytes" read off the backend's table, where `Thread` and `Access` would both be `1 Type` and their difference outside the source, a list of tokens would need a second list type in the library, the generic content of an invariant or of a `Trade` would need a `NoSize` proof, and `freeze` and `nth` would both be `0 function`, though one counts its token and the other counts nothing; only digits, the fourth class as `0 1`, which reads as a number; two words combined, when every system that has this class gives it one: Verus has `tracked`, ATS `view`, Linear Dafny `glinear`.

**The word is `tracked`.** It is the word of Verus for exactly this class: erased as a specification is, counted as a value of the program is. It is an adjective, so it fits every position a mark has. Rejected: `ghost`, which in Dafny, Why3, SPARK and Verus is erased and copyable, the `0` of this language, so a writer, a person or a model, reads it as copyable; `token`, also a token of the lexer and a common noun of the reference; `proof`, a field name of the library, and a proof is copyable in Coq and Lean; `view`, which only ATS uses so; `resource`, which in Move and Rust has bytes; `phantom`, since `PhantomData` of Rust is copyable; `linear`, what everybody calls `1`.

**A use counts 1 where the position runs or is tracked, and 0 where it is erased.** It follows from the classes: a value is counted when it is used once, in the program or out of it, and a type, a fact and an erased function count nothing.

**The class of an applied type is computed after substitution.** It is the rule of Austral and Cogent, and the `impl<T: Copy> Copy for Option<T>` that Rust derives. What is not known counts as `1`, which fails safe: `T: Type`, a stuck application of a parameter, a type stuck on a `match`.

**`0` is written on an erased value of a type that is not `0`.** The type alone cannot say it. A forgotten `0` is not unsound: the binder is then named or found, and every call fails with an argument or a token that is missing, which the message names.

**What the checker knows is a second axis, beside the class.** How a value is used and when it is known are two questions: a `0` value may depend on the input, and a `u64` may be a constant or not. The axis existed without a name: every `T: Type` is known at each instance, because monomorphization needs it. `const` names it. Rejected: `0` as the mark of a constant, since a value of class `0` may depend on the input; `nat(e)` as the mark, which covers integers only; `#` as one more class, the second axis disguised as the first, and `# Nat` means nothing as a class.

### 1.2 Where marks are written

**Marks are inferred nowhere.** The class comes from the type, so there is nothing to infer, and a binding used once with no use is the usage error at the binding.

**A function is erased, is tracked, or runs, and its text says which.** The result and the binders say it in one place, so an "only works erased" error in a function that runs is reported where it stands. A tracked function is a kind of its own: `freeze` counts the token it takes and `nth` counts nothing, and one word for both would hide which. Rejected: the kind inferred for every definition, where a function that returns a `u64` and calls a lemma at runtime turns erased without a word, then its caller, and so on up to `main`. `0 function` says "erased" where the result is a bare `T`, as for `nth`.

**A function with a binder known to be used once is never erased by a result of class `0`, and a `0 function` writes `0` on a token.** An erased function counts nothing, so a token it took would be taken where nothing is counted. In Verus a permission taken that way proved `false` (4.6).

**A function whose result is a type is erased whatever its binders are.** No code makes a type, so "it runs" says nothing of such a function, and reading it so made `Read = function (state: Holder) -> Type` an error on a binder that nothing could use. It gives a type and no proof, so mentioning a value used once proves nothing with it, which is what the rule above guards. It is the rule a `type` already has for its value parameters (2.3), and a type former written as a function is the same thing (2.5). Rejected: asking `0 function (state: 0 Holder) -> Type`, two marks that say what the result says already.

**A binder of a class not known does not make a function run.** `sym` and `trans` are lemmas over any `T`. Read with "what is not known counts as `1`", `a: T` would make each of them run, and no proof could call them. An erased function holds every binder at `0`, so at an instance where `T` is a token it only mentions it, and nothing is taken where nothing is counted. Rejected: `0 function` on every lemma over a type variable, a mark on the common case.

**A type is known to be used once when a field of it is, whatever its own class.** A tuple with a token and a field of a class not known, `(a: T, access: Access(at, value))`, is of a class not known: `1` where `T` is in the program, and `tracked` where it is not. It holds a token at every `T`. With "a class known to be `1` or `tracked`" as the test, a function that took such a tuple was erased by its result, and a declaration that gave one was a term: its token came from where nothing is counted.

**`0 function` on a function that its result erases already is an error.** One spelling for each thing, as for a mark that changes nothing.

**A binder may be `0` or `tracked`; a result and a type inside a larger type may not.** A proof needs an erased binding, and a list of tokens a tracked one. A mark on a result would be a second spelling of `0 function` and of `tracked function`, and `Option(0 Heap)` says nothing that `0 Option(Heap)` does not.

**`tracked` on a binder holds a value out of the program, and a mark that changes nothing is an error.** The class of a type says what a value of it is where nothing else is said, and the position decides the rest: `Entry` holds `at: Ref(Node)`, which is in the program, and inside the `List(Entry)` of a header nothing of it is. One spelling for each thing: `tracked u64` is `0 u64`.

**`0` on a type of class `0` is an error unless the type, as it is applied, may hold a token.** A binder of `Nat`, of a proposition or of `List(u64)` is erased by its type on a parameter, a field, a binding and a state alike, and the same binder inside a value held `tracked` holds nothing that is counted. So the mark changes nothing there, and it is the mark on the common case that classes on types remove: a reader who meets `n: 0 Nat` beside `m: Nat` looks for a difference that is not there. The error names the type and its class, and the fix is to delete two characters. On `List(Entry)` and on `List(T)` with `T: Type` the mark is what keeps a proposition a fact inside a tuple of tokens (2.4), so it is read at the applied type and not at the former. Rejected: accepting the mark on every type, which gives two spellings of every erased binder and lets a mark that matters, `rest: 0 List(Entry)`, look like one that does not. Rejected: reading the exception at the former, so that `0 List(u64)` is accepted because `List` may hold tokens at another argument: the mark would be allowed exactly where it says nothing.

**`1` before a type of a class not known is checked at each instance, and is an error on a type known to be used once.** The class of an applied type is computed after substitution (1.1), so the instance is where the mark can be checked. A type known to be used once has no instance of class `*`: `(a: T, access: Access(at, value))` holds a token at every `T`. So `1` on it says nothing at any instance, and it is the error of a mark that changes nothing. `T: 1 Type` and `T: tracked Type` are not such types: their sort gives "counts as", and an instance may be of class `*` or `0`. So `1` on the first and `tracked` on the second are accepted, and read where the class is known.

**A mark on a type of a class not known is read at each instance, and a binder of type `Unit` is built.** A type that a `match` chooses is a token at one instance and nothing at another: `held` of `fence` is a `Q` where the order releases and a `Unit` where it does not. The generic body cannot know which, so it counts the binder, and the instance says what it is: where the type is of class `0` there, the binder holds a fact and nothing is counted. `Unit` has one value, so the checker builds it, and a call leaves the binder out. It is the rule behind "takes nothing and gives nothing" of a fence and behind what `create` owes under `.Local`. Where the type is of class `*` at the instance, a binder written `tracked` only mentions the value: a copyable value has nothing to count, and nothing of it is in a binder that is out of the program. Rejected: a `Unit` that is counted, which makes every caller write `.Unit` for what it does not give and match `.Unit` in what it does not get.

**In a `tracked type` and in a tracked function, `0` may be written on a binder of a type of class `*`.** The binder is held at `0` with the mark and without it, so the mark changes no class. It changes how a call is written: declared `0`, the binder is found by unification, where it would be named. So it is not the mark that changes nothing, and it is no error.

**Every binder in the body of a tracked function is held as its binders are, and nothing in it runs.** A tracked function emits no code, so a binding in its body has nothing of the program to hold: its value is the checker's alone, as that of a binder declared `*` is. A call there of a function that runs and is no action computes nothing in the program, so it is a term, as it is in a type.

**A value held at `1` that is given to a binder held `tracked` is used once.** The binder owns the value, so the one who gave it has it no more. It is counted as any move is.

### 1.3 Rules

**No `Prop` universe; proofs are `0` values.** One concept fewer. The cost is definitional irrelevance: two reads of one index through `nth(items, index, in_bounds)` speak of two proofs. One lemma per such function closes it, `nth_same`.

**`Type` is class `0`; monomorphization.** No runtime type descriptors, and no rule of its own for erasing `Type` binders.

**In an erased position a local with an address is the content of its cell.** A local is its value to the checker, and taking its address does not change what a proof says of it.

**In a function that runs, a `match` on a value that is not in the program is allowed where at most one constructor fits.** There is nothing to test: none fitting is the refutation, and one fitting is known from the indices. The table of 2.6 says which fit, so no judgment is added. A tracked function emits no code, so it tests nothing and admits any `match`. Rejected: types with one constructor only, which refuses `pop` of `chain.lus`, where `Holds` has two constructors and only `.Cons` fits a `.Some` head.

**A `type` used once is in the program when it needs a tag.** The program has to test which case it got: `alloc` may fail, so `Option` of a token has a tag. Held `tracked` there is no test that runs, so no tag. Rejected: no tag ever, as `Option(Lt(a, b))` has none.

**`tracked Type` is the types that are not in the program.** `P: tracked Type` says that a `P` has no bytes, with no `NoSize(P)` proof to pass.

**A call of a definition that does not reduce has the class of the sort that its definition declares, and that rule comes before the rule of a `match`.** A definition states its sort as the type of a variable does, and an application of a variable already has the class of that sort. `TurnOf(at, id, rule, value, w)` under a rule that is a variable does not reduce. Counted as `1` it was no member of `tracked Type`, so it could not stand under `At` nor in a content. Such a call unfolds to a `match` that does not reduce. Read by the rule of the `match` first, a former whose branches differ in class would count as `1` against the sort it declares. A sort `1 Type` or `tracked Type` gives "counts as", as it does on a variable: it holds two classes, and the instance says which. Rejected: "what does not reduce counts as `1`" for every call, which makes a former that declares `-> tracked Type` say nothing of its calls.

**An application of a projection has the class of the sort that ends the type of the field.** A field of function type is a variable of its record, and an application of a variable has the class of its sort. `Valid` of an `Algebra` is declared `-> 0 Type`, so `algebra.Valid(value)` is a fact. Counted as `1` it was a value used once: `make` and `valid` of `ghost.lus` would take and give one where they speak of a fact, and each would be an action by its type.

**A `match` where a sort is expected is checked branch by branch, and a `match` that does not reduce has the class its branches share.** The body of a former that declares its sort is the commonest place for a `match` that is a type: `-> tracked Type { match rule(value) { ... } }`. With "a `match` that does not reduce counts as `1`" that body was refused against its own sort. Each branch is a type whose class the rules give, so the sort is checked there. Where the branches differ in class nothing is known, and the `match` counts as `1`, as before. A branch that is the same `match` again, in a definition that calls itself, is what is being asked: it says nothing of its own, so it is read at the class the other branches share.

**An action is not a term.** In a type or in a binding written `0` nothing is counted. So a lemma that takes two accesses could be called there with one token twice: `apart(a = t, b = t)` proves that an address differs from itself. And if a call of `alloc` were a term, two calls with equal arguments would be one term, with two whole accesses of one address. ATS, and the theory of Krishnaswami, Pradic and Benton, avoid both by construction: a type mentions specification terms only. A declared function that runs and takes no token is a function of its arguments, so what is not one takes a token: `expose`, `device.read`. Rejected: every call through a code address opaque; the rule is exact instead, so `twice(succ, 1)` still reduces in a type.

**What makes an action is a type known to be used once, and the class of what a call gives does not matter.** `absurd` and `cast` give a bare `T` and a `Family(to)`. Read with "what is not known counts as `1`" both would be actions, and a `cast` could stand in no type, where it is used most. Neither takes a token, so neither can be given one twice. And the rule is about where a call stands, not about what it gives: `memory.freeze` takes an access and gives a fact, so `pinned = memory.freeze(at = table);` is a call in code, which counts its access, though `pinned` is of class `0`. Rejected: "a binding held at `0`" as the place an action may not stand, which refuses that line.

**What makes a call no term is the type of its callee, whatever its head.** A call through a field of a key, `A.alloc(T = Node)`, takes the state of the allocator and gives it back with a new cell. With the test on the definition that is called, such a call was a term: the `state` of its result was lost, and two calls with equal arguments were one address. The type of the callee says what the call takes and gives, for a definition, a field and a parameter alike.

**A constructor application is no call, and the test on arguments is about binders in the program.** An instance of a trait is a constructor applied to the names of functions, and those functions are actions. Read as a call whose arguments hold actions, `malloc` was no term: `Eq(memory.malloc.State, memory.Heap)` could stand in no type, and neither could a type applied to an instance. A constructor runs nothing, so it gives no new value. An argument for an erased binder is only mentioned: a former applied to the name of an action is a type.

**A function value held at `0` is closed, so a call through it is a term, unless its type takes or gives a value used once.** `cong` of the prelude states `Eq(f(a), f(b))` over any `f: 0 function (x: A) -> B`. With every call through a function value that is not known read as no term, that type could not be written: building the checker showed it. A tracked function type is of class `0`, so `step: tracked function (held: P) -> (got: Q)` is held at `0` too. A call of it counts its tokens. Read as a term it could be written twice with one token, in a type, where nothing is counted.

**A tracked function calls no action that runs, and a token is no argument where a value has to exist.** A tracked function emits no code (1.2), so a call that runs has nowhere to run in it. A token is not in the program, so where a binder asks a value of the program there is nothing of the token to pass: it is the usage error, at the argument.

### 1.4 Universes

**Universe levels: one constraint graph, no cycle through `<`, no level polymorphism.** The oldest algorithm that works, typical ambiguity in Coq, fits in a page. Level polymorphism costs level variables in every signature of the core, for one definition at two levels that depend on each other, which no library here needs. Levels are erased, so a later change cannot reach a running program.

**`X : c Type` is decided by the class of `X`, not by conversion.** The classes nest: a copyable value can be used exactly once, so `1 Type` holds every `*` type. Conversion is symmetric. So sorts convert by level alone.

## 2. Syntax

### 2.1 Grammar

**`;` ends a statement, `,` separates the entries of a list.** Two rules of punctuation cover the language.

**The tokens are defined, with one spelling for each thing.** No block comment, no digit separator, no second base until bytes need one. Words the language dropped, `axiom`, `tuple`, `import`, `decreases` and `return`, are names, and get the ordinary syntax error.

**A mark is a prefix of a type.** One position for every form. `*` is a mark where an operand starts and the product after one, so the two never meet.

**`match` joins the tokens after which `0` and `1` are marks.** A number followed by `match` is never an expression, so nothing is lost. A binder whose type is a `match` needs its mark, since the class of such a type is not known until its scrutinee is: `held: tracked match Writes(order) { ... }` (4.10). `tracked` was a mark there already, and `0` and `1` were read as numbers.

**Prefixes stand in one order, and a prefix that says nothing is an error.** One spelling. A redundant mark, `tracked Heap` or `* u64`, is the mark on the common case that classes on types remove.

**No postfix after an expression that ends in `}`.** Branches have no separator, so `match v { .A { x } .B { y } }` would read `{ x }.B` as a path and `{ x } (a, b)` as a call. It is one rule for every such expression, not one per form.

**`.ref` and `.deref` are steps, `mut` heads a write, and the grammar has no other form for memory.** An address is a value of a type of the library, and the right to use it is a token (2.10, 4.6). So the grammar needs a way to take an address and a way to follow one, and nothing else. Rejected: the lends `ref` and `mut` as prefixes of an expression, with the types `Ref e` and `Mut e -> U`.

### 2.2 Definitions

**One word, `extern`, for a name with a type and no body.** The type says what exists at runtime: an erased or a tracked function is not in the program, and a declared type is in the program when its class says so. Rejected: `axiom` beside `extern` for what only the checker sees, which the class says; a forward declaration with no definition, an assumption without the word; `axiom` kept for types only, two words for one boundary; `def` as a third word; `0 def`, a mark on the keyword, which gives `0` a second meaning.

**A declared type says its class, and one in the program is in the backend's table.** Whether a type has bytes is then in the source. Rejected: "has bytes" read off the backend's table, where a handle and a token would both be `1 Type`, and their difference outside the source (1.1).

**An opaque C type is a `0 Type` behind `Ref`.** The program never touches its bytes. The right to close it is a token apart.

**A declared `tracked function` is how the library states what it assumes of tokens.** It takes the tokens it speaks of and gives them back, and the call is counted as any other, so a token already used gives nothing (4.6). It is no code, and the kind says so (1.2).

**A declared value in the program is a `Ref(T)` or a function.** `extern x: u64;` would make each mention of `x` a load from a symbol, with no `.deref` written and no access asked, against "what you read is what runs". The address says the same and hides nothing: `extern x: Ref(u64);`, read as `x.deref` with the `Device` that 4.2 gives. Rejected: a load at each mention, which is a read of memory that another unit may write, with no token. Rejected: a constant the linker gives, `x` as an immediate that a relocation fills: no row of the backend's table states a relocated immediate of any width, and the checker would know nothing of its value. A constant of the program is a definition, `limit = 4096;`. Rejected: a mark on a declaration, `extern x: 0 u64;`, for an erased machine integer: nothing erased gives a value with a size (3.3), and a number of the specification is a `Nat`, `extern limit: Nat;`.

**A declared value of type `Empty` is always false, a declared function to `Empty` says that its binders never hold together, and `abort` is a definition with an `unbounded` loop.** A declared value of type `Empty` is an `Empty` from nothing, and proves anything. A declared function to `Empty` is `Not` of its binders: it is false only when they can hold together. Two tokens that exclude each other are stated this way and in no other, and a `match` on the call ends the path where both are in scope. The earlier rule refused every declaration to `Empty`, which left such tokens with no statement. A function that runs and never returns is not declared so: its binders do hold, a `Host` and a status, and its `Empty` would prove anything in the code after the call. A definition that may not end is never erased. A `match` with no branches agrees with any usage, so the values used once in scope stay where they are.

**A top-level name is in scope after it is written.** One order to read a file in, and a name used before its line is a misspelling far more often than a plan. Mutual recursion has the forward declaration.

**No declared or top-level value is used once.** A top-level name is unrestricted, so it would be a fresh resource at each mention, made from nothing; declared, it is the same token from nothing, spelled `extern`. A function gives one call and one owner.

**A cell of static memory is made by `memory.static`, at the top level.** A name stays a value, the cell is behind a `Ref` as every other cell is, and the top level stays the checker's. It is the design of `Device` (4.2). Rejected: `mut counter: u64 = 0;` at the top level, written by name, where `mut` would mark a binder, the top level would gain a variable of the program, and `counter = 5;` in a body would make a local in silence, since a local may take the name of a top-level definition.

**Recursion is `self` and `Self`, as in Rust; a name after `function`, `type` or `loop` is a label.** A definition that names itself, `add = function add(`, carries a name that says nothing. A label nothing mentions is an error, so the innermost thing has one spelling. Rejected: `outer = self;` to reach outward, which leans on transparency and has no place in a `type`.

### 2.3 Application and implicit parameters

**What runs is named and what is erased is positional, by the kind of the callee.** A call by position still compiles when two arguments of one type are swapped, or when the signature reorders them; a name catches both, and a call with seven arguments reads without its signature. A proof has no such failure: it depends on its arguments, so `le_trans(bc, ab)` is a type error. What no syntax catches is a wrong specification: `Le(a = cap, b = len)` is as wrong as `Le(cap, len)`. Lean's mathlib is the precedent at scale: hypotheses positional in thousands of lemmas, `(h := e)` almost never written. The kind is read off the declaration of the callee, so nothing marks a binder.

**A token is found, not named.** The address is already written at the call. Naming the token again says nothing the address did not. Where two tokens answer, the call names the one it means.

**An erased callee leaves out a binder that occurs later, where unification can find it.** The cost is a scan of the signature, and one shape of proof positional here and implicit there. The alternative is `nth(_, items, index, in_bounds)` in every type, which Coq's `Set Implicit Arguments` and Agda's `{}` were made to avoid. An occurrence under a defined function, a declared function that is no former, a projection or an applied variable does not count: unification finds nothing through `nat(x)` or `at_cell(at, i)`, so no binder is implicit and never inferable. So `count` of `at_offset`, which occurs bare in its result type, is implicit, and `from` is not. The head of an application is no such occurrence either: `f(a)` against a term has no one solution for `f`, which is why `cong` takes `f` by position. The rule reads the text of the signature, not what the checker did.

**Type formers follow the same rule.** A type former is an erased function, and an exception for it would be the only one. `Vec(items)` finds `T` from `items`, as `Eq a b` finds `α` in Lean.

**Named entries first in declaration order, found and erased entries after.** The order of the named binders is the layout and the order in which arguments are passed. The other entries have no layout and are the exception, written when the checker cannot find them or the writer wants them shown. Swift fixes the order of labels (SE-0060) so that one call looks the same in everyone's code and a reordered declaration breaks every caller, and Ada requires that "positional associations shall precede named associations". Rejected: an argument by name anywhere.

**The label is on the left: `name = e` in a call, `name = pattern` in a pattern.** Rust and JavaScript do the same, `Point { x: a }` and `const { read: rd } = memory`. The left of `=` is the slot and the right is what stands in it, and `=` already splits a value from a type in a binding. Rejected: `:` for the label, which is followed by a type everywhere, and is how the parser tells a tuple type from a pattern.

**A bare name is the pun on a named binder.** `f(x)` for `f(x = x)` removes the most common repetition. A pun in the wrong slot is never silent, because a named slot is never left out. A found or an implicit binder has no pun, so none is filled by accident.

**One name per binder.** A second, external name (Swift, Hylo, Gleam, Crystal; not Zig, Kotlin, Carbon) serves a call that reads as English, which Carbon's issue 509 rejected on purpose, and renaming a parameter without breaking callers, the silent change labels exist to break. A parameter's name already stands in the types the caller reads.

**No mark tells a named binder from a positional one.** The kind of the callee does. Rejected: `_` per binder with the label as the default (Swift, Hylo); a word per binder with position as the default (`named` in Zig's issue 479, Kotlin's KEEP-0439, Carbon's issue 505); a sigil (OCaml `~x`, Raku `:$x`); a separator (Python `/` and `*`, Julia `;`), a bracket group (Dart) or a trailing colon (Ruby), which force the labelled binders to the end, where `ab: Le(a, b)` cannot go before its `a`; `= _` on a binder with a count rule for the call, six sentences of exceptions and a call out of declaration order; `_ name`, a mark on most binders and a third meaning for `_`; `@name`, after Lean's `@f`, an operator on the call and not a mark; `&` after the colon; every argument named, when `.Succ(n = k)` and `Le(a = x, b = y)` have no positions to tell apart, which is why Swift's guidelines omit the label when arguments "can't be usefully distinguished" and Smalltalk's unary messages carry no keyword; `Ctor { }` against `Ctor( )` per declaration, as in Rust; a threshold by count; a label forced where two binders have the same type, which no reader decides by eye under dependent types.

**A written default, `name: T = e`, on a binder the call leaves out.** It covers what the checker cannot find and the writer writes once: without it every caller of a function with a fuel writes `wf_nat()`. Python, Kotlin and Swift spell a default this way. Rejected: a rule that finds `Acc(Lt, n)` as `wf_nat()`, knowledge of `Acc` built into the checker, and for `Nat` only.

**A default goes only where nothing of it runs.** A binder of class `0` that is left out has no bits, a key is computed by the checker and compiled in (2.15), and nothing of a type runs, so a `type` may default a `*` binder such as `A: Allocator(id)`. `cap: u64 = 16` would be an expression evaluated where no call writes it, against "what you read is what runs". A call inside the definition's own cycle does not take the default, because a fresh fuel is not a piece of the old one; the cycle is the one of mentions in the text, so it never depends on what the checker inferred.

**A default is inferred at the declaration and checked at each call.** `memory.malloc` is an `Allocator(heap)`, and the binder of `Vec` is `A: Allocator(id)`, with `id` known only at a call. A default that does not fit there is LUS2022. Rejected: the check at the declaration, which refuses that default, or makes every `Vec` one of `malloc`.

**A defaulted binder of an erased callee is positional too.** A former is written with its default in its place, `Alloc(at, libc)`, far more often than a call skips one default among several.

**An implicit binder may have a default, and unification comes first.** A binder that a type mentions under one key and not under another has nothing to fix it at half of its calls: under `.Acquire` no type of a call of `fence` mentions `Q`. The default is what the call gets there, in the place of "cannot infer". Where a type of the call fixes the binder, that is what the call means, so the default never overrides it. Rejected: the call writing `Q = Unit` for a binder that it does not use.

**A hole never runs.** A hole that runs can hide work, use a value used once that no line names, and become another value under a changed signature while the call reads the same. No systems language infers a value that runs: Rust has `_` in types and patterns only, Haskell's is a typed hole, and Scala's implicits and Haskell's dictionaries show the cost. Agda, Coq and Lean fill `_` anywhere, and there what runs is not the point. A token is no hole either: the search finds it by its address and never guesses (4.6). Rejected: a hole in the program filled by unification alone.

**A proposition that a call leaves out is answered by a hypothesis in scope.** A fact that nothing but its own binder mentions carries no information to the call: the call has one type whichever proof it gets, so naming the proof says nothing a reader or the checker does not have. Programs wrote `atomic.at_mono(le = carried)` and `no_first(chained = linked)` at every such call, and an LLM that writes them has to track a name where the type already says which fact is meant. Three conditions make the search say the same for every reader. The type is of class `0`, so nothing is counted and nothing runs. It is stated of values, so it is a fact and not data: a `Nat` or an `Order` that nothing mentions would be filled by any number in scope, and the body of the callee computes with it. Nothing else in the signature mentions the binder: conversion has no proof irrelevance, so a proof that the result type mentions shows in the type of the call, and the call names it. A goal form with no unknown goes to section 3 and is never searched, since 3.1 and 3.2 read the same hypotheses and give the better error. A hypothesis fixes an unknown last, after the tokens: in `ghost.step` the token fixes `from`, and a hypothesis that happened to unify first would fix another. Rejected: naming every fact, which is what programs did; taking the first candidate when several unify with an open argument, which lets the order of the scope choose what the call proves; searching every erased binder, which guesses data; telling a proposition by a mark on its type, a second universe that rule 4 of 1.3 does without.

**`_` in a signature is a binder with no name.** A binder used more than once is declared, and a name in a type always refers to something declared. Rejected: implicit binders with no mark.

**In a result `_` is a field of the tuple, so a result that is no tuple writes none.** `_` in a signature is a binder with no name, and the binders of a result are the fields of its tuple: the caller gets a value that it cannot name. A result that is no tuple has no place for that field.

**Unification goes under `contents`.** `contents` is injective, so the equation has one solution and nothing is guessed. A signature writes the content of an array of full cells as `items`, which is `contents(items)` (2.10). Under the rule that nothing is found through a function, `items` was never found from the access that answers, and every call wrote it: writing `binary_search.lus` over an array showed it.

**A former with no positional argument is the type of some value of it.** A `Ref` names a layout, and the erased parameters of a type are no part of it: `Ref(Vec(T = u64))`. An element of a container needs the same type: without it every `Vec` inside a `Vec` of `Vec` would have the same `items`. Rejected: `T` by position, `Vec(T)`, an exception to this section, where the reader has to know which formers fall under it and the full form then repeats what `items` says; two `Ref` types being equal when their layouts are, when the full type is in the access.

**Every value parameter of a type former may be left out.** A type only mentions a value, whatever the class of its type, so every value parameter of a former is erased there. `Arc = type (T: * Type, value: T)` has a parameter whose type is in the program, and `Ref(Arc(T = T))` names the layout of an `Arc` of any `value`, as `Ref(Vec(T = T))` does of any `items`. "Only erased value parameters" read by the class of the type of the parameter refused it.

**A parameter left out is reached by its name, so a parameter and a field never share one.** `held.items` and `held.len` are one kind of path, and a name that meant both would have two readings. An index is left out and reached as a parameter is, so the rule is the same for it.

**The value of a some-type is in a field named `self`, and that field is what tells a some-type.** A some-type is a tuple type (2.13), and so is a record that the source writes with erased fields, `(k: 0 u64, v: Point)`. Told by its marks, erased fields and then one value, that record could not be told from a some-type, and the two checkers differed on it: one refused a cell of that type as malformed, and the other cut it. `self` is a reserved word, so no field of the source has that name, and the test is one name.

**Only a `type` leaves parameters out.** A declared former has no body: nothing says which of its arguments are part of what a cell holds, and `Ref(Array(u64, 4))` needs its `4` for the layout. A parameter that is a type is always written, since a layout depends on it, so a former whose positional parameter is a type has no some-type by its bare name.

**Constructors omit type parameters.** Otherwise every `.Nil` needs its type.

**A constructor is `.name`, found in the type that is expected or matched; its full name is `Type.name`.** A bare name that is a constructor or a variable by what the type has is the rule Rust guards with a deny-by-default lint, and Lean 4.10's linter says "write '.nil' (with a dot) or 'List.nil'". Swift, Zig, Lean and Dart resolve `.name` in the expected type, and C# decided that target-typed member access always uses the leading `.`. Their troubles, looking through wrappers (Swift's `.none` on `Foo?`), static members (Zig's decl literals) and overloading, do not exist here: the type is the former exactly. Two types may share a constructor name, a constructor needs nothing in scope, and a misspelling is an unknown constructor, not a new variable. Rejected: the bare name resolved by the type; `.name` reaching anything but a constructor; `Type.name` as an error where `.name` resolves, which moving an expression into an untyped binding would turn on and off.

**Pattern unification, plus one step on stuck calls for erased unknowns: taken last, in source order, never undone.** `vec.lus` needs `append(left, right)` solved against a known `append`. Picking one solution among several is harmless where nothing runs. A fixed order gives one solution or one error that names the equation. Rejected: backtracking, which makes the result depend on the search; any order on which two checkers could disagree.

**An unknown in the program never takes that step, and is solved only by what holds where it stands.** Otherwise what runs depends on how an equation was spelled: where `b` is `a`, `?m = .Succ(a)` and `?m = .Succ(b)` are one equation inside the branch and two programs outside it. The elaborator makes such an unknown for every named argument before it checks it, so the rule does not depend on a hole that runs.

**A `match` and a `loop` whose type is unknown are checked after the other arguments.** They take their type from where they stand, as a constructor and a lambda do.

**A lambda for a tracked function type whose type holds an unknown is checked after the tokens of its call.** The tokens of such a lambda are its binders, and the search reads a token by its type. In `at_step` and in `trade.make` only the kept part that is found says what the binder of `step` holds, so a body checked before it found nothing in a binder of no known type. A lambda captures no token, so checking it later changes no request of the call. Rejected: asking the call to write `P`, a type that the token in scope already states; and checking every lambda after the tokens, since an erased lambda is often the family that a request of the same call needs.

**An equation that waits to the end is "cannot infer", not a mismatch.** Nothing showed its sides different, and "mismatch" sends the writer to repair a type that may be right. "Cannot infer", with the waiting equations, says what to write: the argument by name.

**Two lambdas are the same when their binders are, and then their bodies.** The binders are the type. What changes what runs is compared; names, defaults and roles are how a call is written. Rejected: bodies only, which equates two functions of different types.

### 2.4 Inductive types

**One `type` construct.** Record, variant and empty are one, many or no constructors.

**A `type` has the class of its fields, and a mark before `type` states it.** Structure gives `Option(T)` the class of `T` without a word. A mark is for where structure is wrong: `0 type` for specification data over types in the program (`List`, `Lex`), `tracked type` for a token a module makes, `1 type` for a resource made of copyable data, `* type` for a tag that runs (`Dec`). A stuck application in a field counts as `1`, so a proposition over an abstract relation says `0 type`. A declared type has no body to read the class off, so it writes it.

**A field is held at the class its type and its holder give.** A mark is no function on a type: `Entry` holds `at: Ref(Node)`, which is in the program, and inside a `List(Entry)` of a header it is not. So one `List` serves specification data and a list of tokens, by the mark on the binder that holds it. With the class fixed by the type alone, a list of tokens would need a second list type in the library.

**In a value held `tracked`, a `0 type` is read by its fields, at any depth.** The mark before `type` sets the class that a binder has when nothing is written on it. Read as the class of a field, it would hold the `tail` of a `tracked List(Entry)` at `0`: the list of tokens would end at its first entry, and the tokens after it would be erased.

**`0` on a field whose type is a `0 type` that may hold tokens keeps it erased in a value held `tracked`.** A proposition about a list of tokens has the list among the fields of its constructors: `Link` of `Chained` in `dlist.lus` has `rest: List(Entry)`. Read by its fields, the proposition would hold tokens, and a value of it in the result of a tracked function would be counted: a fact used by two lemmas would be used twice. The fields are only mentioned, and `0` is the mark that says so, as it is on `entry: 0 Entry`. So the mark is no error on such a type, where it is one on `Nat`. Rejected: reading a `0 type` by its fields only under a binder that writes `tracked` and inside another `0 type` read so. A field with nothing written would then be held at `0` in a tuple and in a `type`, and the mark `tracked` would be the only way in, which is closer to "marks are inferred nowhere". It makes the class of a field depend on the kind of the type that holds it, a second table, and `tracked Option(List(Entry))` would hold no token, since `Option` is no `0 type`. Rejected too: telling a proposition from data by its indices. Nothing in a `0 type` says which one it is but its marks.

**For `Self` inside another former, polarity is computed for a `type`, and a declared former is positive in its `Type` parameters only.** Coq and Agda compute polarity for nested inductives, and Agda lets a postulate declare it (`POLARITY`); a declaration here is already an assumption, and for `Ref` it is true. `Self` in any other argument is refused: a shared handle whose content could be its own type could hold its own last share and strand its content.

**Inside a constructor only the parameters of the type are names.** The name of an index could only mean a hidden field of each constructor, and the language has no hidden fields. So a constructor of a type with an index writes its result type: with it omitted there would be nothing to put at the index.

**Constructors are separated by `,`.** A constructor is an entry of a list, as in the enums of Rust and Zig. Rejected: `;`, which makes the body of a `type` read as a block.

### 2.5 Functions

**A function type is `*` when the function runs, and `0` when it is erased or tracked.** A function value that runs is a code address and owns nothing (4.5), so `1 function` has nothing to use once, and `* function` is redundant. An erased or a tracked function is no code, so a value of it has no address.

**A result names what comes back.** "Parameters are taken, results are given back" is one rule for every value. A tuple that repeats the arguments costs nothing at the call: a token is found, so the call writes none of them. Rejected: a token that comes back unless said otherwise, as in Mezzo, which makes two regimes, a value is taken and a token comes back, so that a signature is read only by knowing which types are tokens, and consuming needs a new mark; the gain of Mezzo was measured on people, and a token not given back is a clean error that names it.

**After `->` a parenthesized list is a tuple type, whatever its first entry.** A result names a parameter bare, so a result may start with a bare name, `-> (host)`, and the rule of `(` reads a list that starts so as a tuple value (2.1). Only a type stands after `->`, so the list is read as one there.

**A result with nothing to name is found, and the body has no value.** Every field of a result of class `tracked` is found, as a found binder is at a call, so a tuple written at the end of the body would have no entry.

**A function type carries the marks of its binders.** A mark changes what a call gives: `x: 0 u64` takes nothing where `x: u64` takes a word. Two lambdas are compared with their marks for the same reason (2.3).

**A `function` without `->` has no value.** A function that keeps what it takes, as `free_libc` does, has nothing to give back.

**Lambdas stay in code that runs.** Most of what a body uses is erased context: indices, invariants, facts. A named function restates them in its signature, and a lambda captures them for nothing.

**A lambda may mention a key.** A key has one value per copy of the definition, so nothing is captured. Refusing it makes `ord.less` unusable in a lambda, the case keys exist for.

**No lambda captures a fact that is not objective.** A function value is objective (3.8) and goes to another thread, in a field, in the state of `spawn` or in a content. So what stands behind it has to be true at every view, and an `In`, an `Acquires` or a `Releases` is true of one thread. `step` of `at_step` is the sharpest case: it runs under the view of a stamp that its thread may not have seen, and a captured `In(v)` would take a token out there with `at_elim`. A lambda that needs such a fact takes it as a binder, and its caller gives its own. Rejected: naming the thread in `In(v, thread)` and asking the `Mask` at `at_intro` and `at_elim`. It makes every fact objective, but it puts a mask in every tracked helper, and `at_elim` is then the rule of an instruction in the model and not a move.

**A hole decided inside a lambda mentions what it reads.** What the proof rests on is its goal and the hypotheses it holds, so those are what it mentions. The term is also applied to the locals that the types of those mention (3), which it needs to be closed and does not read: counted, a hole about a field of a record would capture every index of the type of the record. Rejected: asking the program to keep such a fact out of scope, which no lambda can do for a fact that a call before it left.

**A lambda where an erased value is expected only mentions what is outside.** A family written at a call, `P = function (name) { Inside(block, id, name) }`, is a type: nothing of it runs, and a type mentions a variable of any class. The rule that a lambda captures no variable of the program is about a code address with nothing behind it, so it is for a lambda that runs. The text said this of a lambda for a tracked function type only, and by the letter refused a family that names a parameter of a function that runs.

**A lambda for a tracked function type mentions what is outside erased.** A tracked function emits no code and holds a binder declared `*` at `0` (1.2). A mention there of a `*` variable from outside is the same: nothing of it runs, so nothing is captured. Without it the `step` of a `Trade` in `lend` of `vec.lus`, which speaks of the address of the vector and of its element, could not be written as a lambda.

**A lambda for a tracked function type counts its tokens wherever it stands.** A function type that is tracked is of class `0`, so the lambda is an argument for a binder held at `0`, where nothing is counted. Its binders are tokens all the same: a `step` that used its `give` twice, or not at all, would make a `Get` from nothing.

**A lambda binds no `self`.** A lambda does not recurse, and every lambda of the library wants the enclosing function, as in `acc_below`. So `self` in a lambda is what it is around the lambda: the innermost `function` or `loop`.

**A lambda's parameter list is positional, and a call through a value writes the names of its type.** The lambda has its types from context and names its binders as it likes. The call is to a counted callee, whose names are those of the value's type.

**A body belongs to the nearest `function`.** The parser picks without types, and the inner reading is what a closing brace suggests. A block around the result type says the other.

### 2.6 `match`

**The motive is the expected type, and every branch has `Eq(e, .C(fields))` as a hypothesis.** A written motive needs Coq's convoy pattern and `Program`, which carries `x = pattern` into every branch and says that without it "reasoning is very limited". F\* always gives the equation; Lean's `match h : e`, Agda's `with ... in eq`, Idris's `with ... proof eq` and Equations' `inspect` give it on request. With no expected type the motive is an unknown made outside the `match`, as in Lean 4. Rejected: a written motive, `as name return T` or `->` on a `match`, a cast only `match` could make, which the library never wrote; a name for the equation, `match s = e` or `<-`, when it is always in scope.

**The hypothesis is an erased binder of the branch.** `Program`'s way, one more premise and the `match` applied to `.Refl`, makes every branch that runs a lambda that section 5 would have to undo.

**A scrutinee that is not a path is abstracted in the expected type only.** The hypothesis covers every other type in scope, and each abstraction is a check that can fail: Agda's ill-typed with-abstraction, Lean's "motive is not type correct". An entry left unrefined is named when an error fires.

**A stuck index equation is a hypothesis of the branch, and `absurd()` closes a branch that cannot happen.** Goguen, McBride and McKinna show that the branch type that carries the index equations as premises is always derivable. Coverage then depends on unification alone, so a stronger 3.1 never changes which branches a `match` needs. Keeping the stuck equation as a hypothesis is that form. There is no `Eq(e, .C(fields))` in such a branch: it would be heterogeneous, Coq's JMeq. `absurd` is Agda's `⊥-elim` and Lean's `absurd`; its `e: Empty` is class `0`, so the call leaves it out and 3.1 decides it. Rejected: a helper function that takes the index as a parameter, what Equations builds for `with`; a sixth rule for `add(t, k)` with a literal `k`, Lean's offset rule, when `add` recurses on its first argument, so `add(t, 1)` is not `.Succ(t)` by computation, and a rule of the unifier has to be an equivalence; 3.1 gets `Eq(t, m)` from the hypothesis.

**Index unification has five rules, Agda's without its extensions.** Omitting a branch and refusing an unreachable one both need an exact answer. A guess is unsound one way and rejects good code the other.

**A later index equation of two types is dropped.** `Eq` relates values of one type, so `t: Tag(add(a, b))` against `.T(m): Tag(.Succ(m))` cannot be stated, and dropping a hypothesis is sound. Rejected: refusing the `match`; a heterogeneous equality for this case alone.

**`pattern as name` names the whole value a pattern takes apart.** The name comes after the pattern, as in OCaml, Gleam and Python, for "consistent data flow from left to right" (PEP 635). It is sound by 2.10: the name is one use of every field. Rust removed bindings after `@` before 1.0 and restored them in 1.56, once a value was never moved into two bindings, and GHC's `@`-patterns "are not linear". Rejected: `@`, which reads less plainly; `as` at the head of a `match`, which names the value unrefined, as `x = e; match x` does, and reads as Coq's motive; `name = pattern`, which inside a list is a field taken apart, and Erlang chains `Whole = {A, B} = f()` only because `=` is its only match operator.

**`as` stands in any pattern, that of a plain binding included.** A binding with a pattern is defined by `match` (2.7), so what stands in a branch stands in it.

**The fields of a pattern on a binding whose value is known are the fields of that value.** A binding is transparent (2.7), a pattern on a closed value form binds closed names (2.15), and a closed name given to a key has to compute, so `wide` after `(to = wide) = convert(x = 3, ...)` is `3` and no new value. It is the computation rule of `match` on a constructor, read at the binding. It costs nothing at runtime, and it is what makes `4000 + 96` the number `4096` in every later type. It also decides how 3.1 reads such a name: as the number, and never as an atom with a hypothesis that says which number. Rejected: fields that are always new values, known by `Eq(e, .C(fields))` alone, which leaves 3.1 one unknown for each known number, makes a key of such a name stuck, and gave two readings of one problem, since the checker read the atom where the kernel, which unfolds a binding, read the number; the same rule for a parameter or a name a branch refined, where the constructor is a hypothesis of that branch and not the value the name was bound to, so the fields a second `match` binds are new values tied to the first by the hypothesis.

**A branch is `pattern { stmt* }`.** Every other body is a block after a head. Rejected: `=>`, and a separator between branches.

**A catch-all that covers exactly one constructor is an error.** It hides a constructor added later, which OCaml's warning 4, C's `-Wswitch-enum`, Swift's `@unknown default` and Rust's `non_exhaustive_omitted_patterns` repair, and it is a second spelling of `.C(_, _) as whole`. For two or more it stays: it is the only way not to enumerate.

**A scrutinee is taken apart at the class it is held at; any other expression is bound first.** One rule for `match e`, `pattern = e;` and a path, and a catch-all does not compute the value twice.

**A `match` on a value in the program is a use of it, whatever its constructors.** A use is read off the class, as everywhere, so a resource with no field is ended by a `match` in its module, and a generic body counts a `match` on a `T` in the program once at every instance. Rule 5 of 1.3 is about values that are not in the program. Rejected: a `match` that reads nothing counted as no use, which drops a `1` value with no word.

**A constructor has one branch, and a nested pattern covers its type alone.** The core `match` stays the source `match`. Branches that overlap, `.Succ(.Zero)` and `.Succ(.Succ(k))`, need a pattern matrix, whose output is not what was written. Rejected: or-patterns and guards, for the same reason.

**A pattern takes its form from its constructor, and follows the order of the declaration.** It reads as a value is written (2.3), whatever class the value is held at. Rejected: free order.

**The branches of a `match` leave the same tokens, and the first that falls through says which.** The code after the `match` is checked once, so it has one set of tokens in scope. Where the contents differ the content is the `match` of the scrutinee over them, which a later `match` reads back: a term that splits only where a read needs a constructor, as 3.1 splits a `sub`. A token whose address is known only inside a branch could not be asked after it, so it leaves in the value of the branch. Rejected: the join of the branches as the only content, which loses what each path knows.

**A token leaves a branch as a token of the scope outside it, or in the value of the branch.** The code after the `match` is checked in the scope where the `match` starts. A token whose type names a variable that only the branch bound has no type there, so nothing after the `match` could ask it. The value of the branch is the one thing that carries a name out, so such a token is a field of it.

**A field left out of a pattern leaves the hypotheses of 3.1 only when 3.1 cannot read it, and always stays in the value.** A field whose type is no goal form is no hypothesis of 3.1, but 3.2 reads it by its path. A `tracked` field left out goes into scope instead: it is found by its type, and a path to it would name it for nothing (2.3). Rejected: dropping a field left out from the value too, which makes "left out" mean "kept" in one sentence and "dropped" in the next.

**A decided proof mentions what its goal mentions.** The checker writes the proof as one closed term applied to the locals it reads (3), and some of them only the hypotheses read. Two such proofs are equal when their goals are, so the locals a goal does not read are no part of the value. Rejected: reading every local the proof is applied to, where `first = last(.., proof)` stays open only because `first` is in scope where the proof was decided, and the answer changes when the hole is filled.

**A branch that never returns counts what it reads and is excused only what it leaves.** Control never gets past `abort`, so a value used once that the branch leaves is not lost. A read there runs, so it adds to the uses before it on the same path. Rejected: leaving it out of the count, which passes a `1` value used before the branch and again inside it, a double free on the way out.

### 2.7 Blocks

**`;` discards, and a block's last expression without `;` is its value.** It is Rust's rule. It gives a block worth nothing, and `{ .Zero }` for a one-expression branch. Rejected: "the last statement is the value" with a form for "no value", a second spelling of `;`; "no value" inferred from the expected type, `{ e; }` meaning two things.

**Pattern bindings, with and without `else`.** Most nesting comes from taking apart types with one constructor. Both are defined by `match`, so the core does not grow.

**A variable that flows into a binder is counted at the binder's class.** A call's result is a fresh value, so `n = spend(h)` counts `h` once. Rejected: a variable counted once at a binding whatever the binder's class, which launders `z: 1 u64` into a `*` by `y: u64 = z`.

**`x = e` creates, `mut path = e` writes, and nothing marks a binder mutable.** Rust marks the binder because `v.push(1)` hides a write. Nothing here hides one, so the mark is on every write. Rejected: `x = e;` for both, where `count = count + 1` in a branch makes a new `count` that the branch drops, with no error; shadowing, after which a write is mistaken for a binding; `let` and `let mut`, a second mark of what the write says; `:=`, which marks the birth only (2.15); `var`; `mut` on a binder; a `set` function, which cannot take a place.

**A local may hide a top-level name.** Otherwise every new definition of the prelude breaks every body with a local of that name. A top-level name is never written, so no write is mistaken.

**A write in a branch reaches the enclosing block, with its content known per path.** One rule for a local and for memory, and the tokens of the branches follow it (2.6). Rejected: a write to a local scoped to its branch, one statement meaning two things by where the cell lives.

**Order is textual.** A block runs its statements in the order they are written. An effect takes the `Host` and gives it back (4.2), so the types say the same order.

**A statement keeps what its call gives: its tokens and its facts.** A result gives back every token the call took and did not use (2.5). If a statement dropped them, every call would be a pattern binding that names tokens, which a later call finds by their type anyway. A fact is kept the same way: one that 3.1 reads is a hypothesis, as a fact matched by `_` is (3.1), and a `Frozen`, an `Invariant`, a `Permanent` or an `Exposed` is what the search reads in the place of a token that is gone or shared (4.6), so it is found as a token is.

**A call that is no term is bound in front of its statement.** It never reduces and its result is a new value (1.3), so it cannot stay inside a term. Binding it first, left to right, is what an operator already does (2.12), and lets an action stand as an argument or a scrutinee.

**A token leaves a block at an address in scope outside it, or in its value.** A block is a branch with one path (2.6). A token left with nowhere to go is a value used once that nothing used: the leak of an `Alloc` is the usage error.

### 2.8 Termination

**No keyword for non-termination on definitions; the loop says `unbounded`.** Dropping totality is visible where it happens, and repeating it on every caller up to `main` adds nothing. Rejected: `unbounded` on a function; a recursion without a proof is told to write a `loop`, so the stack grows only where a proof bounds it.

**No `decreases`: termination is structural, on a parameter or on a fuel.** "Every self call passes a piece of a parameter" already accepts `fuel.below(p)`, for any type and any order, and nothing of the fuel runs. Rejected: `decreases m`, sugar for a state `fuel: Acc(Lt, m)`, for `Nat` and pairs of `Nat` only, and a second spelling of what the prelude writes by hand; `decreases = m` as an entry of the state list, an `=` that gives a type index and not a value.

**The checker tries structural recursion, then an inferred fuel, then refuses.** The first searches nothing. The second is a finite list of decided checks, a hole like any other. The error shows what was tried, so a missing proof is never silent. Rejected: the inferred measure for loops only, when the fuel is erased, a function runs the same with it, and its one consequence, that the checker does not unfold the function past the fuel, is that of a written fuel; an inferred measure across a cycle of functions, one expression over the parameters of every member with a map from each call's arguments, which the fixed list does not give and only an open-ended search finds. Such a cycle writes its fuel.

**A fuel found for a function is not part of its type.** A caller sees the declared parameters, and the found fuel belongs to an inner recursion. A written fuel is there to be read.

**What may not end is never erased, as an expression too, and a mention counts like a call.** Proofs are erased and never run, so `function bad() -> Empty` with a loop that never leaves would prove anything. Each gap gives the same closed proof of `Empty`: an `unbounded` loop in a binding that never runs, and `apply(spin)`.

**A binding whose value may not end runs where it is written.** What it returns exists, and dropping a result used once would be the one silent leak in the language. `match abort(status = 1) { };` is one line.

**A tracked function ends.** It emits no code, so nothing of it ever runs: one that did not end would give its tokens and its facts from nothing, as an erased definition that did not end would give a proof of `Empty`.

**`Acc` over any order.** Lexicographic measures are a library, `Lex` and `wf_lex`, as in Coq and Lean, and a program's own order is one lemma of the same shape.

**"A piece" is defined by patterns, paths, transparent bindings and applied function fields.** It is what stops erased code from proving `Empty`, so it is exact: the syntactic guard of Coq without its special cases. What it rejects takes a fuel. The core keeps the function as written, because the backend needs it.

### 2.9 Modules and visibility

**`pub` per name and per constructor, private by default.** Resources leave only through exported functions, and a token inside a value is taken out only where the constructor is visible (4.6).

**A module is a value whose fields are its `pub` names, and there is no `import`.** It is Zig, where a file is a struct and `std.zig` is a list of `pub const mem = @import("mem.zig");`, and Zig removed `usingnamespace` for reasons that hold here: a reader finds where a name is defined, the names of a namespace are known from syntax alone, and namespaces are good. Rejected: `import` as a statement, three forms plus `as` and `pub import`, for what a definition and a pattern do; `import` as an expression, a keyword for what the root name carries.

**A re-export is a definition.** `pub Box = bx.Box;` needs no rule, and forbidding it would take one. Go, Oberon and Ada re-export with a plain alias. Rust's `pub use` went wrong on a tree of private modules, where "is this public?" depends on every `pub use` on the way. Files here are flat.

**A root has a name, and a path starts with it.** Roots searched in order is the `-I` of C, the problem OCaml added `-H` to fix. A named root says which library, as Rust's crate names, Go's import paths and Lean's `Mathlib.Foo` do, and leaves `as` nothing to do.

**A pattern on a module names its fields, in any order.** A `pub` added in the middle of a file must break no client, the hazard Cargo documents for glob imports, and a module has no layout to order by. Rejected: a form that takes everything, which also hides where names come from.

**A definition of a file hides a name of the prelude.** So a `pub` added to the prelude breaks no file, which Rust gets only by edition.

**A `pub` signature names `pub` things.** A client must be able to name every type it is handed. The check is at the declaration, where the mistake is.

**A private alias of a `pub` name may stand in a `pub` signature.** A client can name its value from a root, and the printer prints that path. Rejected: refusing it, so that every file writes `std.memory.Heap` in full, or exports the alias.

**No prefix on exported names; the module qualifies.** As in Go and Zig. A file takes the names it wants bare with a pattern.

**The module is the namespace, and there are no methods.** Rejected: methods, designed in full, `Type(head).name = expr;` and `x.name(args)`. The calls read the same, the definitions repeat the parameters of the type, and what they buy, chaining, costs the most complicated chapter of the language; a pipeline operator would answer it. `.Ctor` and `Type.Ctor` name constructors, not functions, and stay.

**Also rejected for modules.** `self.helper` for a sibling file, a second way to reach it; the root reaches it, as Rust's `crate::` does. A root as a value, whose type is the whole library, and with which the graph is no longer read before checking. A module that a local may not shadow, when a local hides every other top-level name. A pun on modules only, `(a, b)` by position on a tuple and by name on a module. A level between private and `pub` (`pub(crate)`, Ada's child packages, Go's `internal/`), which hangs on a layer above the file.

### 2.10 Cells and paths

**An address is a value, apart from the right to use it.** A copyable address is the pointer of C. It writes a doubly linked list, a pointer to a parent and a pointer with a tag in its low bits, and a pointer that is used once writes none of them. The right is a token, which is the counting the theory already does, and the search that finds it only proposes, as the search of 3.1 does (4.6). Rejected, with the prefixes `ref` and `mut` of 2.1: `Owned`, `from`/`in` and `keep`; an arrow on a parameter; `Ref(T, q)`, an address and a permission in one value, with the rule that taking the address takes a part; `address(...)` as the way to copy only the address; `Or(a, b)` and `Ref(T, at = e)`.

**`Ref(T)` is one word, never null, and an allocation with an offset.** The allocation never shows in the source, and two addresses of two allocations are never equal, whatever their numbers. A null from an allocator is `.None`, so zero is free for it: it is the niche Rust promises for `NonNull<T>`.

**A `Ref(T)` says that its cell ends below `2^64`, and not only that it is not null.** "Not null" alone is not kept by the additions that take no access. `with_address` took any number but zero, so it made a `Ref` to a record at `2^64 - 8`; the address of the field at offset 8 is `2^64`, which is zero in a word, and `.Some` of it is the word of `.None`: a `match` ran the branch the checker refuted, with no access asked anywhere. With the bound in the type, a field, an element and a range lie inside the cell, and the end of the cell is below `2^64`, so none is zero. The machine gives the bound for nothing: no allocation ends at the top of the address space, which C asks too, so that one past the end is an address. Only a function that makes a `Ref` from a number owes it. Rejected: an access asked by every address computation, which a function that only passes addresses on cannot give, and which makes `x[i].ref` and `p.f.ref` no terms; a test of the result when the program runs, which is a branch on every field address; a `Ref` that may be null, which costs the one-word `Option` and the `nonnull` of every parameter; a law that states the bound of any `Ref(T)`, which would state it of `at_cell(at, i)` at any `i` too, an erased term that is no address of the program.

**No `+` on a `Ref`.** An address is made by `.ref`, a field, an index and `slice` only, so each stays in its allocation.

**`index` gives a cell inside the array, and one past the end is an empty range.** One past the end as a `Ref(T)` is the address of a cell of `T` that is not there. It may end above `2^64`, at an array that ends at `2^64 - 8` for a `T` of sixteen bytes, and the address of its field at offset 8 is then zero. As a `Ref(Array(T, 0))`, which `slice(from = n, count = 0)` gives, it has no cell and no field, and its end is the end of the array. Rejected: `Le(nat(i), n)` on `index`, as C allows `&a[n]`, with a field step that asks an access or a bound.

**The content is a value in the access, not a type.** A local is already a type and a transparent value. A cell in memory adds `.Uninit`, and the access says what the cell holds. Rejected: the content as the type, a singleton type.

**`Content(T)` is what a cell holds, and "cell" is the place.** It is Verus's `MemContents<T>` and CompCert's `mem_contents`. `.Uninit` is C's and Rust's word, and never a value in the program: `x = .Uninit` would drop a resource. Rejected: `Cell(T)` for the sum, one word for the place and what it holds; `Contents` and `Slot`; `()`, a third meaning; `empty`, a reserved word; `.Empty`, which reads as the type `Empty`.

**A constructor of `T` where a `Content(T)` is expected is read under `.Init`.** A value of `T` already is, and a constructor is looked up in the expected type, where `.Node` would be an unknown constructor of `Content`. Rejected: `.Init(.Node(item, next))` in every access, the one place a program would write `.Init`.

**A read asks any part, a write and a move the whole, and the access says what is left.** A part is enough to know what the cell holds, and nobody else can change it while a part is held away from them. A write and a move change the content, so they need every part. The class of the type says which a read is, as it says everywhere what a use is (1.1).

**Reading is knowing.** A read gives its value and the equation with the content. Taking the equation apart where the value is bound makes the value the content by conversion, so no later proof cites the read, and a type that speaks of the content speaks of the value read.

**A write gives a cell a value of its type, and never changes the type.** The type of a cell leaves out the erased value parameters (2.3), so a `Vec` of other `items` is a value of the same type, and the full type is in the access. Rejected: a write that changes the type of the cell when the layout stays, with a relation between layouts to check it.

**The cell an address points to is the step `.deref`, and `.ref` gives the address of a place.** A coercion cannot say whether `pp: Ref(Ref(T))` is the word or the content. A named step is OCaml's `contents`, Swift's `pointee`, Ada's `.all` and Kotlin/Native's `pointed`. `deref` is reserved, so it is never a field, and it goes with `ref`. Postfix composes with a path left to right, which Sethi wanted for C, in Ritchie's history of it. `.ref` only computes an address and touches no access, so it stands on a place only: what is no place has no address to give. Rejected: the coercion; `.val`, which collides with a field of the cell; `.*`, Zig's, which reads badly and puts the copyable mark in a path; a prefix `*`, the mark, which forces `->` and `(*p)[i]`; a prefix `deref`, which forces `(deref p).f`; a postfix `^`, Pascal's and Odin's, which is the prophecy of RustHorn and Creusot and the xor of C.

**A field or an index step goes through any number of `Ref`s.** A `Ref` has no fields, so `p.item` has one meaning, C's `p->item`, and one load. Go, Zig, Odin, Nim, Ada and Oberon imply one dereference. Any depth is safe here: `.deref` is reserved, so no field shadows it, and Rust's trouble with more is `Deref`, a user's function, a hidden call. `p[i]` is never an offset from `p`, because a `Ref` has no arithmetic, as in Zig and Go. `.deref` before a field is an error, so a path has one spelling.

**The paths of a value that is a record only inside a branch are counted in that branch.** `Exchanged(.., ok)` is one tuple under `.Yes` and another under `.No`, so field 1 of one branch is not field 1 of the other and the branches cannot agree path by path. Each branch is checked against its own fields, and the value leaves the branch as a whole, which is one use of every field. Rejected: refusing the path, which forces a pattern binding of every field in every branch.

**A local is a value, and gets an address only where `.ref` is taken.** A local with no address is held where the backend wants. The local whose address is taken is a cell like any other: its access is in scope, a callee writes through it, and the name reads what the callee left.

**The cell of a local ends at its `}`, with its access whole.** The frame goes there. An access that left would be a right to memory that is gone.

**The cell of a local comes with a frame mark, which only its end takes.** With the access alone, a body that never ended the cell and gave the access in its result would be counted right: every token is used once. The access would then outlive the frame. The mark is a token that no declaration takes or gives, so the one way to use it is the end of the cell, and a body that does not end the cell is the usage error.

**An access that a result asks after the cell of its local ended is LUS4018, and not LUS4019.** The cell ends before the value of the block is given, and it ends with its access whole. So nothing is wrong with the part: the access is gone, and the error says where it went, as for any token that is missing (8).

**A `Ref` may outlive its cell.** Nobody holds the access, so nothing reads or writes through it. Only the address leaves, and the clang in use takes the address of a dead slot through `musttail` and `ret`, at `-O0` and `-O2` on arm64.

**`Array(T, n)` and `Ref(T)` are two formers.** A cell, an array, an array of addresses and a local array compose with no special case. `alloc` and `alloc_array` are two names because the backend computes two sizes. Rejected: `[T; n]` as the type, where `[u64; 3]` is three types for a `List(Type)` and an array type for a `Type`; `Cells(T, n)`, which needs an elision of `[0]` for one cell and mixes "how many" with "how held"; `Array(T, 1) ≡ T`, a former that is not injective, so unification has two solutions; one `alloc` over `Array(U, nat(count))`, a size that reads a variable of the program, as C's variably modified types do, with a hidden read and an unchecked product.

**The content of an array is the list of the contents of its cells.** An array is filled and emptied one cell at a time, so its content says which cells are full, and a read or a write at an index leaves `update` in it. `.Uninit` for the whole array is the list of `.Uninit`, and the checker goes from one to the other, so `alloc_array` and `free_array` speak of the list and a local array of the whole. An access to it is cut by range and by cell where a range or a cell is asked (4.6).

**The content of a piece of an array is spelled one way, whatever cuts made it.** A request that fixes a content compares it by conversion and then by 3.2 (4.6), and no rule about `List` is built in (3.2). A range cut twice, or a cell cut out of a range, would hold one content under two spellings that only a lemma makes equal, and `lend` of `vec.lus` first carried those lemmas by hand. So the checker spells each piece one way, by `take`, `drop` and `content_at` of the content of the array, and calls the lemmas of the prelude that say so itself, as it states the laws of addresses.

**An erased `Array(T, n)` is a list whose length is known, and a list given for one owes that length.** `array_len` is believed: it gives `Eq(length(a), n)` of any erased array. So a content of another length proves a false equation. With a binder for the content of an array written `List(Content(T))`, the `n` was lost: `array_len(.Nil, n = 5)` proved `Eq(0, 5)`, and both checkers passed it. The length is decided where the list is given, by the equations of the prelude and 3.1, and the binder of a content is the erased array, whose type keeps the `n`. Rejected: a proof of the length carried in the content, which every write would have to build.

**An access to an array is cast along an equation between arrays.** The lemmas of the prelude about the pieces of a content are about lists, and a cast along one of them had a family over a list, `c: List(Content(T))`, with `c` where the content of the array stands. A variable of type `List` has no length, so that family gives an array a content of no decided length, and it is no type. The family is over the array, and `array_eq` turns the equation between the lists into the one between the arrays. Its two sides are erased arrays, so each list owes its length where the lemma is called, which is where both are written out. Rejected: `array_eq` over two lists with the length of one, `long: Eq(length(a), n)`. Its result gives `b` for an array, and nothing in a signature decides the length of `b`: 3.1 reads no equation between two lists. Rejected too: each lemma stated between arrays, which would say the facts about lists twice.

**A `*` content is `.Uninit` where `.Uninit` is asked.** A `*` content may be forgotten, so `free` needs no write first. It is a step of the checker, never the equation `Eq(.Init(v), .Uninit)`, which would prove `Empty`.

**A record in a cell is forgotten field by field.** A record in a cell is its fields in cells, so `pop` of `chain.lus` frees a node with its `*` field `item` still in it. Rejected: reading `item` out first, a load that nothing uses.

**An array is forgotten cell by cell.** The content of an array is the list of the contents of its cells, and a cell of class `*` needs nothing to end wherever it stands in the list. `clear` of `vec.lus` writes only `len`: the block is then asked with every cell `.Uninit`, and the cells that held items are forgotten, beside the spare ones that were empty. The length need not be closed: an array of a `T` of class `*` is itself of class `*`, so where the cells are not known one by one it is forgotten whole, which is the same change of content. Rejected: asking a closed length, which `clear` does not have.

**No third cell state.** `.Out`, for a cell taken out of an array, breaks `move_array`, which leaves its source `.Uninit` whatever it held: two holders of one cell. Taking a cell out is a cut of the access (4.6). Rejected with it: `calloc` as a way to have no `.Uninit`, since zero bytes are a value of few types, and a cell of a type of class `1` must still be empty to be freed.

**A `Ref(T)` is typed, and a record in a cell is its fields in cells.** `p.next` has to be one load, and not a read of the whole record, which would also have to be copyable. As a library it is one hand-written offset per record, a memory bug in the trusted base; VST (`field_at`) and RefinedC build it in for that reason. So the address of a field and the cut of an access by field are built in, and a new record adds no `extern`. The cost: `Ref` and `Array` are known by name, and field order is a commitment, as in C.

**A record may be invalid in the middle of a change.** A field is written while the others stand, and the record is checked where the whole is asked: in a cell, where its access is mended, and in a local, where it is used whole. Rejected: a write that has to leave every later field well typed, after which a change of two fields that depend on each other takes the record apart and builds it again.

**A token inside a shared content comes out at its part, and only when it has one.** The tokens of a `Vec` are used by following the written path, with the part of the outer access: a reader of the `Vec` reads its buffer. Five tokens have a part: an `Access`, an `Alloc`, a `Stake`, a `Device` and a `Seen`. A token with no part cannot be cut, so below 1 it stays in: two holders of a part of the cell would each hold it.

**An access is split by part only when every token its content holds has a part.** Otherwise two holders of a part of one cell would each hold a `Prophecy`, which is used once. `Splits(T)` says it of the type, so it is asked once, where the access is split, and an access of a part below 1 never holds such a token (3.7). An access inside the content is split with it, at its part scaled, so an `Access` to a cell of `U` splits only when `U` does: with every `Access` taken to split, an access to a cell that holds an access to a cell that holds a `Prophecy` would split, and two holders would each hold the `Prophecy`.

**The cut of a record gives its shell, and a mend of fields that hold what the content of the shell has gives back that content.** The shell is what is left of the access when its fields are taken: the erased fields and the padding. Without it the mend chose the erased fields again each time. Two holders of two parts of one record could each mend with other erased fields, and `agree` (4.6) would then prove two different values equal: the model has that derivation of `False`. So below part 1 the mend gives back the content of the shell and no other. It does so at part 1 too, where no field changed: no rule of conversion makes a constructor applied to the fields of `held` equal to `held` (below), so with the mend always a use of the whole, a function that only read, as `get` of `vec.lus`, could not give its access back as `Access(vector, held)`. Writing `vec.lus` showed it. Where a field changed, the mend asks part 1: nobody else holds a part, so the erased fields are found or decided where the whole is asked, and a field is still written while the others stand. Which of the two applies is read off the fields and the content of the shell: a field in the program by its content, and a `tracked` field as a request at the type that content gives it. The model showed that a mend below part 1 has to compare the fields. Where the content that is asked is known it says which mend is tried, so the search does not go back on one (4.6). At part 1 the mend gives any content whose fields are what the cells hold, and not only a constructor that is written: a variable `held` is no constructor applied to its fields, for the same lack of a rule of conversion. Rejected: a mend that finds the erased fields at any part.

**The cell of a field whose type mentions other fields has a some-type.** In a `Vec`, `buf: Ref(Array(T, nat(cap)))` mentions `cap`. With the cell of `buf` at that type, and no write changing the type of a cell, `mut vector.buf = to;` in `grow` was refused: the new block has another length. Writing `vec.lus` showed that the rule could not be written as it stood. So the cell leaves the other fields out, as a cell of `Vec(T = u64)` leaves `items` out: it takes the field's type at any value of them, and the fields are checked against each other where the record is mended, which is where a record is checked (below).

**A field mentions another through one that it mentions, and the type is read with its definitions folded.** The fields left out are the erased fields of a tuple type (2.3). The type of one may name another, and the tuple has to bind that one too: so what a field mentions is closed under what those fields mention. The type is read as it stands after evaluation, with no definition unfolded, as an implicit binder is read off the text of a signature (2.3): which fields a cell leaves out does not change with the body of a definition.

**A `tracked` field comes out at the cut, not where it is asked.** The cut leaves the shell, which is the erased fields and the padding and holds no token. So after a cut the tokens of the content are in scope with the accesses to the fields, and the mend takes them back.

**The checker goes between `.Uninit` and `[.Uninit; n]` with the whole access only.** With a part, one half of an access could be spelled each way, and `agree` would give `Eq(.Uninit, .Init(..))`, which is false: the model derived `False` from `spread` at any part. With the whole access nobody holds the other spelling.

**The read that moves a value out is `move_out`.** Rejected: `take`, which hides the list function `take` of the prelude, the one that the cut of an array by range is stated with.

**The laws of addresses are declared, and the checker states them where it cuts.** A range of a range and a cell of a range are addresses inside the array, and `at_offset` and `at_cell` are declared, so nothing computes that. Three equations say it. The checker states them itself, as it states the facts of the tokens (4.6), since it is the one that cuts. They have no condition: an address is an allocation and an offset in it, and the laws are the arithmetic of offsets. What keeps an address inside its array is what `index`, `slice` and a cut owe.

**No record update form.** `mut v.field = e;` followed by `v` says the same, with no special rule for a listed field that is used once.

**Field paths, with usage counted per path.** A record is its fields, so what is used once is counted field by field. Otherwise most of `vec.lus` is taking a record apart and building it again to touch one field.

**The core has projection, and no eta rule for records.** A type has no block to bind fields in, and a binding changes what the checker knows of `v` where a read should not. Rejected: eta in conversion, a rule of the trusted core that saves a pattern binding, which says what the program relies on.

**`Part` is the positive rationals.** Rejected: a tree of halves, which cannot say a third, and cannot scale a token held inside a shared value, which is a product. The cost is a second sort in the trusted arithmetic of 3.1, and it is taken. `m/n` is one literal, so a part stands in a type, where no operator does (2.12).

**`address` exposes nothing, and `from_exposed` is the only way from a number to an address.** A number says nothing of the allocation, so it gives no address back unless the allocation was exposed. `address` is `ptrtoaddr`, which is in LLVM 22; the clang in use has not got it, and `ptrtoint` there is the same number and only tells LLVM more than it needs. `expose` takes the access because it is no function of its argument (1.3). Rejected: `address(...)` as the way to copy only the address, when a `Ref` is the address already.

**`with_address` owes that the number is not zero and that a cell at it ends below `2^64`.** It makes a `Ref` from a number, so it owes what the type says. The two are two premises, `not_null` and `fits`, in the forms `placed` gives them, so each is a hole of 3.1 where the access is in scope. A tag in the low bit proves `fits` from the alignment and the bound together: the cell ends at a multiple of its alignment below `2^64`. Rejected: one premise that is a pair, which no fact of `placed` is and a call would have to build; a bound on the difference from the number of `at`, which says the same less directly and needs the access all the same.

**`from_exposed` owes no bound.** It gives back an address that was exposed, and `expose` took an access at it, so the address was the address of a cell. A premise would ask the access again, and the cell may be freed by then: an address that outlives its cell and comes back from a number is what `from_exposed` is for.

**The laws that bring an address back are declared, and `with_address_back` is proved from them.** `with_address` is declared, so nothing computes which address it gives. Two equations say it: an address at its own number is that address, and two moves are the second one alone. What a program needs, that a tag put in and taken out leaves the address it started from, follows from the two and `nat_inj`, so it is a lemma and no third assumption.

**`size(T)` and `align(T)` of a closed type compute to their number in conversion.** A size is a fact of the layout, as `4 + 4` is `8`. Read as numbers by 3.1 only, `Ref(Array(Byte, size(u64)))`, `Ref(Array(Byte, 8))` and `Ref(Array(Byte, size(Halves)))` were three types, and every view of a cell as bytes carried a cast on its address: a cast that erases to nothing, and that the search for a token does not see through. With the rule they are one type, and a union is written with no cast. The cost accepted: the layout of section 5 enters definitional equality, so both checkers compute it wherever two types are compared, and a change of the table changes which types are equal. A type that is not closed stays stuck, so a goal inside a generic function does not change with the text around it (3.1). Rejected: an `n` with `same: Eq(n, size(T))` on `value_at`, `as_value` and `as_uninit`, which types each call but leaves no homogeneous law back from a cell to its bytes: `bytes_of(value_at(raw))` and `raw` would be of two types.

**`align(T)` stands beside `size(T)`, and `Aligned` is a definition over it.** A tag in the low bits of an address has to be proved free from the number of the address. Declared as a fact with no body, `Aligned(T, at)` said nothing of that number, and `tagged.lus` tested the bit when it ran. As the equation `Eq(rem(nat(address(at)), align(T)), 0)` it is a hypothesis of 3.1: the alignment of a `u64` is eight, so the low three bits are zero. With the definition, `aligned_bytes` and `unaligned_at` are statements about numbers, so each is proved from a law that says less: `bytes_of` keeps the number of an address, and `Unaligned(T)` has the alignment 1.

**A value in a cell is its bytes, and there is no union type.** A cast and a union are one move: an access to a cell seen as an access to its bytes, and back when the bytes are a value of the type. An integer read from the bytes of an address is its number and exposes nothing, and no number is `Valid` at a `Ref`, so the way from a number to an address stays `with_address` and `from_exposed`. What stays trusted is the table of layouts, the order of bytes, what LLVM says of `load`, `store`, `memcpy` and `freeze`, and IEEE-754 (0).

**Raw memory is cells of `Byte`, and the access to the bytes of a cell is an `Access`.** A byte of memory is a number, a piece of an address, or nothing defined, and a copy of a record that holds an address copies all three. The rule first gave the bytes of a cell as cells of `u8`, and it could not be written: the content of a `u8` cell is a number or `.Uninit`, so a copy of a record that holds an address could not say what its bytes are. With `Byte` as the type of the cell, the access to bytes is an access to an array, at `bytes_of(at)`, and it is cut by range, split by part and found by the search with no rule of its own. A `Ref(Array(u8, n))` stays numbers. Rejected: a second token, `Bytes(at, bytes, part)`, for which the cut by range, the parts, the facts and the search would be stated a second time.

**A byte that nothing defined is the content `.Uninit` of its cell, and no `Byte`.** A cell that is empty is `.Uninit` at every type (above). So a `Byte` is what `MaybeUninit<u8>` is in Rust, `std::byte` in C++ and `b8` in LLVM 23, less the undefined, which stays with the cell. Rejected: a value of `Byte` for it, which the rule first had, a second spelling of the empty cell.

**`Byte` is a plain `* Type` of one byte, in the program.** Every system that has a raw byte makes it a value: Rust, C++, LLVM 23. It is read, written, copied and forgotten as any value of class `*` is, so raw memory is allocated, read and freed with no rule of its own. The backend lowers it to `b8` where LLVM has the byte type, and to `i8` with no `noundef` where it has not, as Rust does. The first design kept `Byte` out of the program, of class `0`, for fear of what a `load i8` does to a piece of an address, and paid four exceptions for it: a type of class `0` with a size, which fitted `T: 1 Type` only as the cells of an array, whose read was an error, and whose content was forgotten by a rule of its own.

**`bytes.number` makes a byte from a number, `bytes.piece` only names one, and `bytes.value` gives the number of any byte.** A piece of an address is what a cell holds after an address was stored in it: a program reads one, and makes none from an address. Its number is that byte of the number of the address, and exposes nothing, as an integer read from the bytes of an address does (above). There is no arithmetic on a `Byte`: a number is a `u8`.

**`copy_bytes` copies what a loop of reads cannot.** A read takes no `.Uninit` cell, so a loop over the bytes of a record stops at its padding. `memcpy` copies a byte that nothing defined and a piece of an address as they are. `freeze_bytes` goes the other way: what it leaves is numbers, a byte that nothing defined becomes some number that stays, and a piece of an address that byte of its number.

**`copy_bytes` and `freeze_bytes` make no address and no false equation.** `copy_bytes` reads its source at any part and leaves in the target the content the source has, the one every holder of the source agrees on. `memcpy` copies a piece as it is, so the target holds what its content says, and the only equation it gives is between what the two hold. `freeze_bytes` changes the content, and takes the whole access for it, as `as_value` at part 1 does: no other holder keeps the old bytes. It leaves numbers, which no rule reads as an address, and says nothing of what a piece became. So neither asks `Kept`: the hole that `Kept` closes is a move below part 1 that writes the content of the cell anew (3.5).

**A value goes to `Unaligned(T)` and back by two functions that are no instruction.** `Unaligned(T)` is a declared type, so that its alignment is the table's and a field of it packs its record. Nothing made a value of it: a packed record could be declared and neither built nor read. `pack` and `unpack` are the bits they are given, as `bytes.number` and `bytes.value` are, and two laws say that each undoes the other. Rejected: a read and a write at a `Ref(Unaligned(T))` that take and give a `T`, which gives `read` and `write` a second type for one cell and leaves a packed record with no constructor; `Unaligned` as a `type` with one field, which has the layout of its field and so its alignment.

### 2.11 Literals

**Literals are typed by expectation, and `nat(literal)` reduces.** No `zero_u64`, no `nat_zero`, and none of their casts.

**`Nat` is kept in binary by the checker.** Decided arithmetic needs it, and `pow2(64)` computes to a literal and is not an extern.

**One integer type for each width and sign, and no implicit conversion.** Bytes need `u8`. C's promotions are a known source of bugs, and Zig, Rust, Austral and Verus have none (2.12).

**The integer types are one declared former, `Integer(sign, width)`, and `u8` to `i64` are its definitions.** An operation is declared once, with its sign and its width as keys. Unification finds a binder under a declared former (2.3), so with one former the keys are found from the type of an operand, and a call writes none. With eight declared types and `Integer` a definition that chose among them by a `match`, nothing was found under the `match`: every call by name wrote its keys, or took a default that was right for `u64` alone.

**`nat` is over an unsigned type, and `int` over any.** The value of a signed integer is no natural number, so `nat` of one is a type error, where it was a term of which nothing was assumed. Every integer has a value that is an `Int`, and a conversion between two signs states one equation over it. On an unsigned type the two are one number, `int_nat`, which 3.1 reads with no word.

**Three conversions, generic in both ends.** A C `int` has to become an index, so a conversion goes between two signs, and a table of one function per pair of types is 56 functions. The source is found from the operand and the target is written, so one name serves every pair. `convert` owes that the value fits, as an operator owes that its result fits; `convert_checked` decides it when the program runs; `convert_wrap` keeps the bits, as `add_wrap` does. Rejected: `widen` and `narrow`, between two widths of one sign, which had no way from an `i32` to a `u64`.

**`Int` division rounds towards zero, and `int_floor` and `int_mod` stand beside it.** `int_div` and `int_rem` are what the division of the machine gives, so the equation of `/` on a signed type is one function. A shift right of a signed integer rounds down, and the bits of a signed integer are its value modulo `pow2` of the width, which is never below zero: `int_floor` and `int_mod` say those two.

**`-` before a number is part of the literal, and there is no unary minus.** A negative constant is then a value form and owes nothing. The negation of a variable is a difference, `0 - x`, and owes that it fits as any difference does: the least value of a signed type has no negation. The `-` stands right before the digits, with no white space: after an operand `-` is the difference, so `x -1` is one, and `-` then a space where an operand starts would be the unary minus there is not.

**`[a, b]` and `[e; n]` are typed by the expected type, and `[e; n]` needs `e` copyable or `.Uninit`.** One literal serves `List` and `Array`, as a number serves `Nat` and `u64`. `n` copies of a value of class `1` would be `n` copies of one resource.

**A string literal is a `Ref(Str)` with its `Frozen`.** It is static data read in place. Nobody holds its whole access, so nobody writes or frees it, and the fact says so to every reader (4.6).

### 2.12 Operators

**Operators for machine integers only, fixed table.** An operator is one instruction and never a hidden call. `+` compiles only with a proof that it fits.

**An operator in a block's tail expression is hoisted after the block's statements.** Its equation stays in scope where the names it mentions are. A block with no statement is transparent, so `{ upper - lower } / 2` leaves its equation for the rest of the statement, where a measure reads it.

**A shift on a signed type owes two facts of `int(b)`, and a signed division that the divisor is not `-1` under the lowest dividend.** The count of a shift has the type of the value that is shifted. On a signed type it may be below zero, and `nat` is not defined there, so what is owed is `IntLe(0, int(b))` and `IntLt(int(b), w)`. The lowest value divided by `-1` is the one quotient that does not fit. Stated on the operands it is what `div_checked` tests, two compares, and its `.Error` says which case it was. Rejected: "the quotient fits", which the rule first said: a fact about `int_div` of two values that are not closed, an atom to 3.1.

**Integers: an operator takes the width of its operands, `Int` in the prelude, wrapping by name, `*` for the product.** C's promotions are a known source of bugs, and Zig, Rust, Austral and Verus have none. Wrapping is rare, so it is `add_wrap`. The mark is a prefix, so `*` between two operands is not confused with it. `/` and `%` by a literal stay decided; a product of two variables takes a proof or `mul_checked`, as Verus turns nonlinear arithmetic off by default.

**`==` on two addresses compares their numbers, and never gives `Eq(a, b)`.** Two addresses of two allocations are never equal, whatever their numbers (2.10), so equal numbers do not make two addresses one.

### 2.13 Tuple types

**Tuple types replace the pair types of a library.** `Pair`, `Sigma`, `Exists`, `Refined` and `Pack` are one idea written five times, with predicates as lambdas, in the signatures a person reads.

**A tuple type is a list of binders in parentheses, with no keyword.** A parameter list is a telescope, and `:` against `=` tells the type from the value. Rejected: a word `tuple`; a `type` with a field list, which reads as nominal.

**A field mentions an earlier field bare.** As a parameter and a constructor field do. A field may hide an outer name, and renaming a structural field costs nothing. Rejected: a self name; in the 21 tuple types of the library that had one, the hazard never occurred.

**A tuple type has the class its fields give.** It is a `type` with one constructor (2.4), so it needs no tag, and the two answers of 1.1 are read off its fields.

**Two tuple types are the same when their fields are, whatever role each field has.** The role of a field is read off its mark and the class of its type, and the class of a type variable is known at the instance only (1.2). Compared with its role, `(left: P, right: Q)` of `at_unpair` was another type than the tuple that `at_step` made with a fact for `Q`, and no call could take that pair apart. The mark stays compared: it changes the layout. Rejected: a second `at_unpair` for a pair that holds a fact.

**A tuple value and a tuple pattern follow the class of the tuple type.** As every call does (2.3).

**A some-type is a tuple type.** The parameters left out and the value are a tuple, packing is building it, and going through to the value is a projection. So the core gains nothing for it.

**`{ e }` groups, and `(e)` in a value is an error.** `(` opens a list and nothing else. Rejected: `(e)` as grouping, which Rust has beside `{ e }`, a third reading of `(`.

**As a value, `(name)` is the tuple whose field `name` is the variable `name`.** A bare name is the pun on a named binder (2.3), and a tuple value of several entries writes it: `(got, stack = rest)`. A tuple of one written entry was the one place that had to write `name = name`. Where a tuple with that field is expected `(name)` has one reading, and it is a list, not a grouping: any other `(e)` stays the error. Only the expected type tells that tuple from a grouping, so the error for `(name)` where no such tuple is expected is the checker's, under the code of the syntax error.

**A tuple pattern of one entry, `(name)`, binds the field of that name.** A call most often gives one value in the program beside tokens and facts that are found, so the pattern of one field is the common one, and `(got = found)` makes the writer invent a second name for it. Nothing groups in a pattern, so `(name)` there has one reading. It binds a field of any class, a `tracked` one too: the pattern says by its form that it takes one field by name, where a bare name in a longer pattern is the pun on a named field (2.3). Rejected: keeping `(name)` an error in a pattern because `(e)` is one in a value.

**A tuple of one field exists, and its value is written by name.** Code that builds tuple types from a `List(Type)` trips at one otherwise: Haskell added `Solo` (base 4.15) for generic code and Template Haskell, Rust has `(T,)`, with trait impls over tuples that start at one, and Python `(x,)`. A named field does not touch grouping. Rejected: no tuple of one; `(x: T)` equal to `T`, two spellings of one type, which is also why `()` stays out.

**A tuple value where a type is expected says to name the fields.** `(u64, u64)` is a tuple of two types and never a type. A writer who comes from Rust needs the repair, so the message gives it.

**No unnamed tuple fields, no `()` for `Unit`, no `in` clause on `match`.** Two spellings of one type; a production for one line of prelude; indices are unified.

### 2.14 `loop`

**`loop` is a function called where it is written; the back edge is a call.** With no SMT solver the new proofs are passed by hand, and an argument list is where they go. It is what the backend builds, a block with parameters, and of its two forms the one ATS recommends.

**A loop is a counted callee wherever it stands.** Rejected: an erased callee in an erased position, so that moving a loop into a proof rewrites every `self`.

**A loop captures a token it leaves as it found it, and a token that changes is a state.** A loop invariant is the rule that weighs most on a writer. VeriFast, Pulse and Viper frame by themselves what the loop invariant does not cite. CN and Verus have the writer repeat it, and CN documents the confusing errors that follow. So only what changes is written, and it is written where every other invariant is: in the type of a state.

**At an exit the value of the loop is made first, and takes the captured tokens it names.** With a captured token asked at every exit as it was at the entry, a loop that is the last expression of a function whose result names that token asked it twice: once for the exit, and once for the field of the result. `serve` of 2.14 is such a loop, and writing the library showed it. So the value comes first, and only a captured token that it does not take is asked as it was at the entry.

**A state is taken, and leaves the loop only in its value.** A state is a parameter, and parameters are taken (2.5). A token that the loop changed is then in the type of its value, where the code after the loop reads what it holds.

**A loop with no exit fits any tokens.** Control never gets past it, so no token has to leave it, as none has to leave a `match` with no branch (2.6). So `abort` takes the `Host` and gives `Empty`: the `Host` that `exit` gives back at each turn has nowhere to go and owes nothing.

**A write in the body to a local from outside is carried as a state.** The next turn starts from the states, so a value rebound in the body would be lost at the `self` with no word. What changes from turn to turn is in the state list, for a value as for a token.

**`self` is callable in tail position only, and that is checked.** Constant stack is what makes it a loop, so the reader must not have to check it. No destructor runs after a call, so a syntactic tail call is a real one.

**The last statement of a block with no value is a tail position.** Otherwise a loop that writes a cell and goes around, which has no value, could not go around, and a function with no value could not end in a jump. Nothing runs after that statement either.

**An inner loop in tail position may jump to the outer one.** Both are join points in GHC's sense (Maurer, Downen, Ariola and Peyton Jones, *Compiling without continuations*, 2017), where a jump to an enclosing join point is allowed from one declared in its tail. The core gains nothing: two functions that only tail-call each other are a cycle, which section 5 compiles as jumps. So `break` and `continue` stay out: a labelled `continue` is that call, and a `break` is a value in tail position.

**A `loop` has no result type; an invariant is a state.** Rejected: `-> T` on a loop, which read as its type and was an invariant, since `T` could mention the states; it owed a conversion at every call where a state owes the invariant.

**The start value of a state sees the states before it.** A fuel over a state needs it. A state's own name there is still the outer one, so `vector` is `vector = vector`.

**A loop state writes its type only where the type is the invariant.** Nothing is inferred (1.2): the type of the first value is right whenever it mentions no other state. A wrong guess is a type error at the first call, never unsound.

**No `for` and no iterator protocol in the language.** `for x in v` calls a `next` that nobody wrote, found by instance search. An iterator over a `Vec` is a resource, so it is loop state anyway, and the bounds check that iterators remove in Rust is already gone. A protocol can be a library convention inside a `loop`.

**No loop call that names only what changed.** It is a second spelling of a call. Repetition costs a language model little and ambiguity a lot.

### 2.15 Constants and keys

**`const e` computes, and `const T` is the type of what the checker computed.** They are a value and its type, as in staged type theory: the stage is a property of types (Kovács, ICFP 2022), and a value of the earlier stage has the type `□A` (Davies and Pfenning). `□A → A` holds and the converse does not (LUS2030). One word serves both: a type is never computed, so `const` before a type and `const` before any other expression never meet. On a binder it is the binder's value: a key, compiled once per value. Over `Ref` it is the address, a symbol and an offset. Rejected: a second word for the type; one spelling for two forms is refused where both take the same operand, and these never do.

**`const` is a prefix of an expression, not a statement word.** One rule for a binding, an argument and a block, as Zig's `comptime`; Rust writes `const X` and `const N: usize` with one word, and here the parameter writes the type. Rejected: `const x = e`, a second spelling; constants at the top level only, away from their one use.

**A value form needs no `const`, and a term is closed when it mentions no variable of the program.** Nothing in a value form computes. An erased binder is not a variable of the program, and a binding is transparent, so a name bound to a closed term is closed. A call that is no term is a new value (1.3), so its name is not closed.

**The value form of an array is its literal.** `[a, b]` and `[e; n]` are the only values of `Array(T, n)` (2.10), so a constant of that type carries one, typed at the array as any literal is, and the backend emits it as it emits a literal in code. Rejected: the list of the elements, `.Cons(a, .Cons(b, .Nil))`, which is a `List(T)` and no `Array(T, n)`: a value form of another type than its constant has to be read by a rule of its own in every pass that types it.

**A call under `const` makes no action.** The checker runs it and the body holds the value form, so nothing of the call is in the program: `table = powers();` is eight words of data, and `table` stands in a type as any constant does. Rejected: counting the call as a call of the body, which makes every constant built in the checker's memory a new value at each mention, and no table could be named in a type or read through its `Frozen`.

**A cell of an array is a step, and the checker's memory is bounded.** A step that builds `[e; n]` would otherwise cost one step for any `n`, and the limit of steps would bound nothing. With it, the steps bound the memory, and the bound on the cells alive is a second fence that needs no count of steps to hold. Both are limits of the compiler, as the steps are. Rejected: a limit in the language, which a program could then depend on.

**A stuck proof of one constructor does not stop a run.** The fuel of a loop goes down through lemmas over decided proofs, which do not reduce to a constructor. Code that runs takes `Acc` apart and nothing of it is left (1.3), so the machine does the same and the run goes on. Rejected: unfolding the proof at each turn, which makes the number of turns depend on what a lemma unfolds to, and costs the checker what the program never pays.

**A block is read for what is closed as typing reads it, once.** The name of a new value is a variable from its binding on (1.3), so it is not closed and neither is a field read off it, and the class of the rest of the block is the one typing gives it. One reading means one answer: what LUS2028 asks never differs from what the type of the block says. Rejected: reading the block again from each binding, with the bindings before it as their values and the ones from it on as variables. It costs the square of the length of the block. It also reads a field off a new value two ways, by the sort of the field where the name is its call and as class `1` where the name is a variable out of scope, so the error could depend on where in the block the reading started.

**A closed computation without `const` is an error.** Otherwise an edit from `crc_step(crc = 255)` to `crc_step(crc = input)` moves work from the checker to the machine with no word; with `const` it is an error at the binding, "stuck at `input`". The writer chooses: `const`, an input, or the literal. A call that nothing could compute, of an extern with no equation or of a definition that may not end, runs as written. A call that is no term is never a closed computation: what it gives is a new value at each call (1.3), so nothing computed once could stand for it, and `chain.empty()` writes no `const`. Rejected: folding in silence, the cliff of Zig's inferred "comptime-known"; running it as written, an `add` nobody asked for, and no rule for the top level, where nothing runs; `!` on a call that runs, a mark on every call; `'` on a name that depends on a parameter, a mark per mention, or at the declaration a mark on the common case; `:=` for a binding that runs, which cannot mark a parameter.

**`const` on what adds nothing is an error.** One spelling, as for a mark (2.1).

**`.ref` of a constant is the address of its value in read-only static data, with its `Frozen`.** A table as an immediate is copied at each mention; its address puts it in static data once. Nobody holds the whole access to it, so it is never written or freed, as Rust's `'static` and Mojo's `StaticConstantOrigin`, and the fact says so to every reader (4.6). It is `.ref`, the one way to take an address (2.10), on any constant, so every value form is emitted.

**An address inside a top-level address is a value form, and an element of it is `at_cell` itself.** A symbol and a constant offset is an address constant in C and to every linker, so it costs nothing and is the same address at every mention: it stands in a type, in a top-level definition and as a key. The offset of an element is written with the function that names it in types, so the tokens are found at it by the rules they are found by anywhere, and nothing new is said of addresses. The index is a number inside the array, which is what `index` owes. Rejected: a call of `index`, which is a new value at each call, so two mentions would not be one address and no definition at the top level could hold it; a third way to write an address, beside `.ref` and the steps of a path.

**A top-level name of an address inside a constant gives the `Frozen` at each mention.** The fact holds wherever the address is made, and a mention of a top-level name is its value form. Rejected: a `Frozen` passed to every reader of `entry`, which is the cost `.ref` of a constant was made to remove.

**A key, `name: const T`, is `const` read from the other side.** "What I receive is closed" lets the body treat it as known, match on it and use it as an immediate, and honoring that means one body per value, as `T: Type` already has. Rust's const generics and Zig's `comptime` parameters are this. A key that takes many values is an input, and costs code size, which the signature shows. Rejected: a key inferred from the body, so that a body change breaks callers; a key read off the signature by a rule, implicit where the word costs nothing.

**A key's argument is computed, not only closed.** A closed term that is stuck has no value to compile for, and with a key of class `1` it spends a token at the call and again after it. Rejected: closedness alone.

**A `const` over a key is computed per copy.** In the generic body a key has no value yet, and each copy has one. Rejected: refusing `const { n / 2 }` over a key `n`, which makes a key useless to compute with.

**What the checker evaluates is read off signatures, and the externs of `machine.lus` reduce on literals.** Only an extern with no equation and a definition that may not end stop a body. Go and Ada compute constants exactly and refuse overflow; here overflow is the decided obligation it is when the program runs, and a checked form carries its refutation in `.Error`, so it needs no rule. Rejected: refusing an extern over plain data that has no equation, "give it a `Host`", a false capability on a pure C function.

**The checker has memory of its own, and runs there the calls that are no terms.** Otherwise no `const` builds a table through a `Vec`, or runs an allocator written in Luminus. C++20 opened the same door (P0784) with the rule that every allocation is freed before the evaluation ends, "transient", which counting the tokens gives here for nothing. It has the target's layouts, so that what is computed is what would run. The number of an address is stuck, since the program that runs never has it, as C++ refuses `reinterpret_cast` in a constant. Rejected: no memory under `const`; an allocation that survives into the program, C++'s non-transient allocation (P1974), left pending.

**A constant may change, in the checker, on a path the checker decides.** `□A → □A` breaks nothing; it is Zig's `comptime var`. In a branch of a `match` on a value of the program the constant after the join would depend on the input, which Zig refuses as "store to comptime variable depends on runtime condition". Rejected: constants that never change; a constant inferred from a value form, which makes `count = 0; mut count = count + input` an error.

**A function whose result is `const` runs in the checker at every call.** A helper that only computes says so in its signature, as C++'s `consteval` and a Zig function whose return type exists only at compile time. The stage is read off the result, never off the body. Only its result reaches the program, so its binders may be addresses and tokens of the checker's memory. Rejected: a word such as `comptime fn`.

**`memory.static` runs in the checker.** The top level stays the checker's (2.2), and the value a cell of static memory starts with is computed, as every value at the top level is. A call anywhere but as the whole value of a top-level definition is stuck, the error of every `const` that has no value: a cell made inside a function would be made once per call or once per program, and neither is what the text shows. Rejected: a silent hoist of the call to the top level.

**The body of a function the checker runs has no closed computation.** LUS2028 keeps work from moving between the checker and the machine with no word. In this body nothing can move: all of it is the checker's, and its `const` binders are closed, so nearly every line would be one. Rejected: asking `const` there, a word on every statement that says what the signature said.

**A `const` binder of a function the checker runs is no key.** The whole function runs in the checker, so there is nothing to compile once per value, and the call writes the binder as it writes any other.

**A materialized value holds no token.** It is pasted into every place it stands, the `!` of linear logic, and a copied token is a resource from nothing (LUS2031). A constant of class `1` with no token is allowed, fresh at each mention: its copy duplicates nothing that exists. A constructor of a `tracked type` is a token, with fields or with none, so an empty `Stack`, which holds the `.Nil` of `Holds`, is no constant: copied, it would be a token that its module did not make. Inside what the checker runs nothing is copied, and a token is fine.

**Two constants with equal values may share an address.** Read-only data with equal bytes is merged by a compiler and a linker, as C allows for two string literals. Nothing in the language says otherwise: a constant has no access, only its `Frozen`, and the fact that two accesses are apart is of two accesses whose parts sum above 1 (4.6), which no reader of a constant ever holds.

**`0` does not change.** `const` is not looked at in a type or a proof, and a mention of a `const` value does not make a definition erased.

**Other precedents.** Rust's `const` is inlined and has no address, unlike `static`. Zig's `const` is comptime-known, and Zig has no code before `main`. C 6.6 and C23 `constexpr` evaluate during translation. Go's untyped constants have arbitrary precision, and Ada's static expressions are "evaluated at compile time, exactly". Lean's kernel reduces a definition.

**`.ref` of the name of a cell of static memory is the address of a word that holds the address.** The name is the address of the cell, a value like any top-level name, and `.ref` of a top-level value is the address of that value in read-only static data. One rule covers `limit.ref`, `first.ref` with `first = counter;`, and `counter.ref`: a name and its alias mean the same. A writer who wanted the cell gets a `Ref(Ref(u64))` where a `Ref(u64)` is asked, and the mismatch names both types. Rejected: an error that says "the name is the address already". It would make `counter.ref` an error and `first.ref` a value, and it would leave no way to write what C writes `&ptr` for a pointer in static data.

## 3. Proofs

**Lemmas are proved, not assumed.** An unproved lemma is a declaration in disguise.

**A hole of a function type to a proposition is decided under its parameters.** A lambda around `_` says nothing the type does not, and the parameters are hypotheses like any in scope.

**A `decided` term holds what it reads: the hypotheses its evidence names, closed over the locals those and the goal mention.** A term closed over every local in scope, with every hypothesis in scope, has the size of the scope, so a function of n statements with a hole at each stored n terms of size n: the checker met its limit at about eighty statements, the kernel read each hypothesis again at each hole, and every pass that walks terms needed a rule to look past the arguments the goal does not read. Held by what the evidence names, the size of a hole is the size of its proof. A reading from fewer hypotheses has a refutation whenever the certificate named none of the ones left out, so the second reading loses no proof, and the kernel needs no rule for it: it reads what the term holds, as before. Rejected: closing over the whole scope, which is quadratic. Rejected: the hypotheses that share an atom with the goal through any chain, which the text could state with no word about the search, but a chain of bounds ties most of a long function together, and a goal proved from a contradiction among hypotheses far from it reads none of that chain. Rejected: an open term with free variables, which is the smallest: a term that is moved under other binders, put in the solution of an unknown or compared at another place would carry a goal and hypotheses in the store that no substitution reaches, so every pass would renumber them by a rule of its own, and a closed term applied to locals is moved by the rules every application has. What the search names is seen by the program at one place, the capture of 2.5, and there a hole that holds less captures less.

**`Empty` is a goal form, and its certificate refutes the hypotheses alone.** The goal has no atoms. Rejected: `match _ { }` for an impossible branch, which needs a rule of its own for the scrutinee.

### 3.1 Decided arithmetic

**`size(T)` and `align(T)` at a closed type are numbers to both checkers.** `freeze_bytes(count = 8, ..)` on the bytes of a `u64` owes `Eq(8, size(u64))`, and an address aligned for `u64` has a remainder of zero by `8`: with the layout an atom, neither is decided, and the bytes of a cell could not be read. The layout of a closed type is section 5, a table, so the kernel computes it as the checker does and nothing is trusted. Rejected: an atom in the kernel, which made every certificate that used a size unreadable to it. Conversion computes the same numbers (2.10), so a type that 3.1 measures and a type that is compared never disagree on a size.

**A type is closed by what it names as written.** A tuple type written in a function stands under the binders of the function and names none of them: `size((low: u8, high: u64))` is 16 there as at the top level, and a goal must not change when the text around it does. Rejected: closed as "stands under no local", which is what an implementation sees first and made the size of the same tuple type an atom inside every function; `Ref(T)` read as one word where `T` is a local, which is true of the bytes and would make "closed" two rules, one by former.

**The equations of the steps of the contents are hypotheses of the problem, held by the hole.** A step rewrites `length(append(l, r))` to a sum, and the certificate is over the problem after the step. Who checks the certificate builds the problem again from what the `decided` term holds, so the equation has to be there, with its chain of lemmas, at a place the text fixes: after the hypotheses of the scope, before the ones made of them. Rejected: rewriting the terms where they are read and holding nothing, which makes every reader of the problem take the same steps in the same order with no term to show for them.

**The checker decides linear arithmetic; nothing else is automated.** Bounds and overflow are most of what machine code proves, and the fragment is decidable: a proof or a counterexample, never a timeout. It is erased, so it hides nothing that runs.

**A hole whose type is fixed is decided where a goal needs the fact it stands in.** `filled = snoc_spare(.., _, ..)` in `push` of `vec.lus` is an equation the mend of the next line needs, and its proof holds a hole. Decided last, the hole comes after the goal that waits for it. It is decided under the hypotheses in scope where it stands whenever that happens, so deciding it early gives the same answer. Rejected: setting such a hypothesis aside until the end, which leaves the goal with no answer; asking the program to state the fact of the hole on a line of its own.

**The arithmetic procedure emits a certificate, and a small checker verifies it.** A certificate is sums, divisions and case splits over big integers and exact fractions, and needs no unary derivation about `2^64`, which cannot be written down. The search is thousands of lines and the certificate checker a page, so the trusted part shrinks by that much, as in Rocq's `lia`. Rejected: trusting the whole procedure.

**Parts are a second sort, linear arithmetic over the rationals.** A part is a rational (2.10), and a token held inside a shared value has the product of two parts. Over the rationals the procedure is complete with no rounding, so a certificate there has no rounding step, and one that rounds a rational is refused. A product of two parts that are not literals is one unknown, as a product of two integers is outside the fragment. The cost is a second sort in the trusted checker of certificates, and it is taken.

**The problem and its certificate are stated to the letter, and each sentence reads one way.** The second checker is written from the reference and not from the first (8). Where the text reads two ways, the two accept different certificates. So the text says what a term is as it is written, what sort a fact with no unknown has, what a step and an end may read, and where the depth starts. A certificate that names a fact it does not read is refused even where it multiplies it by zero: what a step may read is then one rule, with no case on the multiplier.

**That a part is above zero is a fact of the problem, with a number.** An unknown of the integer sort carries `x >= 0`, since every such unknown is a natural number. An unknown of the rational sort carries nothing: a product of two parts and a difference of two parts are rationals too, and a derived fact may be of either sign. So the bound is stated for each `Part` atom and each product, as any fact is.

**A fact over parts is multiplied by the least common multiple of its denominators, and by nothing else.** The terms of a problem then have whole coefficients in both sorts, and two readers of one fact state the same term.

**`Int` is read as `Nat` is.** A signed word has a value below zero, so its specification is an integer with no "at least zero". `pow2(w)` is a closed number, so the bound of every width is a literal to the procedure.

**`Int` does not change the problem: every unknown of the integer sort is still a natural number.** The checker of certificates is the trusted part, and it reads `x >= 0` of an unknown by its number alone. With `Int` read into the same unknowns it gains no rule, and a certificate over `Int` is checked by what checks one over `Nat`. Rejected: a sign on each unknown in the problem. It is one more thing a problem states and a second checker must agree on, one more way for a problem to be refused, and a case in every step that names the `x >= 0` of an unknown. It buys nothing the reading does not give.

**A free `Int` is the difference of two unknowns, and `int(x)` of a signed type is one unknown above its lowest value.** `u - v` with both at least zero is every integer and says no more, so the reading is exact. It costs a second unknown, and only where nothing is known of the term. `int(x)` of a signed type has a lowest value, so one unknown is enough: `u = int(x) + 2^(w - 1)`. Its `u >= 0` is `int_bound_low` at no cost, and `int_bound_high` is one fact of the same shape as the bound of `nat(x)`. Rejected: two unknowns for `int(x)` and two facts for its range, which is one unknown and one fact more for every signed word in scope.

**`div` and `rem` by a literal share one quotient.** `a = k*q + r` with `r` from `0` to `k - 1` is what both mean, so one unknown `q` and two facts say all of it, and `rem` is the term `a - k*q` with no unknown of its own. A goal that names both, as the check of a division does, then holds by adding facts. Rejected: an unknown for each, with an equation between them, which is the same content in more unknowns. By zero, `div` is `0` and `rem` is `a`, as the functions are defined, and no quotient is made.

**`int_floor` has plain facts and `int_div` has guarded ones.** Rounding down is one pair of inequalities whatever the sign of `x`. Rounding towards zero is that pair at or above zero and the mirrored pair below, so each is under a guard, as the two cases of a `sub` are. The quotient is taken by the distance of the literal from zero, so `k` and `-k` share it: the quotient changes sign and the remainder does not. `int_floor(x, 0)` and `int_mod(x, 0)` are atoms: `int_floor` of a number below zero by `0` is `-1`, which no quotient gives, and a rule for a case no program writes is not worth its text.

**A division by zero reads nothing, and a product by zero reads its other argument.** `div(a, 0)` and `int_div(x, 0)` are `0` by a case of their own, since no quotient can be made, so `a` and `x` give no unknown and no fact. Rejected: reading the argument and multiplying its term by zero, which makes unknowns that no term names for a case that is already apart. `mul` and `int_mul` by a literal are one rule for every literal, and a case on zero would be a second one: the unknowns that no term names are numbered there, and cost nothing.

**A term is read by its head as written, and computed only when no rule fits.** The orders of `Int` and several of the functions read here have a body in the prelude. Rejected: computing first, which turns `IntLt(x, y)` into a `match` that is stuck on an unknown, and leaves nothing to read. A call on closed numbers is the one case read as what it computes to, because there the computation ends in a number.

**Two terms are the same unknown when they convert.** Rejected: sameness of the written text. Two spellings of one value would be two unknowns, and a goal that holds would get a counterexample that gives the one value two numbers.

**`int(x)` of an unsigned type is the unknown of `nat(x)` at any width.** It is at least zero whatever the width, so one unknown is exact, and only the bound needs a closed width. Rejected: an atom of two unknowns where the width is open, which forgets that it is at least zero.

**The parameters of a hole of function type are read off the goal, and the `decided` term does not hold them.** The hypotheses a `decided` term holds are terms under the names in scope at the hole, and a parameter is under those and the parameters before it. Rejected: storing them with the others, which puts terms under two different scopes in one list, and says twice what the goal already says.

**The bound of `nat(x)` and of `int(x)` is stated only at a closed width.** The bound is a literal to the procedure, and `pow2(bits(width))` at an open `width` is not one. An atom with no bound says less, which can lose a proof and cannot make one.

**`nat_op` and `int_op` at a closed `op` are read as the function they name.** The operators state what they owe and give through them (2.11), and their `op` is written at each use. Read as atoms they would hide every sum and difference the operators leave behind.

**The order of the unknowns and of the facts is part of the rule.** A certificate names a fact and an unknown by its number, so two readers that number them apart do not accept the same certificate. So the text says when a quotient is made, in which order its facts are stated, and where the bounds go.

**A hypothesis from one order to one fact form is a guarded fact.** `apart_ranges` gives "where the second range starts before the first ends, it ends at or before its start", and a library states the same shape for any bound that holds under a condition. The problem already has guarded facts, for a truncated `sub`, and a certificate already uses one by `Use` with its guard in hand. So such a hypothesis is one more of them, and nothing is added to the steps. The terms of an `Eq` are in the order every `Eq` is read, `c - d` then `d - c`, so one rule says it. Rejected: several premises, or a result that is a conjunction, which need a case split 3.1 does not make; a guard over parts, since a guarded fact names no rational unknown; reading every function type to a goal form, which would read each lemma the program passes around as a fact of every problem. A result that mentions the proof it is given is not read: its atoms would be numbers of a proof nobody holds.

**A decided proof is written `_`.** `_` already means "the checker finds it", operators ask for these proofs with no word, and one spelling covers a later procedure for `List`. Rejected: a keyword `arith`.

**A fact matched by `_`, or left out, stays a hypothesis.** Operators already leave facts with no name. Rejected: dropping it, a trap, since `.Yes(_)` is what one writes for "I will not use this", and the arithmetic needs the fact; dropping it as a knob on the cost, when the knob is a lemma.

**The index equation and the `Eq` of a branch are hypotheses.** 3.1 is what refutes an impossible branch.

**`nat_inj` and `int_inj` are assumed, and `Not(Eq(a, b))` is read as numbers.** Each is true of the machine and cannot be proved, since `Integer`, `nat` and `int` are declared. Without them the `.No` branch of `==` tells the arithmetic nothing: `nat_inj` says it of an unsigned type and `int_inj` of a signed one. Each reading is a hypothesis the checker makes, with its proof, so the problem is built from propositions alone and an `Eq` between two words merges no unknowns. `int_nat` is assumed the same way: it is what `int` means on an unsigned type.

**An `Eq` between an integer and a literal is read as numbers.** The closure of 3.2 gives arithmetic the pairs of atoms that the equations of the scope make equal, and a literal is no atom. So the `.Yes` branch of `x == 5` told the arithmetic nothing, where its `.No` branch said `nat(x)` is not 5: `drop` of `arc.lus` tests `old == 1` and could not show that the count it left is zero. The fact is `cong` of the hypothesis, so it rests on nothing assumed. Once `nat(x)` is in the problem, the closure ties it to the atoms that the other equations make equal to `x`. Rejected: stating `Eq(nat(a), nat(b))` for every `Eq` between two integers in scope, which puts two atoms in every problem for each such equation whether the goal reads them or not; and asking the program to match the proof on `.Refl`, which rewrites a variable only.

**A `decided` term is equal to any other with the same goal.** Otherwise two reads of one index differ by which certificate was found, and nothing tells two proofs of a fact about numbers apart. It is not `Prop`: a proof written by hand is still compared as a term. The goals are what is compared, and not the place each was decided at: a hole is decided under the names in scope where it stands, and two holes one line apart stand under different names, so comparing what each term is applied to would tell apart two proofs of one fact. The term is closed over the names it reads (3), and that changes nothing here: two terms closed over different names are still compared by their goals at what each is applied to.

**The cost of `sub` is stated, and the language sets no limit on it.** Each truncated `sub` is a case split, and a limit on splits would be a third outcome beside the proof and the counterexample. Lazy splits and setting aside unrelated hypotheses keep the goals small, and the repair of a slow one is visible: fewer hypotheses in scope, or a lemma. The compiler has a budget of work, and a hole past it is LUS9003: a limit of the compiler, which says nothing about the program and is no outcome of the procedure.

**`Full` is a goal form.** A read asks it with no word, as an operator asks that its result fits. It is decided by the steps of the contents, so what makes a cell readable is the same term the core checks.

**A step of the content of an array carries the fact it decided.** `nth` takes the proof that the index is in range. `take` and `drop` have steps too, because a cut by range and `resize_array` state contents with them.

**`length(take(n, c))` is `n` when `n` is at most the length of `c`.** Rejected: `Lt`, which refuses the cut of a full block at `len` in `grow`.

**The decided term holds the problem its certificate was found for, and whoever checks it compares.** A certificate names unknowns by number, and the numbers come from the order a reading meets the atoms. Two readers written apart reproduce that order only while they agree on every term: which name is a number, which call computes, which atoms convert. Without the problem in the term, a difference showed as "the evidence does not prove its goal", far from its cause, or did not show at all while the certificate named only the unknowns the two agreed on: a build case passed with 14 unknowns on one side and 18 on the other. With it, the difference is refused where it is, with the first statement that differs and what it was read from. Soundness does not move: the certificate runs on the reading of the one who checks, and the stated problem is only compared, so a wrong one refuses a good proof and never accepts a bad one. Rejected: the counts alone, which miss a reading that makes the same number of unknowns for other terms; a digest of the problem, which says that two readings differ and not where; the atom of each unknown as a term, compared by conversion, which is the same check through a larger term and makes the size of every decided term grow with its scope again; running the certificate on the stated problem, which would rest the proof on what the checker says.

### 3.2 Decided equality

**Two ranges are compared at one count.** The count of an `at_offset` is in the type of the address, so an equation between two ranges whose counts differ as terms is not a statement, and a cast along the counts has no family: the content of the range owes its length for a count that is a variable there. So the count is the same by computation, and `Rest` of `vec.lus` writes the count of its second range as the cut leaves it. Rejected: deciding the two counts by 3.1, which the text said once and no term could state.

**Congruence goes through a field whose type does not depend on its value.** A lemma states its equation of the call it is about, `with_address(with_address(at, a).to, b).to`, and the program holds the names its patterns bound, `tagged` and `back`. With a field of a stuck value as one opaque leaf, nothing connected the two, and `tagged.lus` had the equation it needed in scope and no access. A field is a function of the value, so `cong` proves the step and nothing is trusted. Rejected: asking the program to restate each lemma over the names of its patterns; congruence at a field whose type depends on the value, which `cong` does not prove.

**Equalities are decided by congruence closure and emit a term.** Chains of `trans`, `sym` and `cong` are the longest proofs of `vec.lus` without it, and language models do worst where every step is an explicit proof term: on the same tasks, 27% in Lean, 44% in Verus and 82% in Dafny (Bursuc et al., 2025). Verus has a solver and sits in the middle, so automation is not the whole story, but the routine steps are where it helps. The closure is decidable, complete for ground equations, and checked by the core. Rejected: a normalizer with `List` rules, a rule set to choose, to keep confluent, and that can be wrong.

**Congruence only at positions that nothing depends on.** Elsewhere `cong` needs an equality between values of two types: a second equality, its lemmas and uniqueness of identity proofs in the core, the price Lean pays. A lemma per function covers it, `nth_same`.

**A goal under `contents` against a list of full cells is the goal between the two lists of values.** An access a proof speaks of holds `contents(items)`, and the access it is compared with holds the cells written out, since its list was known and computed. With `Eq(items, [1, 2, 3, 4])` in scope the closure had both sides and no step between them: it does not compute, so `contents([1, 2, 3, 4])` is no term of it. `contents` is injective and unification already reads the pair this way (2.3), so the goal is read the same way and `cong` proves it. Rejected: a closure that computes a call again when an argument is merged with a constructor, which is a normalizer with a rule set; asking the program for a lemma that the computation already is.

**A constant is apart from every cell of static memory.** A constant is in read-only static data and a cell is written, so no address is inside both. `main` holds the access to every cell, and without the rule each read of a table there would stop at not knowing. Two constants stay neither the same nor apart: equal values may share an address (2.15). A declared value is not told apart from a cell: only the linker knows where it is. Rejected: a fact the program passes, for what the two forms of the addresses already say.

**No congruence under a call that is no term.** Two calls of `alloc` with equal arguments give two addresses (1.3), and a closure that equated them would hold two whole accesses of one address.

**One normalization step for the content of an array, the exception to "no rule about `List`".** It is McCarthy's read-over-write, which every verifier decides by a case on `i = j`; without it every store needs one lemma per earlier store. The lists are the checker's own, the step asks 3.1 as the closure already does, and each step is a lemma of the prelude, so only the length of an array is trusted. The step decides whether a cell may be read and leaves its value stuck on an undecided index, so a swap needs no `match i == j`. Each undecided split doubles the work, so more than eight in one content is LUS9006: a limit of the compiler that says nothing about the program, that a lemma or a test repairs, and that is not a third outcome of 3.1.

**"The same address" is proved, and so is "apart".** Guessing apart lets a holder of a part see a write. Guessing the same refuses a swap that the arithmetic proves safe. So where no candidate is proved at the address asked, one that is neither is an error with the counterexample. Rejected: comparing addresses by conversion only, with a fact used by taking it apart by hand; it is why the checker decides such a goal where the statement stands (4.6).

**A `bitwise` is not computed where an equality is decided.** Its body counts down the width and names both arguments at each step, so what it unfolds to has `pow2` of the width nodes when the arguments are no literals: `seen ^ seen` with `seen` read from frozen bytes did not end. 3.1 keeps the call as one atom for the same reason, and the two readings now name the same term. Rejected: a limit on the unfolding, which gives an answer that depends on the size of the arguments.

**Constructors are injective and disjoint in the closure.** Every `type` has both properties, by `cong` at the function that takes a field out and by the `match` with no branch, so each program that needed one wrote the same lemma or the same `match` again. They are facts about the data and need no search: the closure stays deterministic, and what it adds is a term the core checks. A function is not injective, so only a constructor is read this way, and only at a `type` with no index, where the field has one type on both sides and `cong` states the step. A contradiction decides goals and does not close a branch: a branch is a value, and a body left empty because some hypotheses clash would hide which ones from the reader, where `match h { }` names them. The equation of a field is a fact of the scope with its proof, and not a step only the checker takes: the kernel reads the problem of 3.1 from the hypotheses a decided term holds, so a fact it does not hold would be a problem it does not read. That is why a parameter of a goal is left as it stands, and why `Int`, whose constructors 3.1 already reads as numbers, is not read twice. Rejected: an empty branch body under a contradiction; injectivity of a declared function marked as such, which is a new trusted statement at each mark; reading the equation of two constructors as a refinement of the scope, as `.Refl = h;` does, which changes what converts and belongs to the `match` (2.6).

**The closure reads a hypothesis that two values differ.** `apart` gives `Not(Eq(p, q))` between two addresses, and what a program needs is most often about a third name: `Not(Eq(p, r))` with `Eq(r, q)` in scope. `Not(P)` is a function type to `Empty`, so the goal is decided under its parameter, as any goal of a function type is, and the closure only has to make the two sides of the hypothesis equal. The proof is the hypothesis applied to the chain, so the kernel checks it with nothing new. Such a hypothesis whose sides are equal is a contradiction, and it is found in the closure an equality goal already builds, at no cost. Rejected: a lemma for each such step, which is what the note of LUS3002 asked of the program; reading the contradiction for a goal of 3.1 as well, which builds a closure for every goal of arithmetic that fails beside such a hypothesis, and took `vec.lus` from 5 s to 15 s for one `apart` in scope. The program states `Empty` there and 3.2 decides it.

**The search reads a pair only where its question would stop it.** A request compares the address it asks with each candidate, and most comparisons are with a candidate that another one outranks: the token proved at the address answers. A pair stated at each of them is the quadratic cost again, in front of every call that returns two accesses. So the pair is read where LUS4008 would be the answer.

### 3.3 No size

**Whether a `type` needs a tag is decided by unifying the results of its constructors.** That constructors must not unify is what tells `Dec`, which needs its tag, from a proof with two shapes. The class of a `type` used once rests on it (1.3).

**`NoSize` is a judgment the checker decides, and a sort says it of a type variable.** A hole puts the error where the fact is demanded, and adds no construct. A generic declaration cannot name the one type its content has, so it says `P: tracked Type`, with no proof to pass (1.3).

**Class and size are two things.** The class says whether a value is in the program and whether it is counted, and the size is layout: a `1 type` with no field is in the program and has no size; `u64` is `*` and has one. `Unit` is a `0 type`: it is the branch of a content that holds nothing, and a content has no bytes (1.2).

**`Self` is the former at the same type parameters.** Rejected: any application of the former, which makes `Box(Box(u64))` sizeless, though the inner `u64` is in the program. Value parameters and indices are left free: a size cannot depend on an erased value, and comparing them makes the walk over a type with indices never end.

**`Unaligned(T)` has the size of `T`.** It is the layout of `T` at alignment 1 (5), so it has none exactly when `T` has none. Read as any declared type outside the table, it had no size, and a binder of it held nothing in the program.

### 3.4 Equal types

**A mismatch between equal types is closed by the checker.** Only where there was an error, by decided procedures, on erased arguments: nothing that runs is affected, and failure is the old error plus the equation. It removes the casts whose target type is already written.

**An inserted cast goes one position at a time, and stops where a family is not a type.** Choosing which occurrences to abstract is higher-order and has no best answer. One position at a time has one answer.

**`Ref` and `Array` are injective.** Unification takes them apart like any former (2.10).

**A cast goes inside a `Type` argument only through a former that is taken apart.** The length of an array stands under `Ref` and `Array`: `Ref(Array(T, m))` against `Ref(Array(T, n))` differs in one argument of `Ref`, a `Type`, and the equation that is owed is the one between `m` and `n`. Two types of an injective former are equal only at equal arguments, so reading the pair argument by argument loses nothing, and the family is the outer formers around the inner one. Rejected: any `Type` argument, since two types that are no one former have no equation the decided procedures read; a declared former that is not injective, where the arguments may differ and the types be the same.

### 3.5 `Valid`

**`Valid` is a judgment on a type, decided as `NoSize` is.** Whether bytes are a value depends on the layout of the type and on nothing the program proves, so the checker reads it off the type, and the error is where the bytes are turned into a value.

**No number is `Valid` at a `Ref`, and the bytes of an address are `Valid` at an integer.** From an address to a number through bytes gives the number and exposes nothing. The other way a number says nothing of the allocation: `with_address` or `from_exposed` is used (2.10).

**Below part 1 bytes become a cell only where they are the bytes of the value they make.** `as_value` gives the content `from_bytes(valid)`, and the bytes of that cell are `to_bytes` of it, which need not be the bytes it came from. At part 1 nobody else holds them. Below it, another holder keeps them, and `agree` makes the two contents one. Take a cell of a `Ref` read by two holders: one takes the pieces of the address as a `u64`, which is `Valid` and exposes nothing, and its bytes are then numbers. `agree` gives `to_bytes(r) = to_bytes(x)`, and a fresh cell that `x` is written to reads back as `r`: an address made from a number, with no `Exposed`. Full bytes of padding read as a record and given back as `.Uninit` make the same false equation. So `as_value` owes `Kept(T, bytes, part)`: at part 1 nothing, and below it that `to_bytes(from_bytes(bytes))` is `bytes`, read off the type and the bytes as `Valid` is. The checker writes the premise of the move, and a call written by hand owes it too. Rejected: part 1 for every `as_value`, which forbids a shared read-only view of bytes as a value, as of a `u64` read by two threads; keeping the move and dropping `agree` below part 1, which breaks every program that reads one cell from two holders; an equation as the premise, which no hole decides and every program would prove by hand.

**The length of the bytes is a goal of 3.1.** `Valid` is of `size(T)` bytes, and a hole written by hand has no move to give the length by its type. One goal says it for both, with the hypotheses in scope. Rejected: fullness alone for a list of open length, which calls nine bytes a `u64`.

**A length that fails is LUS3005, with what LUS3001 shows.** The hole that failed is a hole of `Valid`, and the code says which rule to read. The counterexample is the useful part, so it is shown as 3.1 shows it, as LUS3006 shows the bound that is not below a level. Rejected: LUS3001 alone, which names a goal the program did not write.

**The bytes before a stretch of open length keep their place.** Their offsets are numbers, so an address or padding among them is read as it is in a written list. Past the stretch no offset is known, and only fullness is left to ask. Rejected: reading the whole list with no place once one count is open, which refuses a header written out before a payload.

**An address in a field keeps its pieces.** `to_bytes` of a record that holds an address gives the pieces of that address at the field, so the bytes read back at the same record type, or at a `Ref`, are that address with what it may reach. Rejected: full bytes with no origin, which make a copy of a record through its bytes lose every address in it.

**The pieces of a `Ref(U)` are a `Ref(T)` where a cell of `T` there ends below `2^64`.** A `Ref(T)` reads nothing alone, and it still says one thing of its number: the cell ends below `2^64`, so no address computed inside it is null (2.10). The pieces of a `Ref(U)` say it of a cell of `U` only. `with_address` gives a `Ref(Byte)` at `2^64 - 8`, where one byte ends below `2^64`. Stored in a cell and read through its bytes as a `Ref(P)`, with `P` a record of two `u64`, it has a second field at the number zero, and `.Some` of that address is the word of `.None`: a `match` runs the branch the checker refuted. So the bound is owed where the type changes: nothing where `T` is `U` or is no larger, which is every copy of a record through its bytes and every read of a cell as a smaller one, and a goal of 3.1 elsewhere, which `placed` of an access at the address proves. Rejected: any `T`, the rule before, which is the counterexample; `T` equal to `U` only, which refuses a buffer of bytes read as the header it holds, where the access gives the bound; the bound as a premise of `from_bytes` and of `as_value`, which states once for the call what is owed once for each `Ref` in the type; dropping the bound of a `Ref` and asking it of `index`, `slice` and a field step, which puts a proof at every address computed and takes the word of `.None` from `Option(Ref(T))` unless each also proves the result is not zero.

**The bytes of an array are those of its cells, and a cell that is not written is not known to be full.** An `Array(U, n)` in an erased position is the list of the contents of its cells (2.10), and a function that takes `cells: 0 Array(u8, 4)` beside an access is called with `[.Uninit; 4]`. Read as four full bytes because its type is an array of integers, `to_bytes(cells)` was `Valid` at `u32`: an integer made from bytes nothing defined. The type of a value says how many bytes it has and where; whether a cell is full is in the list. An array that runs has every cell full, and the rule does not ask where the value stands: the term does not say, and one rule for both is refused only where a fact was missing. Rejected: full bytes for every array value, which is the counterexample; refusing the bytes of every array, which loses `contents(l)` and a list written out; a rule at the own type too, which refuses the way from a buffer that is partly written to its bytes and back, where `from_bytes` only gives back the list it was given.

**An address in a field that no term names is read at no larger type.** The goal of the bound names the address, and `to_bytes(item)` of a record that is a variable names only the record. The comparison of the two sizes needs no term and still reads it, so a record read with a `Ref(u8)` where it had a `Ref(u64)` stands, and at its own type the bytes of a value are `Valid` whole. Rejected: a projection written by the checker to name the field, which a nested record, an array and an `Unaligned` each need a form for, for a read that a field step and a fact already do.

**`Plain` is `Valid` at every list of numbers, and a definition.** A register read at any `T` gives a null `Ref` at `T = Ref(U)`, and a tag of no constructor at a type with a tag: the hardware gives any bits. What the read owes is that every list of `size(T)` numbers is a value of `T`, and 3.5 already reads a type against bytes whose numbers are not known. So the premise is that statement, written with `Valid` under two binders, and the hole of `Valid` decides it with no rule added: the checker and the kernel have one judgment on bytes, not two that must agree. Rejected: a new judgment `Plain` with its own walk over the type, which states the layout rules a second time in each checker; `T: * Type` restricted by a sort, which no sort says; a fact on the result, `Valid` of the bytes read, which lets the read give a `Ref` and asks the proof after the value exists.

**An erased or a tracked field fails the hole.** It has no bytes, so no list of bytes is a value of a type that needs one. Rejected: skipping the field, which builds a token or a proof from bytes.

**The tag is read from closed numbers.** A `match` jumps on the tag, so bytes that are a value of a tagged type name one constructor, and the checker must know which to read the fields. Full bytes of unknown numbers may be a number no constructor has. Rejected: a hypothesis `Lt(n, k)` on the number of the tag, which would choose the layout of the fields by a case split over every constructor; it can be added as a reading of the same rule and no program asks it.

**What a smaller constructor leaves is free.** Nothing reads those bytes: a `match` reads the fields of the constructor the tag names. So `.Uninit` there is a value, as padding is.

**A constructor with an erased or a tracked field is chosen by no bytes, and the others still are.** Bytes that name it would build its proof or its token. Bytes that name another constructor build none, so `Maybe(P)` read from a tag is `.No` and never `.Yes`. For the same reason `to_bytes(value)` at the type of `value` is read by its tag where the type has such a constructor: the value has to compute to another one. Rejected: failing the whole type, as a type with one constructor fails, which refuses an `Option` of a token read as `.None`; and accepting `to_bytes(value)` at its own type whatever `value` is, which is sound, and is refused today for a type with one constructor, so the two would differ.

**The tag is read lowest byte first.** Every target the compiler has is little-endian, and the checker has no target of its own. A big-endian target is a change of this rule and of the checker with it. Rejected: leaving the order open in the checker, which then reads no tag.

**An erased or a tracked field of a value has no bytes.** `to_bytes(value)` is the bytes of the layout, and the layout has no place for the field. So a record that carries a proof is written out, or read as integers, as the record without it. At its own type the bytes are still refused: reading them back would build the proof. Rejected: no rule reads the bytes of such a value, which keeps a record with a ghost field from being copied out as bytes.

**The word of a one-word type that is not known is full.** It is an address or zero, and both are full bytes, so it reads as a `u64`. It is not known to be an address, so it does not read as a `Ref`. Rejected: no rule reads it, as for a type with a tag, where the constructor chooses which bytes are `.Uninit`; here no byte ever is.

### 3.6 Depth

**The level of an invariant is above the depth of its content, and the checker computes the depth.** Levels keep a content from opening the invariant that holds it. PulseCore has a scheme by levels, mechanized. Verus avoids the paradox by having no closure in erased code. A `Trade` is one, so it counts in the depth. Without the premise on depth the rules prove `False`: the model has that proof, so the premise is needed and not only enough. Rejected: a level written by hand, with the rule of one more for each nesting.

**`depth` is a declared function of the prelude.** A signature names it: `create` owes `Lt(depth(P), level)`, and `trade.make` owes `Lt(depth(Kept), .Succ(bound))`. It gives a `Nat`, and on a type variable it is an atom of 3.1, so a generic declaration takes the fact as a parameter.

**A `match` reaches what each of its branches reaches.** What a state of an atomic cell guards is a `match` on the state (4.10). The depth is the largest bound that a type reaches, so it is taken over every branch, and over the body of a definition that does not reduce.

**A `type` that holds itself is read again at every other parameter.** `Self` at the same parameters is the type that is being read, so it adds no bound. At other parameters it is another type: `Far(t, 3)` that holds a `Far(t, 9)` holds a `Mask(t, 9)`, and a level of 4 would let that mask open the invariant that holds it. A reach that never comes back to parameters it met has no largest bound, so it is a limit and no verdict. A bound that a field gives is a different number in every value, and the level is one number. Rejected: any application of the former inside itself reaches nothing, which lets that mask in, since a bound stands in a parameter; and a fixpoint over the parameters, which needs an order on them that the checker does not have.

**The fact of an invariant reaches no `Mask`, whatever its level.** The depth is the largest bound of a `Mask` that a type reaches, and a fact takes no mask. So an invariant may hold the fact of an invariant of any level, its own included (4.8).

### 3.7 `Splits`

**`Splits` is a judgment on a type, decided as `NoSize` is.** Whether a content holds a token with no part depends on its type and on nothing the program proves. A generic declaration cannot look at its `T`, so it takes the fact as a parameter, as it takes the depth (3.6). The reason of the rule is in 2.10.

**For `Splits`, `Self` is the former at all the same parameters, the value parameters too.** What a type holds may depend on a value parameter: a field whose type is a `match` on one holds a token at one value and none at another (4.10). So only the former at the very same parameters is taken to split while it is looked at, and any other application is read by the rules. For `NoSize` the value parameters are left free (3.3): a size cannot depend on an erased value.

### 3.8 `Objective`

**`Objective` is a judgment on a type, decided as the depth is.** Whether a token depends on what a thread has seen is read off its type: an access does, and a token of ghost state does not. The model has the same check on the syntax of a content, and proves it sound: a content that passes it is a content of an `.Atomic` invariant. A generic declaration cannot look at its `P`, so it takes the fact as a parameter, as it takes the depth (3.6). The reason of the rule is in 4.8.

**A type of class `*` is objective, and a type of class `1` is objective by its fields.** A copyable type holds no token. A `1 type` may hold one: a `Vec` holds the `Access` to its buffer, and an access is not objective. Read as objective, a `Vec` put in a content that any thread opens would be read by a thread that has not seen the writes to its buffer. A `Thread(R)` is objective by the list: `join` is where its result becomes the joiner's (4.2). On `T: 1 Type` nothing is known of the fields, so the fact is a parameter.

**A hole of `Objective(P)` reads the facts `Objective` in scope for what it does not decide.** The judgment looks at a type, and a type variable or an application of a field, `algebra.Valid(value)`, has nothing to look at. A generic declaration was given the fact as a parameter, or holds it in a field, as a `Law` holds `plain`: that fact is what the hole asks.

**A `Prophecy` is objective.** It says what the steps to come resolve a name with, and that list is of the run, not of what one thread has seen: the model proves it (`prophecy_objective`). So a `Prophecy` goes into the content of an invariant that any thread opens as it is, which is where the thread that resolves it finds it. Read as not objective it went under a stamp, and a thread that had not seen the view of the stamp could not resolve it: a helper that completes the operation of another thread is that case. It is still held once: it has no part, and `Splits` refuses a split of an access that holds one (3.7).

**`At(Q, v)` is objective whatever `Q` is.** It is `Q` cut from its thread: it names the view at which `Q` holds, so it says the same to every thread. It is how what is not objective goes into the content of an invariant, as `Frozen` cuts an access from its thread in the model.

**A `Stake` and an `Alloc` are objective, and an `Access`, a `Frozen`, an `In`, a `Seen` and a `Turn` are not.** A `Stake` is ghost state and an `Alloc` is the token of a block: neither says what a cell holds. The others say what their thread has seen: the content that an access names is the one its thread read.

**What the model does not name is not objective when it is a token, and objective when it is of class `0`.** A token of the library that is not on the list of the model goes into a content under a stamp, which asks more and accepts nothing false. A `Pending`, a `Released`, an `Acquires` and a `Releases` are of one thread, so they are not objective. A declared type of class `0` is specification data, as a `Write` and a `Part` are, or a fact that names all it speaks of.

## 4. Resources

### 4.1 Private constructors

**A private constructor is what keeps a resource one.** `Fd = 1 type { Fd(raw: u64) }` with a public constructor is made from any `u64`. A `tracked type` with a public constructor is a token that anyone makes.

**A `*` mark on a type with a field used once is an error at the declaration.** So a resource field cannot be made copyable by mistake. At a construction site the error is far from its cause.

### 4.2 The tokens of the library

**`Host` is a token, taken and given back.** One rule for every token: a parameter is taken, and the result gives it back (2.5). An effect takes the `Host` that the effect before it gave, so the order of effects is in the types. It marks what touches the world: a declared function that takes no token is a function of its arguments (1.3).

**The name `Host`.** It is the word of WebAssembly and bare metal for what gives a program memory, I/O, time and the way out. Rejected: `World`, Clean's and GHC's `State# RealWorld`, which reads as a game, and "a heap opened from the world" explains nothing; `Io`, after Zig, one branch, so that `open_heap(io)` is memory from I/O, or memory is a second root in a `main` that grows with every right it is given; `Os`, false on a target with no system; `Env`, the environment variables; `System` and `Process`, which read worse in a call.

**One root, and branches.** Memory comes from the environment as I/O does: `mmap`, or a region on bare metal. A branch says less than "I do anything": `vec.lus` takes an allocator's state and never the `Host`, so a data structure is pure to all reasoning but that about memory. Whether a signature names a console or a clock is the same choice, made per token. Zig's one `Io` and Austral's `FileSystem` and `Network` from a root are both this shape.

**`Heap` is the state of the `malloc` allocator.** A data-structure library depends on it and not on effects. Another allocator's state comes from what it is built on.

**The right to free is a token apart from the access, and it has a part.** An access says what a cell holds, and an `Alloc` who gave it: the cell of a local and a cell of static memory have the first and not the second. An `Alloc` has a part, as an access has, so a value that holds one is cut below 1 (2.10), and only the whole one frees.

**Nothing drops a value used once, so nothing leaks without a word.** A leak on purpose is `memory.leak`, by name. The other ways around are visible in the source: an `unbounded` loop, and `abort`.

**`resize_array` gives the access and the `Alloc` back when it cannot.** When `realloc` fails the block stays where it was, and the caller decides. Rejected: an address alone on failure, which loses what the block holds.

**The allocator's identity is in the `Alloc`.** "Freed with the wrong allocator" is a request that nothing answers, across the FFI too. Rust's `Box<T, A>` checks it; Zig, which passes the allocator at runtime, does not. The cost is an erased index on the `Alloc`, and the default `heap` keeps `Alloc(at)` short.

**C's memory is an identity, not an allocator.** An `alloc` for `libc` would always say `.None`. Rejected: `libc` as an instance of `Allocator`.

**`alloca` is a local with an address whose length runs.** A local `Array(T, n)` needs `n` known, because the frame does; `alloca` is C99's variable-length array. Its cell ends with its block, as the cell of a local does, so it has an access and no `Alloc`. Rust has no stable `alloca` and Linux removed every VLA, for stack overflow without warning; no stack bound is promised here outside recursion. The frame never grows in a loop. Rejected: the stack as an `Allocator`, which would lie about `free` and `.None`.

**`close_checker_heap` gives `const Unit`.** A function the checker runs is told by its `const` result (2.15), and this one has nothing to give. `const` on a term of class `0` is an error because it says nothing, and at the head of a result it says something: who runs the function. Rejected: the `Heap` as a key, `heap: const Heap`, since a key is never a token (2.15) and the function would not be one the checker runs by the rule that defines them.

**The access to a cell of static memory, the `Device` of a declared value and the `RootMask` of the first thread are in scope in `main`.** No declared or top-level value is used once (2.2), so a token of the program starts where the program does. A `Device` has the design of a cell of static memory: the name is an address, a value, and the right to use it is a token. The type of that `RootMask` names its thread, and nobody builds a `ThreadId`, so the first thread is a declared one, `invariant.first`.

**A `Device` is a token.** A volatile read is no function of its arguments, so it takes a token (1.3). A value read has no fact, since the hardware changes the cell. It is cut by field, by range and by part as an access is, so a block of registers is one record.

**`main` may leave the accesses of static cells, the `Device`s and its `RootMask`.** Nothing ends static memory or a register, so nothing takes their tokens back. The `RootMask` is in scope with no name, as they are, and it ends with the thread: `main` has the one type of LUS6005, which names no mask. A piece of such an access is left the same way: a program that cut a static record by field or an array by range owes no mend before it ends, since the mend would run only to satisfy the count.

**Two cells of static memory are apart with no token asked.** The linker gives each definition its own bytes, so the fact holds of the two names whoever holds their accesses. `apart` asks two whole accesses, which a function that holds one of them cannot show, and it would then stop at LUS4008 on a search the program can never help. Rejected: a lemma the program calls with the two names, which every function that reads two static cells would write.

**A thread gets a `Host` of its own.** Its function runs after the call returned. What a thread may do is what `main` may. Between two `Host`s there is no order until a `join`, a mutex or a channel gives one; Iris's `spawn` and `join` are this. Rejected: a smaller type for what a thread may do, a list of what it may not, which nobody has.

**No variable of a thread.** What a thread owns goes in the state it is spawned with, and nothing needs more.

**The result type of `spawn` is a family over the state.** Otherwise an access that comes back does not speak of the address that went in.

**The `.Error` of `spawn` gives the state with the fact that it is the state given.** The state comes back by value, as a new value of type `S`. With no equation, an access in it is at an address that the caller cannot relate to its own: the cell it speaks of is some field of `back`, and nothing says that it is the cell that went in. So a program could only stop there. With `same: Eq(back, state)` the access is the one that went, and the program goes on: `halves.lus` sums both halves in `main`.

**A `Thread(R)` is joined: there is no detached thread.** The state goes into the thread by move, tokens included, and the `join` is where what it held comes back.

**A token that is not objective goes to a thread through `spawn`, and comes back through `join`.** The model proves the two as programs over a block of two cells, a flag and a place for the result. The new thread runs the function, stores the result, and stores 1 in the flag at `.Release`: what it gives is published by that write. The rule of the flag makes 0 `.Held` by the new thread and 1 `.Final`, so the load at `.Acquire` in `join` that reads 1 has read the last write, and takes what it published.

**`join` frees the block of the thread, and a handle is joined once.** The new thread and the handle each hold half of the stake of the invariant of the thread and half of the `Seen` of its flag. The thread leaves its halves in what its last write publishes. So `join` holds both whole: it cancels the invariant, turns the flag back into a cell that is not atomic, and frees the two cells. The handle holds a token with one holder and the whole right to free the block, and the model refutes two handles of one thread. In the model `spawn` never refuses, since its machine always forks and always allocates, and the result is one word.

### 4.3 Copyable data

**A value is copyable when its type is `*`.** `T: * Type` says it once. Rejected: `Copy(T)` passed by hand (1.1).

### 4.4 Returning a token with a result

**A token that comes back is a field of the result.** One rule for every value (2.5). It costs nothing at the call: with a token found, the call writes nothing, and what comes back is in scope with no name (2.7).

**A fact rides next to its value in a tuple with a `0` field.** It erases to the value, and the caller reads the equation where it reads the value. A resource that changes is returned there too: a `pop` returns the rest of the stack.

### 4.5 Lambdas

**A lambda captures erased variables only, and what it needs of the program is explicit state.** So a function value is a code address, always. A capture of a value in the program is a struct that nothing in the text names, with a type of its own that monomorphization copies a callee for, and a rule against building one at every turn of a recursion. State goes in as a record and a function that takes it, as a `fold` would take it, and the call says where it goes. A lambda captures no token, for the same reason. Rejected: captures of the program, and `1 function` for a lambda that holds one; `1` as the default class of a function type.

**A call through a function value that is not known is no term.** Nothing says whether the function behind it is an action (1.3). Rejected: every call through a code address opaque; the rule is exact instead, so a function that is given a known function still reduces in a type.

**No function that runs a lambda "maybe".** In Rust, `cached.unwrap_or_else(move || convert(buffer))` drops the closure on the `Some` path and a destructor frees `buffer`: a conditional call written nowhere. Here the choice is a `match` at the use site.

### 4.6 Tokens

**A token is found by its type, and an access by its address.** The address is already written at the call (2.3). CN started with tokens found by the syntax of the path, found it brittle, and moved to a lookup by address with no backtracking. VeriFast needs a predicate to be precise before it merges fractions: so the address is the input, and the content and the part are outputs. The search only proposes, as the search of 3.1 does, and what it proposes is counted as any use is (0).

**A candidate proved at the address answers, whatever is known of the others.** A token at the address is the right to it. The earlier rule stopped at any candidate that was neither the same nor apart, and so refused a request beside a token that answered it: in `grow` of `vec.lus` two accesses to blocks of a `T` of no known size are in scope, and nothing proves them apart. LUS4008 is for where none is proved the same.

**A request that fixes a content fails as an equality does.** The address chose the candidate, so the token is there, and what differs is what the cell holds. The two contents are what the writer has to see, and LUS3002 shows them.

**A request is answered where its statement stands.** "The same address" is a proof by 3.2 and 3.1 (3.2), and the tokens that one statement leaves are what the request of the next one sees. So such a goal is decided at that point, with the hypotheses in scope there, and not at the end of the definition.

**The requests that one candidate answers go first.** Steel does this: the candidates that are unique first, the ambiguous ones delayed.

**An unknown of a binder that the same call leaves out is open, and any other is one that the statement fixes.** The first is found from the candidate that answers, and the request does not wait for it. The second is fixed by the rest of the statement, so the request waits for its end. A call bound in front of its statement is a statement of its own, so its requests end there.

**Where several facts answer, the search takes the first.** A fact is copied, and each of them says the same, so there is nothing to choose and nothing to name.

**The fields of a local record are candidates only where its constructor is visible.** A path reaches a field only there (2.10), and the search reaches nothing that the program could not write. A tuple is always open.

**A build outside the module of its constructor is LUS4022.** It is the error of a value that holds tokens opened outside its module: the request has one constructor that would answer it, and names the module that sees it.

**A fixed part takes exactly that, and an open part takes all that is held.** A function that only reads asks any part and gives it back, so its caller has after the call what it had before. A function that keeps a part says how much, and the rest stays with the caller, who still reads.

**Cutting, mending, opening and closing are the checker's.** In VeriFast programs written by language models, 46% of the errors are `open` and `close`. Research on what models write did not measure length: their errors are in proofs, in invariants and in what is particular to a verifier. So what is worth doing for the writer is opening, closing and the frame of a loop (2.14), and a shorter signature gains little. Rejected: a cut by range written by hand.

**A token inside a content is taken out only where the constructor is visible.** The module that sees the constructor owes the proof when the value is whole again. So a client cannot write through an address into the buffer of a `Vec`; it asks `lend`, which gives a `Trade` (4.9).

**The search opens a `tracked` value whose type leaves one constructor, and builds one.** Opening and closing are the checker's (above), and a token that a module makes is opened and closed as a content is. Where the indices leave one constructor there is nothing to choose, so the search still never guesses: it is the test of rule 5 of 1.3. Where they leave several, a choice would be a guess, so the program writes the `match`, or the constructor as the argument of the found binder. Writing `chain.lus` showed that a found binder filled by a constructor had no rule. More than eight builds nested is LUS9006, a limit of the compiler as the other splits of a request are.

**An address that is a `match` is answered under each case.** A function that gives back one of two addresses says which in a fact of its result, and the access is found by case. It is what a lifetime on a result says in Rust, with nothing added to the types.

**The first four facts are of a cell that is not empty.** An access to no cell holds at any part, at any address and with any content. The model derived `False` from the facts as they were first stated: from `alloc_array(count = 0)` and a cut at 0, `bounded` gave `PartLe(2, 1)`, and `below_frozen` failed on an empty range the same way. So each of the four takes `Lt(0, size(T))`. 3.1 knows that `size(Array(T, n))` is above zero exactly when `n` and `size(T)` are: without it `Lt(0, size(Array(T, n)))` is an atom at a `T` that is not closed, and none of the four facts is stated of an access to an array of such a `T`.

**Two ranges of one array whose parts sum above 1 do not meet, in a form 3.1 reads.** `apart` is of two cells of one type. For two ranges the fact is a guarded one: where one range starts before the other ends, it ends before the other starts. It is what lets the search prove two pieces of one array apart with the arithmetic it has (3.2).

**`placed` gives that the cell ends below `2^64`, strictly.** It is what the type of the address says (2.10), given as a fact of arithmetic where an access is in scope, since nothing states it of a bare `Ref`. With "at or before `2^64`" an array could end at `2^64`, and the address of its end, which `slice` gives with no access, would be zero. Strict, it is also what `with_address` owes, so a hole proves one from the other.

**The five facts are stated by the checker, by a call.** The call is of an `extern` that takes the tokens and gives them back with the fact. The kernel counts it as any call, so a token that was used gives no fact. A fact is never stated from a binder held at `0`: in Verus (pull request 1516) `is_disjoint` took a permission as `ghost`, which is copyable there, and proved `false`. Rejected: the facts as lemmas that the writer calls.

**A fact is stated right after the binding that brings its token in, once for what it speaks of.** A goal may need the fact of a token in the very statement that brings it in: `f(g(x))`, where `g` gives an access and a proof that `f` asks rests on its alignment. The binding of `g` stands in front of the statement as a statement of its own (2.7), so the call that states the fact stands after it. A fact of `placed` speaks of a type and an address and of nothing else of the access, so the access a write gives back at that address says nothing new, and stating it again would put the same three hypotheses in scope after every write. A branch and a loop body state nothing of a token from around them: the token would leave the branch as another value than it came in, and its facts stand outside already. Rejected: stating the facts in front of the next statement of the block, which leaves a token that arrives inside an expression with no fact where its own statement needs one; stating them on demand, where a goal fails, since a hole is decided at the end of its definition, where the scope is gone; the call as the proof of a hypothesis and nowhere in the code, since a call of a tracked function is no term (rule 6 of 1.3). The result of a call bound in front of a statement is still reached by that statement: its pattern takes the result apart, or a path reads a token of it. A call that states a fact takes the token and gives it back as a new local, so it would take it from under that pattern or path. So the facts are stated there only where the statement reads a field that holds no token, and after the statement otherwise. Rejected: stating them always and following the token through the pattern, which makes the fields a pattern binds differ from the fields of the result it names.

**A hole reads a stated fact where it speaks of what the fact speaks of.** The facts of `placed` and of `bounded` are arithmetic about the number of an address, the size and the alignment of a type, and a part. A goal and a scope that mention none of those share no unknown with such a fact, so it decides nothing there, and a decided hole that held it would hold three hypotheses for each address in scope that its certificate never reads. The rule is by the names a reader sees in the goal and in the scope, read through definitions, so it is the same for the checker and for the reader. An equation between contents, as `agree` gives, is read by every hole: any equality may rest on it. Rejected: every hole reads every fact, which made `vec.lus` ten times slower to check with no goal the better for it; choosing by the unknowns of the problem once it is read, which pays for reading the facts first and tells a reader nothing.

**A fact of two tokens is stated where a problem names both of its tokens.** A problem of 3.1 or 3.2 reads `apart(p, q)` where its goal, or a hypothesis it reads, names `p` and `q`, and `agree` where it names the two contents. The questions the search asks of addresses are such problems, so a request at `r` tied to `q` by a hypothesis reads `apart(p, q)` when it compares `r` with `p`. The pair is stated once, where it is first read, as a call in front of the statement, so the kernel counts it as any call. A reader predicts it from the goal and the hypotheses, as the facts of one token. Rejected: every pair in scope, which is quadratic in the tokens and puts a fact in front of every statement that no hole reads; a pair only where the goal itself names both addresses, which misses a request tied to the second token by a hypothesis; a lemma the program calls, which is what the library would write today and is what the facts the checker states remove.

**`Frozen` is the part that nobody gets back.** It is the discarded fraction of Iris: nobody joins the whole access again, so nobody writes or frees. Reading through one is a split by part, so it asks `Splits` as a split does (2.10). Rejected: `Frozen` built on an invariant.

**A `Frozen` of a record answers a read of a field, and the record is frozen again whole.** The fact is of the whole cell, and a field of a frozen record is as frozen as the record: a table of records in read-only data is read one field at a time, as in C. The access `thaw` gives is cut by the move every access is cut by, and it is mended before it is frozen, so what is in scope after the read is what was there before it, and a `Shell` of a part below 1 is never left for the function to give back. Rejected: a `Frozen` for each field stated beside the shell, which leaves the shell as a token nothing can use; a lemma from `Frozen(at, record)` to `Frozen(at.f, field)`, which no `extern` can state for every record.

**The cut of a `Device` by field leaves no shell, and its mend takes every field at one part.** The shell of an access keeps what a cut would lose: the erased fields of the content, and the fact that the record was whole. A `Device` has no content, so its pieces already say all there is, and a token that carries nothing would only be one more thing to hold and to leave. The mend takes all the fields because the `Device` of the block is the right to each register of it: one short, and the block and a register of it would be held at once. The part is one because a `Device` has one part, and a block whose registers are held at different parts has no part to state. Rejected: a `Shell` at the address of the block, which needs a content to be written; a mend from some of the fields, which is unsound; a cut of a record with no field in the program, whose mend would make a `Device` from nothing as often as it is asked.

**The checker goes between a cell and its bytes.** It is a cut like the others: the writer asks the bytes or the value, and `Valid` is decided where the value is asked (3.5). The access to the bytes is an access to an array of `Byte`, so the cut by range, the parts, the facts and the search hold of it as they are (2.10). Bytes that are all `.Uninit` are the cell `.Uninit` again and owe no `Valid`: an empty cell is `.Uninit` at every type.

**`as_value` below part 1 keeps the bytes as they are.** The move owes `Kept` beside `Valid` (3.5): another holder of the bytes still has them, so the bytes of the cell are to be the same bytes. Rejected: asking it at part 1 too, where no one holds the old content and a `u64` read from the pieces of an address is the plain use of a union.

**The cell over the bytes of a value holds that value.** `as_value` gives the content `from_bytes(valid)`, and for the bytes of a value of the type the law `from_to_bytes` says which value that is. The checker states it where it makes the move, so a record copied by `copy_bytes` is read with the fields of its source and no fact is written. Rejected: leaving the law to the program, which cannot name the proof `valid` that the checker made.

**A request that reads no byte forgets the bytes it finds.** After `freeze_bytes` the bytes of a type with a tag are full and of no known number, so no `Valid` holds and `as_value` fails: the cell of a local could not reach its `}`, and the program had to end through `abort`. A `Byte` is of class `*`, and a content of class `*` is forgotten where `.Uninit` is asked (2.10). `free`, a `write` and the end of a cell ask no value, so the bytes are forgotten and the move is `as_uninit`. Rejected: a `Valid` at a type with a tag for bytes whose numbers are not known, which is false; a move of its own that ends a cell through its bytes, which is a second way to say what forgetting says.

**`Aligned` is of `memory.lus`, and speaks of an address of any type.** `placed` gives it of the address of an access, and the facts of an access are declared where `Access` is. `bytes.lus` reaches `memory.lus` and not the other way, so `Aligned` cannot name `Byte`: it takes the type it is aligned for and an address of any type, and `aligned_bytes` says that the bytes of a cell are aligned as the cell is. It is a definition over the number of the address (2.10).

**Two tokens that are definitions over one former are told apart by the arguments that differ.** The search compares the former of a candidate and the arguments that the request fixes. `Count` and `Handle` of `arc.lus` unfold to one former, `Own`, at one algebra and one name, so only the value tells them apart. A request that leaves it open has two answers, and the search never guesses: the call names the one it means.

**An empty cell is its bytes at part 1 only.** `.Uninit` and `[.Uninit; size(T)]` are one state spelled two ways. At `T = Array(Byte, n)` a cell and its bytes are one address at one type in any reading where an address is its word, so half of the access to an empty cell taken through the move and the other half kept make `agree` equate the two spellings, and a model of the library cannot hold both. Below part 1 an empty cell is neither read nor written, so asking part 1 takes no use away. A cell that holds a value goes to its bytes at any part, which a read through a shared or frozen access needs. Rejected: one move at any part, which is that counterexample; part 1 for every move, which refuses reading the bytes of a frozen string; a law that the two spellings are equal, which the moves of the checker would then have to apply at every array cell.

**Below part 1 a cell is its bytes only where its type holds no array of arrays.** The empty cell that has two spellings is a cell of an array type, and inside a value one stands only as a cell of an array: an element of an array of arrays. So the question is one of the type, and the checker reads it off the layout it already computes. Rejected: reading the value for an `.Uninit` element, which decides nothing of a variable and of `contents(l)`, where a row is an array nobody wrote out; asking that every byte be full, which refuses a shared buffer of `u8` that is partly written, where no content is spelled two ways; `Valid` of the bytes read at their own type, which also refuses a type with a tag whose constructor is not known.

**A cell over bytes goes back to them where another view is asked.** A union is two cells of two types over the same bytes (2.10), so a write through one and a read through the other is a request at an address whose access is held as another cell. The bytes are the one thing the two share, so the search goes through them: `as_bytes` on the cell that is held, the law `bytes_of_value_at`, then `as_value` at the cell that is asked. The same holds of a cell over a range of a buffer, which is cut first as any range is. Rejected: a call of the three moves in the program, which a reader of a union in C never writes; a move from one cell to the other in one step, a fourth move that says nothing the three do not.

### 4.7 Traits and instances

**A trait is a record, an instance is a value of it, and the call says which.** Coq, Agda and Lean do the same and add the search, which is a function nobody wrote down, as `for` is (2.14). Without it there is no coherence rule and no orphan rule, two instances of `Ord(u64)` coexist, and nothing like `<T as Trait>::f` is needed. The price is one argument per constraint; found fields keep an instance short. Rejected: `T: Ord` for `T: Type, ord: const Ord(T)`, which gives a proof parameter no name for the instance's relation, `Sorted(ord.less, items)`; instances found by a naming convention.

**The instance is a key, so a call through it is direct.** A call through a field is indirect unless the optimizer sees the target. Rust promises the direct call by monomorphizing on the `impl`; here the signature does, by `const`, and without it the instance is chosen when the program runs. Rejected: a rule on the argument, "a named definition gives the callee an instance of its own", decided at the call site.

**A relation field writes `-> 0 Type`.** A stuck application counts as `1` (1.1), so `less(a, b)` would be a value used once, and `Ord`, `Sorted`, `Acc` and `Lex` would carry one.

**`A: 0 Allocator(id)` where the allocator is only named, `A: const Allocator(id)` where it is called.** `Allocator` is `*`, so a bare `A` is a record of addresses passed at every call. `get` and `push` only mention `A` in types and need no value of it. `new`, `grow` and `free` call through it, and a key makes each of those calls direct.

**The state of an allocator is a token.** `Heap` is one, and an operation takes its state and gives it back, as every token is taken and given back (2.5). It has no bytes, so nothing is passed for it. A projection to it, `A.State`, has the class its sort says, so the state is found at a call as the `Heap` is.

**The identity is an erased index of the trait.** An `Alloc` has to name the instance that frees it, and a field's type cannot mention the record being built: a `type` is a telescope, and `self` names a function or a loop, not a value. A `Region` is never constructed: it comes fresh from an extern or as a declared constant, so two allocators never unify. Rejected: allocators by region alone, `Heap(region)`, which names an allocator and not its code, so a pool and `malloc` could not differ; the instance as its own index; the allocator as a value in the program, as in Zig, freed by the wrong one.

**An instance is named `of_<type>`.** `pub u64: Ord(u64)` would hide the type `u64` in its own signature (2.9).

**`malloc` is in `memory.lus`.** `Region`, `Alloc`, `Allocator` and `malloc` depend on each other in that order.

### 4.8 Invariants

**An invariant is a fact, and the right to cancel it is a token with a part.** The fact is copied to every holder. The `Stake` is counted: any part of it opens the invariant, and only the whole one cancels it, so an invariant is cancelled when nobody else can open it.

**The kind says who opens an invariant.** An `.Atomic` invariant is open for one atomic instruction, so any thread opens it. A `.Local(thread)` invariant has no such rule, so only the `Mask` of its thread opens it. Its content is kept as its thread holds it, so it need not be objective, and nothing has to find it closed, so it stays open across any number of instructions. The model proves a program that keeps the access to a cell in one, opens it across a load and a store, while a second thread holds the fact with no mask to open it.

**`.Sequential(cells)` is an `.Atomic` invariant with one more rule, at the instruction.** Under its `Opened` the one instruction is over a sequential cell at an address of `cells` (LUS4029). So the kind says to the reader which cells of the machine are touched while the invariant is open, and that each is touched at `seq_cst`. Soundness does not rest on it: that a sequential cell is accessed at `.Sequential` only is in the type of its token (4.10), and the model proves a `SeqCell` in an invariant of its `.Atomic` family. So the model needs no third family, and an `.Atomic` invariant holds a `SeqCell` too. Rejected: the kind with no rule of its own, checked as `.Atomic`, which is what it was: a load at `.Acquire` under it passed. Rejected: dropping the kind. A program that shares several cells under one invariant, as Dekker's does, then says nowhere which instructions stand under it, and a `fence` or a `.Relaxed` load of another cell put there by mistake passes.

**What ties `cells` to the content is the instruction, and no judgment on the content.** The instruction takes the `SeqCell`, and `close` wants the content back, so a cell accessed under the invariant has its `SeqCell` in the content or gets it from the thread, and the address is checked against `cells` there. Rejected: a goal on the content, decided by looking as `Objective` is, "the content holds a `SeqCell` at each address of `cells` and no other atomic cell". It is a second walk of every content in the checker and in the kernel, it has to answer for a type variable, a `match` and a content chosen by a state, and it buys nothing that the rule at the instruction does not: a `SeqCell` that is not listed is not reachable there, and a listed address with no `SeqCell` is never accessed. Membership is by reduction and asks no fact: the list of a kind is written where the invariant is made, and an address that does not reduce to one of its elements is a mistake to report, not a goal to prove.

**A kind that is not forced follows the rule of `.Atomic`.** A function over `kind: Kind` has no `cells` to read. Refusing every instruction under it would refuse what is sound at each kind, since the rule of `.Sequential` is not what makes a sequential cell safe.

**`Runs` is the binder that ties the thread of a `Mask` to a `.Local` invariant.** `open` takes a `Mask(thread, bound)` of any thread, and the kind names the thread of the invariant. Nothing in the types equated the two: "with the `Mask` of another thread the call is an error" was a sentence, and no binder said it. `Runs(kind, thread)` is the equation where the kind is `.Local`, and `Unit` otherwise, which the call leaves out, as it leaves out what `Owed` gives under `.Local`.

**`Owed`, `Did`, `Carries` and `Acquired` declare `0 Type`.** Every branch of each is a fact or `Unit`, so the class is known whatever the kind or the order is. Declared `-> Type`, a call that did not reduce counted as `1` (1.3), and every binder of such a type wrote `0` to say what the former could say once.

**The content of an invariant that any thread opens is objective.** `open` gives the content to the thread that opens, as that thread holds it. The thread that closes and the thread that opens next have not seen the same writes, so the content has to be true whatever a thread has seen. The smallest content that the model refuses is "the thread has seen `v`". The first design put the access to a cell in such a content as it is, the flag of a mutex and the cell it protects. That is false on the machine: an access is true of what its thread has seen. It goes in under a stamp, `At(Q, v)` (3.8).

**`create` gives the name to the content.** `Arc` and `join` keep parts of the stake of an invariant in its own content: a handle that is dropped leaves its part there. A content that is fixed before the name exists cannot name its own stake. So the content is a family over the name, and `fill` makes it with the whole stake in hand. Rejected: `create` taking the content and giving the name after it, which the rule first had.

**`fill` takes a kept part.** A lambda for a tracked function type captures no token (2.5), so what the content is made from is handed to it, as the kept part of a `Trade` is (4.9).

**A thread holds one `Mask`, for the invariants of every kind.** In the model the masks are of two families. A thread holds the mask of its own `.Local` invariants. A step of the thread lends the mask of the invariants that any thread opens, at any bound, and takes it back whole when the step ends. `Mask(thread, bound)` is read over the two: the mask of the thread and, while a step lends it, the other. The `Opened` of an `.Atomic` invariant is not held beside the mask that the step has to give back, which is the rule of an open atomic invariant, and nothing of a `.Local` invariant is owed to a step. The model proves a program that opens an invariant of each kind under one `Mask`.

**No later modality: a content reaches only masks below its level.** So a function kept in an invariant never opens that invariant, nor one of its level or above. The model proves the rules with this premise, and proves `False` from them without it (3.6). Iris needs the later because its invariant holds any proposition, so the type of propositions is stored inside itself. Here an invariant holds a code, a piece of syntax with a meaning, and no code binds a code: that is how two holders agree on the content with no later. Tried in the model and set aside: a tower of signatures, which cannot sit beside the invariants of Iris that the logic of weak memory needs; later credits, since the library opens and closes any number of times between two instructions; a world in the propositions of Iris with those of the machine on top, where the invariants of one thread keep a content at one fixed view, and a function kept there could not take a mask at a later view. Storing a code in the place of a proposition is reported as the way of Nola (Matsushita and Tsukada, PLDI 2025), read secondhand; nothing here is taken from it, and the levels are what this adds.

**An invariant may hold the fact of an invariant of any level, its own included.** The fact holds the code of a content and not its meaning, so it reaches no mask. The stratified logic of PulseCore stores the meaning, one universe down, and so cannot hold the fact of an invariant in an invariant of the same level. What is refused here is a content that reaches a `Mask` of its level or above. The price: two invariants of one level are never open together, and invariants open from the higher level to the lower.

**The content is a `tracked Type` at the lowest level: no field of it is a type.** The model stores the content as a code, and the type of codes is fixed before the logic is. A field that is a type would need a code that binds a code.

**`create` and `cancel` take a `Mask` whose bound is above the level, and give it back.** The content goes into, or comes out of, the part of the world that the mask owns. With the mask at the level, as it is while the invariant is open, `cancel` has no such mask: an invariant that is open is not cancelled. The model proved the rules in this form.

**An `Opened` records the mask that its `open` took.** `close` then gives that mask back and no other. Without the bound in the `Opened`, `close` would give a `Mask` of a bound that nothing ties to the one that went in.

**A `Mask` taken from the `RootMask` comes with an `Above`, and goes back with it.** "A `Mask` of any bound comes from the `RootMask` and goes back into it" was not sound. A thread takes the `Mask` at `L + 1`, opens a `.Local` invariant of level `L`, and holds the `Mask` at `L`. With no record of the bound it gives that `Mask` back, takes one at `L + 1` again, and opens the same invariant a second time, with two contents. `Above(thread, bound)` is what is left of the `RootMask` while the `Mask` is out, and `give_mask` asks the two at one bound. A `Mask` that an `open` lowered does not fit its `Above` until the `close`. An `Above` says what its thread has out, so it is not stored and is not objective.

**`close` and `cancel` take the fact.** The fact says what the content is: the `Opened` and the `Stake` name the invariant, and not its `P`.

**A `Permanent` answers the request of `open` for a `Stake`.** It is the `Stake` that nobody gets back, as a `Frozen` is the access that nobody gets back (4.6), so it is read the same way.

**The rule of an open atomic invariant is checked at every statement while it is open.** Verus checked this where the invariant is closed, and that was wrong (VerusBelt): code that never closes it is never checked. In the model an `.Atomic` invariant is open across tracked moves and one atomic instruction, and across no more: a jump on a value of the program is a step of its own, so it stands after the `close`.

**What is refused while an atomic invariant is open is what runs.** The rule keeps the invariant open across one step of the machine. A binding of an erased value, a pattern on a fact, `.Refl = eq;`, and a `match` on a value held `tracked` are no step: each compiles to nothing. A tracked function called there could do the same, so refusing them between `open` and `close` only moved each into a helper. A binding with a pattern that one constructor fits, on a value in the program, moves fields and jumps nowhere, and the result of the one instruction is a tuple that has to be taken apart before the `close`: only a `match` that chooses a branch is a step of its own.

**A read or a write of a cell, and the frame of a local cell, run.** A load or a store through an address is a step of the machine, and so is the move of the stack that makes or ends the cell of a local. None is an instruction of 4.10, which takes the token of the cell it acts on, so each is a second step under the open invariant. Rejected: counting a plain load as the one instruction: it takes no token of the cell, so nothing ties it to the content of the invariant.

**An `Opened` whose kind is not forced follows the rule of `.Atomic`.** A function over `kind: Kind` is called at `.Atomic` too, and its body is checked once. The stricter rule is the one that holds at every kind. Rejected: no rule there, which let a generic helper hold an atomic invariant open across any code.

**The `Opened` is held from the call that gives it to the call that takes it.** Its name is in scope to the end of its block, and what runs after the `close` is under no invariant: `lock` tests the result of its exchange there. Rejected: the scope of the name, which refuses every such test or asks for a block around each `open`.

**One count while any atomic invariant is open, kept across calls, and only a tracked function passes the `Opened` on.** The proofs of the moves of an `.Atomic` or a `.Sequential` invariant need the mask that one step of the machine lends and takes back. No token of the thread can stand for it: a token is held across steps, and that mask is not. So this rule is what supplies it: everything between the first `open` and the last `close` is one step, whichever invariants are open in it. It has to hold across calls. A function that runs and takes or gives the `Opened` has a body that runs while the invariant is open, and the step would be the caller's instruction and the callee's. Rejected: one count for each `Opened`, which a tracked call that takes one and gives another started again; a count that follows the `Opened` into a function that runs, which asks each call for what the callee ran.

**`Mask`, `RootMask`, `Above` and `Opened` are never stored.** Each says what a thread has open now. A stored one would say it at another moment, or in another thread.

**A `Stake` left is a leak, and only `make_permanent` makes an invariant last for ever.** A `Stake` is a token, so it is used once (1.1): an invariant ends by `cancel`, which gives its content back, or lasts by name.

### 4.9 Ghost state

**Ghost state is an algebra.** What is trusted is six externs over any algebra. `Law` is a record of the library over them, so a new kind of ghost state adds nothing to trust. It is the ghost state of Iris. The model has three instances of it and not the algebra in general: a count of handles, a token held once, and the stake.

**`valid` owes that what it gives is objective.** An `Own` is objective, so it goes to any thread as it is: in a content, or under any stamp. `valid` gives `algebra.Valid(value)` to whoever holds the `Own`. With an algebra whose `Valid` is an `In(v)`, a thread that has not seen `v` would get the fact that it has. So the fact that comes out has to be true at every view, and `valid` owes `Objective(algebra.Valid(value))`.

**`forget` ends an `Own`.** Ghost state is no resource of the machine: nothing is freed when a holder gives its value up, and what the other holders have stays valid, since a part of what is valid is valid. Nothing else ended an `Own`. The count of an `Arc` whose last handle is gone was hidden in an invariant made permanent, which nobody opens, and `count_end` took a `Mask` for that alone. Rejected: no move, with that invariant as the way.

**A prophecy is resolved with a value that runs, or with an erased value that reads no prophecy.** An erased value that reads a prophecy may depend on what the prophecy resolves to, and resolving with it would be a circle.

**`resolve` gives that the list starts with its value, and asks nothing of the list.** The list of `prophecy.new` is not known, and no proof makes it start with anything: only the step that resolves it says what its first value is. So the equation is in the result, `Eq(values, .Cons(value, rest))`, with a `rest` that the call gives. It is the rule of Iris for `Resolve`, and what the model proves. Rejected: a `Prophecy(name, .Cons(next, rest))` in the binders, which owes the shape of the list before the call. No program has it: a `match` on the erased list does not run, and its `.Nil` branch is left with a `Prophecy` that nothing takes. Only a function that was given such a `Prophecy` resolved it, and its caller owed the same.

**`end` ends a `Prophecy`.** A token left at a `}` is a leak, and `resolve` gives a `Prophecy` back each time, so nothing took the last one. A prophecy is no resource of the machine: ending it frees nothing, and what was learned of its list stays true. It is `forget` of an `Own`. Rejected: a `Prophecy` that may be left, which makes one token affine and the leak rule a list of exceptions; a prophecy of one value that `resolve` takes for good, which a loop that resolves at each try, as a compare and exchange that helps another thread does, cannot use; an end that asks the list to be `.Nil`, which no program can show.

**`Trade` keeps its resource, and names how it is used.** The automation of magic wands in Viper was unsound. Here nothing is searched for: `trade.make` takes the kept part and the function that uses it, and `trade.use` runs that function, once. Rejected: a `tracked type` of the library with the kept type as a field. A field that is a type puts the `Trade` one level up, and it could not be kept in an invariant (4.8). So `Trade` is declared, with two tracked externs, and the kept part is no field.

**`step` and `trade.use` give a tuple, `(get: Get)`.** A token that is found has no name, and no expression names it, so a body could not give a bare `Get` as its value. A field of a result of class `tracked` is found where the body ends (2.5).

**A `Trade` shows the depth of what it keeps.** A `Trade` is a closure in erased code, so it counts in the depth of a type (3.6). Its kept part is not in its type, so a parameter of the `Trade` bounds it, which `trade.make` owes, and the depth is read off the type.

**"At most `bound`" is written `Lt(depth(Kept), .Succ(bound))`, and `bound` has the default 0.** `Lt(depth(P), level)` is the one goal form over a depth (3.6), so `trade.make` states its premise in it, and no second form is added. `bound` is 0 where it is not written, in `trade.make` as in the type `Trade(Give, Get)`: the kept part of `lend` of `vec.lus` is accesses, a shell and an `Alloc`, and reaches no `Mask`.

### 4.10 Atomics

**The rules of the memory orders are those of iRC11 and Compass, and each is proved in the model.** No production verifier supports weak memory orders. iRC11 and Compass are proved over Iris, and the views, `At`, `Pending`, `Released` and the fences are theirs. The model proves every extern of `atomic.lus` over the machine of gpfsl, at each order, with a mutex, an `Arc` and a counter written against them and proved safe.

**An atomic cell is a `Cell`, made from the access by `share`, and not an `Access`.** The first design kept the access to the cell in the content of the invariant, `Access(at, state)`. On the machine that is false twice. An access is true of what its thread has seen, and the content of an invariant that any thread opens is objective (4.8). And an atomic cell is not one value: on the machine it is every write it ever had, and a thread reads any write that it has not seen past. A `Cell` is objective, and `unshare` gives the access back.

**A cell has one state only under a rule.** On the machine a load gives the value of any write that its thread has not seen past, and a store puts its write at any free stamp after the writes that its thread has seen, which need not be right after the last one. A compare and exchange that succeeds puts its write right after the write it read, so no second one succeeds on that write. So "the last write is the state" is true of a cell whose writes follow a rule, and false otherwise. The first design had one erased state with no rule, and the model has the counterexample. A cell holds 1, an `.Open` value, written at the stamp `t`. A thread with no `Turn` stores 2, at the stamp `t + 2`: the last write is 2. A second thread, which has not seen that store, compares and exchanges 1 for 3: it reads the write at `t`, finds `t + 1` free, and succeeds. It succeeded on a value that was not the state, and its write is not the last. So a store asks the `Turn`, and a compare and exchange expects an `.Open` value. The three uses that the model proves are instances of the one rule: a count, every value `.Open`; the flag of a thread, every value `.Held` and `.Final` at the end; the flag of a mutex, 0 `.Open` and the rest `.Held`.

**`unlock` asks the guard, the `Turn` of the flag.** With one state, the store of `unlock` is by the thread that locked. The model also proves a mutex whose `unlock` is a store by any thread that holds the data, read as the writes of its flag and not as one state: its invariant says of each write of 0 that no write follows that the data is there, and two such stores leave two writes of 0 that each hold a data. A cell with no rule is no token of the library.

**"The thread has seen the cell" is a token with a part, `Seen`, and not a fact.** The first design passed it as a fact, which is copied. A cell ends when it is turned back into a cell that is not atomic, to be read with no order or freed. On the machine a store that is not atomic and a free are stuck unless the thread has seen every access to the cell, so the one that ends the cell has to have seen them all, or the free races. A fact that is copied cannot say "all". The whole `Seen` says it, and `unshare` asks it. Every instruction takes a part and gives it back, so what a thread has seen of the cell is carried by a token that the program already holds beside its `Stake`, found as an access is.

**What a state guards is under the view of its write.** It is `At(R(state), view(w))`, and not `R(state)`: what a write publishes is true for a thread that has seen the write. A read with `.Acquire` gives the `In` that takes it out. `cancel` gives the content stamped the same way, and the thread takes it out with the whole `Seen`, which has seen the last write.

**`.Relaxed` moves what is objective, and nothing else.** A `Stake` and an `Alloc` are objective (3.8), so `.Relaxed` moves them: the first design had it move no `Stake`. What it does not move is what depends on what a thread has seen: an `Access`, a `Frozen`, an `In`, a `Seen`, a `Turn`. A `Frozen` names the content that its thread read, and the model found the earlier rule, a `Frozen` moved as any fact is, false. So the fence of `Arc` is owed by `unshare` and `free`, and not by `cancel`. With no `fence(.Acquire)` the last handle still holds the whole stake. What it lacks is the whole `Seen` and the whole access, which are pending: `cancel` then gives a `Cell` that the thread cannot turn back into a cell that is not atomic.

**A compare and exchange moves what the old state guarded, and a store does not.** The write of a compare and exchange carries the view of the write it read, at every order: it is the one thing that it moves and a load and a store do not. A store does not read, so its write does not carry the view of the write before it, and what the old value guarded stays at its old stamp.

**`compare_exchange` gives the value that was there, and `fetch_add` is one instruction.** The machine of the model has a compare and exchange that gives a boolean, and no add in place. Its lemma gives the value found to the logic and not to the program. An instruction that gives it needs a machine whose compare and exchange returns it, and its rule would be the same. `fetch_add` is proved there as a loop of a load and a compare and exchange. A loop does not stand where an invariant is open, so the lemma takes the invariant with the tracked function that the program would run between `open` and `close`, and runs it once, at the compare and exchange that succeeds. The signature is that of an instruction that reads the last write and puts its own right after it, which is what a compare and exchange that succeeds gives. The integers of the model have no width, so the signature asks that the sum fits, as `+` does (2.12).

**An add and a subtract ask that no value of the rule is `.Held`.** `fetch_add` and `fetch_sub` take `never_held: function (any: u64) -> Not(Eq(rule(any), .Held))` beside `open`. With `open` alone the signature is false on the machine. Take the rule of the flag of a mutex, 0 `.Open` and 1 `.Held`. Thread A exchanges 0 for 1, and then stores 0 as the holder of the `Turn`: the state is 0, an `.Open` value. Thread B has not seen that store, and adds. A store is a plain write, which need not sit right after the write before it: on a processor it is still in the store buffer of A. So the add reads the write of 1, writes 2 right after it, and gives 1. The value it gave is not the state, and its write is not the last. A compare and exchange is not caught by this: it names the value that it expects, that value is `.Open`, and a write of an `.Open` value that is not the last has an exchange or an add right after it, since a store asks a `Turn` and a `Turn` is of a `.Held` value. An add names no value. It is sound only where no write can be read with room after it and not be the last, which is where nobody stores: where no value of the rule is `.Held`. The model asks the same of its lemma. The premise is a fact of the rule, proved once by a lemma beside the rule, and erased. Rejected: an add that gives neither `same` nor the last write, which is true under every rule and useless, since a counter is the add that knows what it replaced; a token like the `Turn` for the threads that add, which is one more token in every signature of a counter for a fact that the rule already states; and asking, at each call, that the state is `.Open` or `.Final` with no lemma on the rule, which is `open` again and says nothing of the write that the add read.

**On an instruction that takes an order `.Sequential` gives what `.AcquireRelease` gives.** A `Cell` is accessed at any order, so a load of it at `.Sequential` may read a write that was put at a weaker order after a later one, and the rule is still what makes the last write the state.

**A sequential cell is a token of its own, `SeqCell`, and its instructions take no order.** On the machine of the model an access at `SeqCst` reads no write older than the last write at that order of its cell, and puts its write after it. So a cell whose every access is at that order has one state with no rule, no `Turn` and no `Wrote`: a load gives the state, and any thread stores. "Every access" is the premise, and the type carries it: `seq_load` and the others are the only instructions that take a `SeqCell`, and each is the instruction at `seq_cst`. A wrong order is not an error to find, it is a call that cannot be written. Rejected: `Cell` with a rule "sequential" and a check that every call on it writes `.Sequential`. The order is a key of a generic instruction, so the check is one more rule in the checker and in the kernel, over every path a `Cell` takes, for what a type does with no rule. Rejected: the order as a key of the instructions over a `SeqCell`, with one admitted value. A key with one value is noise at every call. Rejected: a load that gives `Wrote` and the view of the write, as on a `Cell`. The model's `seqcell` keeps the view inside the token, and a state that publishes a token that is not objective has a `Cell` for it.

**An add over a sequential cell asks nothing of a rule.** On a `Cell` an add or a subtract writes right after the write it read, and that write is the last only where no holder of a `Turn` may store past it: so it asks that no value of the rule is `.Held`. A sequential cell has no `Turn`: every write is put after the last write at `.Sequential`, and all of them are at that order.

**`seq_compare_exchange` gives the new state as a value, `swapped(value, desired, ok)`, and no token chosen by `ok`.** A `SeqCell` has one index that changes, the state, so the two outcomes are one type at two values, and the content is closed with it before the program branches. `Exchanged` of a `Cell` has to be a `match` on `ok` between two tuples: the outcomes give different facts about views there.

**`.Sequential` is stronger than `seq_cst` of C11 as RC11 repairs it, in one case, and the backend owes it.** The case needs a compiler that moves a store of a thread before its earlier store at `.Sequential`; no processor does it. So no store passes a store at `.Sequential` before it (5).

**`fence(.Acquire)` takes one `Pending`.** Several are paired first. The first design had the fence turn every `Pending` of the thread, which no signature says.

**The order is a key.** It chooses the instruction (5), so it is closed at every call.

**Every instruction takes the `Mask` of its thread.** The `thread` of a signature is an erased binder, and nothing else ties it to the thread that runs. Without the `Mask` a `Pending(P, other)` sent to another thread could be fenced there, and `released_view` could give this thread the `In` of what another released. A thread holds one `Mask`, so the token is the thread.

**What an instruction gives by its order is a named former.** `Did`, `Carries`, `Acquired` and `Exchanged` are each a `match` on a key, written once and named in the signatures of five instructions, and a tracked function that takes the outcome of a compare and exchange apart names `Exchanged` in its own signature.

**A content chosen by a state is a `tracked type` with a fact for each constructor, and not a `match` on a call.** What a state guards differs by the state: the `P` where the flag of a mutex is 0, nothing where it is held. Written `match rule(state) { ... }` it cannot be used: in a branch of a `match` on a call the types in scope keep the call (2.6), so the type of the token that is held does not reduce, and nothing takes the `P` out. A `tracked type` has no tag, and a tracked function takes it apart with the fact that refutes the other case.

**`clone` of `arc.lus` is a compare and exchange in a loop with a checked add, and the count is `.Final` at 0.** Nothing bounds the number of handles, so `fits` of a `fetch_add` has no proof. The language has both instructions, and the library proves what it states: `clone` gives `.None` where the count is full. A program that wants one add writes its own count with a declared bound. With 0 `.Final`, the handle whose subtract left 0 learns from `wrote_last` that its write is the last and that the state is 0, so it knows that it is the last handle.

## 5. Compilation

**Erasure is sound by two known arguments, and both rest on the externs.** A function over an erased argument is constant in it, the non-interference theorem of Theocharis and Brady, which covers rules 1 to 4 of 1.3. Rule 5 is the singleton elimination of Coq's extraction: the one constructor that fits is the only value there can be, so the `match` has nothing to look at, and with none the code is unreachable. Both need the erased context to be consistent, so the types of the externs have to be true of the machine, all together (2.2).

**A function value is a code address; a call through a key is direct.** The C trade: what you read is what runs, and the optimizer removes an indirection it can see. A key promises it where the writer asks (2.15, 4.7). Rejected: placement rules in the style of Futhark, more language than the gain is worth.

**The backend's table only says which externs are instructions.** "`+` is one instruction" and "an extern is an external symbol" cannot both hold without it, and an instruction is what the backend knows how to emit. The rest is in the source: an erased or a tracked function produces nothing, and any other extern is a C symbol.

**A type whose bytes the program handles is defined, and an opaque one is held behind a `Ref`.** A C struct that crosses by value is a `type` with the same fields in the same order, because the layout is the C struct of the target. The C side owns the memory of an opaque type; returned by value it is a false prototype, like `puts` declared without `text`, and the prototype is part of what an `extern` asserts.

**`Str` is the bytes of a string.** It has no size of its own, so it is held behind a `Ref`: `Ref(Str)` is `char *`, and the `Alloc` of what `strdup` returns says that `free_libc` takes it back.

**A `Ref(T)` is `T *` in a C prototype, and a token is absent.** So a C function that writes through a pointer has a true prototype: the address is an argument, and the access it writes through is taken and given back in the checker alone.

**Every binder in the program has a layout that erased values cannot change.** Without it "`cast` compiles to its argument" does not follow: a type computed by `match` on an erased `Nat` has two sizes.

**LUS6008 is for a binder whose type is of class `0` at the instance.** A generic body is checked at the class its sorts give (1.3), where a `T: Type` counts as `1`: it may read, store or match on a value of it. At an instance where `T` is of class `0` there is nothing to read. At one where `T` is a token the body only moved it, and a token is nothing in the program, so there is nothing to refuse.

**Layout is the C struct of the target, padding included.** `p.field` is an offset, and an `extern` symbol reads the same bytes.

**A `Type` field forbids a layout only where a field in the program mentions it.** The rule guards that a layout never depends on an erased value. A `Type` field that no field in the program mentions changes nothing about the bytes, so `Tagged(T: Type, n: u64)` is one word. Rejected: "any `Type` field", which refuses it for no gain.

**A type that holds itself by value in a field in the program has no layout.** `List(T)` and `Nat` are specification, not data: a linked structure in the program holds the address of its next node, and a count is a `u64`. A layout for them would need a hidden pointer or a hidden allocation, which the language never makes. The checker accepts a loop over a `List` state and `lus build` refuses it, LUS6002: rules about types and rules about memory stay apart.

**A type that holds itself at a larger type has no layout either.** `Nest(T)` holding `Nest(Pair(T))` is finite at each `T`, and its layout never ends. The test mirrors that of polymorphic recursion: the former met again at a `Type` argument that strictly contains the earlier one. An index that grows and ends, `Down(k)`, is not refused.

**Polymorphic recursion is LUS6004, found in two ways.** An instance larger at every position and strictly larger at one is the common case, and is named exactly, with the two instances, so that the writer sees which call grows the type; `f(A, B)` calling `f(B, A)` ends and passes. `f(A, B)` calling `f(B, List(A))` escapes that test, and a bound on the depth of the chain catches it: only a bound promises that monomorphization ends. Keys pass unchanged in a cycle for the same reason.

**A family binder is monomorphized like a `Type` binder, and a type's variables are not part of an instance.** Without the first, `value: Family(from)` in `cast` has no layout; a family is erased, so keying on it costs nothing when the program runs. For the second, `Vec(items, T = u64)` names `items`, an erased variable of the caller that the layout cannot depend on, so folding such variables gives one instance and not one per call site.

**A tail call inside a recursion cycle is a jump.** The stack grows without bound only through recursion, and the cycles are known from `self`, labels and forward declarations. No keyword and no new error.

**A parameter that the result names is given back in place.** A state that goes in and comes back is free for a record of any size. Cogent threads linear values the same way, copied them, and measured about twice the CPU load of C for it. A value used once gives the exclusivity that `inout` needs in Swift and Hylo.

**`Option(Ref(T))` is one word.** A `Ref` is never null: a null from `malloc` is `.None`, for `malloc(0)` too, and the cell of a `Ref` ends below `2^64`, so no address computed inside it wraps to zero. Zero is then free for `.None` (2.10). It is structural, on any variant whose one leaf in the program is an address, so the `Option` that `alloc` gives, of an address with its access and its `Alloc`, is one word, and a linked list needs no type beside the address.

**A top-level value is its value form, and a mention of it is an immediate.** Rejected: a function with no arguments called at every mention, folded by an optimizer the language does not promise.

**A C symbol has one type, LUS6006.** The linker binds one name to one prototype, and two are a call with the wrong arguments somewhere, which C leaves undefined. A generic `extern` at two layouts is the same fact; an erased or a tracked function is no symbol.

**A generic `pub` definition of the root module is not a symbol.** It has as many C types as instances, or none when nothing calls it. Rejected: exporting one chosen instance, which picks for the program; an error, which forbids a generic helper beside `main`.

**`main` has one type, LUS6005.** Every effect takes the `Host`, and the C runtime has nothing else to give.

**`device.read` asks `Plain` of its type, and `device.write` asks nothing.** A read makes a value of `T` from bits the program did not write (3.5). A write stores a value the program has: the register takes its bytes, a piece of an address as that byte of its number, and nothing in the program is made from them. An address written to a register and read back is a number, and a number is no `Ref`. Rejected: `Plain` on the type of a `Device`, which refuses a block of registers with one field the program only writes.

**`device.read` and `device.write` are volatile.** Hardware changes the cell, so no load or store is kept or dropped.

**`[e; n]` is a loop of stores, and `[.Uninit; n]` is nothing.** An uninitialized content is a fact, not an instruction. `resize_array` is `realloc`, and `free_libc` is C's `free`.

**A field path on a module reduces, and a `pub` alias is a symbol alias.** The backend sees no module, and a re-export is no call.

**A read whose order does not acquire never passes a later store, and the compiler puts a branch that makes it so.** Load buffering was seen on the Apple M1, and in the code LLVM and GCC emit for Arm, RISC-V and POWER. On Arm a later store may be committed before an earlier load is satisfied, unless the load acquires or the store depends on it. The model of the proofs has no such execution: its logic needs such a read never to pass a later store, and a branch on the value read makes the store depend on it. The rule first said `.Relaxed` loads only. The read of a `fetch_add`, of a `fetch_sub` and of a `compare_exchange` at `.Relaxed` or `.Release` does not acquire either, so the branch follows each. The branch is written in assembly: LLVM follows C11, so it may move the load, or drop a branch it sees as useless. The cost is reported as about 2.5 to 2.9%, a number read secondhand. This is a cost at runtime paid for a proof, and code nobody wrote. It goes against the first rule of the language, and it is taken: without it no rule of `.Relaxed` is true of the machine. Rejected: `ldapr` in the place of the branch.

**Nothing of aliasing is read off a signature.** A right follows the token, and `noalias` of LLVM follows where a pointer came from. With an address that is copied the two come apart. In `f = function (p: Ref(u64), old: 0 u64, w: Access(p, old), b: Ref(Box), rb: Access(b, .Box(p = p), part = _)) -> (x: u64, w: Access(p, 7), rb) { mut p.deref = 1; g(b); (x = p.deref) }`, `g` writes 7 through `b.p`, and the access it finds is `w`: `x` is 7, and with `noalias` on `p` LLVM folds it to 1. The history of Rust with `noalias` says the same.

**The compiler works `noalias` out from the body.** It is written where the body shows that every use of the access goes through the parameter, and every use of the parameter takes that access. Both directions are needed: a cell that a function reaches through `p` with an access of another parameter is a cell another pointer reaches too. Rejected: `noalias` from an access in a signature; scoped `noalias` metadata on each load and store, which has an open bug in loops in LLVM.

**The walk follows the access, and gives up where it loses it.** An access that is stored, frozen, given to a function value or to a declaration the compiler does not know has left the function, and what comes back may be used anywhere. So does a move that takes an access of `p` beside one that is not: the two halves of a cell joined are one access, with two origins. The cut of a record gives the accesses to its fields, which are cells behind `p`, and the tokens the record holds, which are rights to other cells: only the first are accesses of `p`. Rejected: reading the type of each access to know its cell, since a type is equal to many others by conversion, and the address in it is the one the elaborator wrote.

**`readonly` is what the body does, not the part it holds.** A function that only reads writes through nothing, whatever part it was given: a part written `_` is 1 at one call and a half at another, and the attribute is on the function. A part below 1 is one way to know that no write stands in the body. Rejected: `readonly` from the part alone, which says nothing of the generic search.

**`dereferenceable` needs the access.** An address is a value, and it is a value after its cell is freed and one past the end of an array, where `slice` gives it. LLVM may move a load before the test that guards it once the pointer is `dereferenceable`. So "the function never frees it" is not enough: the cell has to be there at the entry, and the access held from entry to exit says that it is, and that nobody frees it meanwhile. Rejected: `dereferenceable` on every parameter the function does not free.

**A cycle of calls says nothing.** The answer for a function rests on the answers of its callees, and the least answer for a cycle is none. A loop is not a call: its state is walked with the body, so the search and every loop over an array are told. Rejected: assuming the answer for the cycle and checking it, which says more and is a fixed point nobody has proved sound here.

**A `Frozen` says nothing.** The fact is copied, and the access a read finds from it is a new one each time: the same function may have written the cell through another address before it was frozen. Rejected: `noalias readonly` from a `Frozen` in the signature, until the walk can tell a cell frozen before the call from one frozen in it.

**`--no-attributes` drops what the optimizer is told.** Each attribute is only as true as the checker, so a program is built and run both ways, and the two have to agree.

**A tag is one word at offset 0, and the constructors share one offset.** The number is the place in the declaration, so a `match` is a jump table with no translation, and the fields of every constructor start at one offset, so the address of a field does not depend on a second read. A word keeps the payload aligned for an address with no padding the program did not expect. Rejected: the smallest tag that holds the count, which saves bytes only where every field is narrower than a word and makes the layout depend on the count of constructors; a tag packed into the padding of a field, which no address of a field survives.

## 6. System library

**An operation that may overflow asks that its result fits.** That its operand fits is always true and prevents nothing: the successor of `x` asks `succ(nat(x)) < 2^64`, not `nat(x) < 2^64`.

**The externs of `machine.lus` are generic in the width and the sign.** One declaration serves the eight integer types (2.12), and each is lowered per width and sign, as a key compiles a body once per value (2.15). The keys have no default: they are found from the type of an operand (2.11).

**Allocation returns an `Option`.** `malloc` can fail, and every guarantee rests on the externs being true. Stopping is `abort` in the `.None` branch; the reverse cannot be written.

**A test that may give a proof returns a `Maybe`.** `grow` of `vec.lus` says whether there is room. `Maybe` is a `* type`: the tag runs and the proof is erased, as with `Dec`. Rejected: `Dec`, whose `.No` needs a refutation, and a failed allocation refutes nothing; an `Option` of a proof, which is class `0`, so no `match` that runs takes it apart (rule 5 of 1.3).

**`vec.free` takes an empty `Vec`, and `clear` writes only `len`.** Freeing a `Vec` of items used once would drop them; a `*` item may be forgotten.

**Library names say what the thing is, in the words of C, Rust, Lean or Verus where they have one.** `Ref`, `Content`, `.Uninit`, `Region`, `Host` (2.10, 4.2). The names of Lean, Coq, Agda and Rust stay as they are: `Eq`, `Refl`, `Acc`, `Dec`, `Option`, `Vec`.

## 8. Errors

**Errors are part of the reference.** The writer is a language model, and what it reads back decides whether it can fix its code.

**One error for each definition, stable codes, JSON by line.** A model repairs a root cause better than its echoes, which is what most errors after the first are in a dependently typed definition, and retries help little after the first few (DafnyBench), so the first message has to be complete. A stable code lets a model, and a test, name an error without matching prose, and a retired one is never read with a new meaning.

**Three codes for "this only works erased".** "An erased value is used where it runs" (LUS4001 at class `0`), "this lemma cannot run" (LUS4002) and "this value is not there to look at" (LUS4003) have three repairs: change the type, move the call into a type or a proof, pass a test that runs.

**A message says what to write.** "Missing `cap = ...`", "`T` is erased; write it after `cap`", "write `.None`". A type is printed as it is written, implicit arguments left out, and when the two sides of a mismatch would print the same, the first argument that differs is printed by name on both; Lean, Rocq and GHC need a global switch for that, and here by-name is how an implicit is written. A missing branch is printed, as Zig and Rust print a witness.

**An error of the search says where the token went.** A token that is missing was in scope before, and the repair is at the statement that took it: "`read_b` went to `spawn` at line 12, and comes back at the `join`".

**One code for the kernel, and its message says it is a bug in the compiler.** When the second checker, the kernel, refuses what the checker accepted, the program is not wrong, and no repair by the writer is right. Rejected: the code of the pass that disagreed, which sends the writer to repair a program with no error.

**The kernel runs only on a run with no other error.** To report more, callers of a failed declaration are checked against the type it claims. That reads a refused declaration as if it held. The kernel has no notion of a failed declaration, and must not have one, since reading the declaration as written is exactly what it refuses. So it would add one LUS7001 per caller, beside the one error to repair. Rejected: giving the kernel only the definitions that reach no failed declaration, a walk to report a compiler bug in a run that must be repaired first anyway.

**Codes that start with 9 are limits of the compiler.** A model that reads LUS2001 repairs its program. One that reads "too deep" or "not built yet" must not: nothing in it is wrong, and a repair would make it worse.

**What the checker evaluates for one definition has a limit too, under LUS9002.** A type or a goal may call a function that ends and takes `2^64` steps, such as a power written with two calls of itself, and a depth does not catch it: the calls are side by side. So the calls are counted, and past the count the definition is refused as a limit of the compiler. Rejected: a code of its own, since the repair is the same as for a depth, a lemma or a closed number in place of the call; and no limit, which is a checker that does not end.

**The evaluation of a `const` has a limit, LUS9005.** A proof of termination says nothing of time: `const build(2^40)` ends in years. So the checker stops after a fixed number of steps and names the `const`, as a limit of the compiler. Zig cuts at a branch quota; Lean's kernel has no cut.

**A limit that is met has a code that starts with 9, or a note.** A read that needs a ninth split is not "a cell that is not full": that message sends the writer to initialize a cell that is full. So the limit has its own error, with the indices a lemma would decide. A hole that fails after 128 hypotheses keeps LUS3001, with a note: its counterexample is still what the writer needs, and most such holes fail for the reason it shows. Rejected: a code of its own for the hole, which would hide the counterexample behind a limit that rarely is the cause.

**A declared type with no layout is refused at its declaration, on every run.** The lowering would find it only where a value of the type is laid out, far from the declaration and only on a build. A check that says nothing and a build that fails is two answers for one program.

**The codes of lends are retired, not reused.** A cell is reached through an address and an access (section 2.10), so nothing raises them. Their rows stay: a code is never used again.
