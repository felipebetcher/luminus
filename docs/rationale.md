# Luminus: rationale

The reasons behind the rules of `lang.md`, under the same section numbers.
`lang.md` says what holds. This file says why, and what was rejected. It is
edited whenever a rule changes; git keeps the history.

Each entry names the decision, then the reason, then what was rejected. A
reason is given once, in the section of its rule, and other sections cite it.

## 0. Principle

**The trusted parts of the checker are listed.** "`extern` is the only trust boundary" is true of a program and silent about the checker. Its parts that are believed are named, and a reader should not have to find that out. The equations of the machine externs are in both evaluators, the checker's and the kernel's, so they are believed as binary `Nat` is.

**Memory is a library, not a part of the theory.** The checker reads off the types of the externs that a read asks an access and that `free` takes the `Alloc`. It is the design of Verus, whose permissions are `tracked`, and of ATS, views. A token is the counting the theory already does, and the search that finds one only proposes, as the search of 3.1 does. What the checker knows of memory by itself is five forms, and everything else is an `extern`.

**Each `extern` of memory and of concurrency is a lemma proved in a model.** Each is a sentence the checker believes, and if two of them disagree the checker proves anything. In Verus a rule of invariants stayed wrong for years. The model is in Rocq with Iris, where fractions, ghost state, prophecies and the weak memory orders are proved. Invariants by level are not, and are built in the model after PulseCore. Rejected: Lean, where almost none of it exists; F\*, which has the invariants by level and not the weak orders; no model.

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

**A function with a binder used once is never erased by its result, and a `0 function` writes `0` on a token.** An erased function counts nothing, so a token it took would be taken where nothing is counted. In Verus a permission taken that way proved `false` (4.6).

**A binder may be `0` or `tracked`; a result and a type inside a larger type may not.** A proof needs an erased binding, and a list of tokens a tracked one. A mark on a result would be a second spelling of `0 function` and of `tracked function`, and `Option(0 Heap)` says nothing that `0 Option(Heap)` does not.

**`tracked` on a binder holds a value out of the program, and a mark that changes nothing is an error.** The class of a type says what a value of it is where nothing else is said, and the position decides the rest: `Entry` holds `at: Ref(Node)`, which is in the program, and inside the `List(Entry)` of a header nothing of it is. One spelling for each thing: `tracked u64` is `0 u64`.

**`1` before a type of a class not known is checked at each instance.** The class of an applied type is computed after substitution (1.1), so the instance is where the mark can be checked.

### 1.3 Rules

**No `Prop` universe; proofs are `0` values.** One concept fewer. The cost is definitional irrelevance: two reads of one index through `nth(items, index, in_bounds)` speak of two proofs. One lemma per such function closes it, `nth_same`.

**`Type` is class `0`; monomorphization.** No runtime type descriptors, and no rule of its own for erasing `Type` binders.

**In an erased position a local with an address is the content of its cell.** A local is its value to the checker, and taking its address does not change what a proof says of it.

**In a function that runs, a `match` on a value that is not in the program is allowed where at most one constructor fits.** There is nothing to test: none fitting is the refutation, and one fitting is known from the indices. The table of 2.6 says which fit, so no judgment is added. A tracked function emits no code, so it tests nothing and admits any `match`. Rejected: types with one constructor only, which refuses `pop` of `chain.lus`, where `Holds` has two constructors and only `.Cons` fits a `.Some` head.

**A `type` used once is in the program when it needs a tag.** The program has to test which case it got: `alloc` may fail, so `Option` of a token has a tag. Held `tracked` there is no test that runs, so no tag. Rejected: no tag ever, as `Option(Lt(a, b))` has none.

**`tracked Type` is the types that are not in the program.** `P: tracked Type` says that a `P` has no bytes, with no `NoSize(P)` proof to pass.

**An action is not a term.** In a type or in a binding held at `0` nothing is counted. So a lemma that takes two accesses could be called there with one token twice: `apart(a = t, b = t)` proves that an address differs from itself. And if a call of `alloc` were a term, two calls with equal arguments would be one term, with two whole accesses of one address. ATS, and the theory of Krishnaswami, Pradic and Benton, avoid both by construction: a type mentions specification terms only. A declared function that runs and takes no token is a function of its arguments, so what is not one takes a token: `expose`, `device.read`. Rejected: every call through a code address opaque; the rule is exact instead, so `twice(succ, 1)` still reduces in a type.

### 1.4 Universes

**Universe levels: one constraint graph, no cycle through `<`, no level polymorphism.** The oldest algorithm that works, typical ambiguity in Coq, fits in a page. Level polymorphism costs level variables in every signature of the core, for one definition at two levels that depend on each other, which no library here needs. Levels are erased, so a later change cannot reach a running program.

**`X : c Type` is decided by the class of `X`, not by conversion.** The classes nest: a copyable value can be used exactly once, so `1 Type` holds every `*` type. Conversion is symmetric. So sorts convert by level alone.

## 2. Syntax

### 2.1 Grammar

**`;` ends a statement, `,` separates the entries of a list.** Two rules of punctuation cover the language.

**The tokens are defined, with one spelling for each thing.** No block comment, no digit separator, no second base until bytes need one. Words the language dropped, `axiom`, `tuple`, `import`, `decreases` and `return`, are names, and get the ordinary syntax error.

**A mark is a prefix of a type.** One position for every form. `*` is a mark where an operand starts and the product after one, so the two never meet.

**Prefixes stand in one order, and a prefix that says nothing is an error.** One spelling. A redundant mark, `tracked Heap` or `* u64`, is the mark on the common case that classes on types remove.

**No postfix after an expression that ends in `}`.** Branches have no separator, so `match v { .A { x } .B { y } }` would read `{ x }.B` as a path and `{ x } (a, b)` as a call. It is one rule for every such expression, not one per form.

**`.ref` and `.deref` are steps, `mut` heads a write, and the grammar has no other form for memory.** An address is a value of a type of the library, and the right to use it is a token (2.10, 4.6). So the grammar needs a way to take an address and a way to follow one, and nothing else. Rejected: the lends `ref` and `mut` as prefixes of an expression, with the types `Ref e` and `Mut e -> U`.

### 2.2 Definitions

**One word, `extern`, for a name with a type and no body.** The type says what exists at runtime: an erased or a tracked function is not in the program, and a declared type is in the program when its class says so. Rejected: `axiom` beside `extern` for what only the checker sees, which the class says; a forward declaration with no definition, an assumption without the word; `axiom` kept for types only, two words for one boundary; `def` as a third word; `0 def`, a mark on the keyword, which gives `0` a second meaning.

**A declared type says its class, and one in the program is in the backend's table.** Whether a type has bytes is then in the source. Rejected: "has bytes" read off the backend's table, where a handle and a token would both be `1 Type`, and their difference outside the source (1.1).

**An opaque C type is a `0 Type` behind `Ref`.** The program never touches its bytes. The right to close it is a token apart.

**A declared `tracked function` is how the library states what it assumes of tokens.** It takes the tokens it speaks of and gives them back, and the call is counted as any other, so a token already used gives nothing (4.6). It is no code, and the kind says so (1.2).

**No extern returns `Empty`; `abort` is a definition with an `unbounded` loop.** An erased declaration, and one that is a function of its arguments, can be called in a proof, and a tracked one is no code: in each the `Empty` comes from nothing, and proves anything. A definition that may not end is never erased. A `match` with no branches agrees with any usage, so the values used once in scope stay where they are.

**A top-level name is in scope after it is written.** One order to read a file in, and a name used before its line is a misspelling far more often than a plan. Mutual recursion has the forward declaration.

**No declared or top-level value is used once.** A top-level name is unrestricted, so it would be a fresh resource at each mention, made from nothing; declared, it is the same token from nothing, spelled `extern`. A function gives one call and one owner.

**A cell of static memory is made by `memory.static`, at the top level.** A name stays a value, the cell is behind a `Ref` as every other cell is, and the top level stays the checker's. It is the design of `Device` (4.2). Rejected: `mut counter: u64 = 0;` at the top level, written by name, where `mut` would mark a binder, the top level would gain a variable of the program, and `counter = 5;` in a body would make a local in silence, since a local may take the name of a top-level definition.

**Recursion is `self` and `Self`, as in Rust; a name after `function`, `type` or `loop` is a label.** A definition that names itself, `add = function add(`, carries a name that says nothing. A label nothing mentions is an error, so the innermost thing has one spelling. Rejected: `outer = self;` to reach outward, which leans on transparency and has no place in a `type`.

### 2.3 Application and implicit parameters

**What runs is named and what is erased is positional, by the kind of the callee.** A call by position still compiles when two arguments of one type are swapped, or when the signature reorders them; a name catches both, and a call with seven arguments reads without its signature. A proof has no such failure: it depends on its arguments, so `le_trans(bc, ab)` is a type error. What no syntax catches is a wrong specification: `Le(a = cap, b = len)` is as wrong as `Le(cap, len)`. Lean's mathlib is the precedent at scale: hypotheses positional in thousands of lemmas, `(h := e)` almost never written. The kind is read off the declaration of the callee, so nothing marks a binder.

**A token is found, not named.** The address is already written at the call. Naming the token again says nothing the address did not. Where two tokens answer, the call names the one it means.

**An erased callee leaves out a binder that occurs later, where unification can find it.** The cost is a scan of the signature, and one shape of proof positional here and implicit there. The alternative is `nth(_, items, index, in_bounds)` in every type, which Coq's `Set Implicit Arguments` and Agda's `{}` were made to avoid. An occurrence under a defined function, a projection or an applied variable does not count, so no binder is implicit and never inferable. The rule reads the text of the signature, not what the checker did.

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

**A hole never runs.** A hole that runs can hide work, use a value used once that no line names, and become another value under a changed signature while the call reads the same. No systems language infers a value that runs: Rust has `_` in types and patterns only, Haskell's is a typed hole, and Scala's implicits and Haskell's dictionaries show the cost. Agda, Coq and Lean fill `_` anywhere, and there what runs is not the point. A token is no hole either: the search finds it by its address and never guesses (4.6). Rejected: a hole in the program filled by unification alone.

**`_` in a signature is a binder with no name.** A binder used more than once is declared, and a name in a type always refers to something declared. Rejected: implicit binders with no mark.

**A former with no positional argument is the type of some value of it.** A `Ref` names a layout, and the erased parameters of a type are no part of it: `Ref(Vec(T = u64))`. An element of a container needs the same type: without it every `Vec` inside a `Vec` of `Vec` would have the same `items`. Rejected: `T` by position, `Vec(T)`, an exception to this section, where the reader has to know which formers fall under it and the full form then repeats what `items` says; two `Ref` types being equal when their layouts are, when the full type is in the access.

**A parameter left out is reached by its name, so a parameter and a field never share one.** `held.items` and `held.len` are one kind of path, and a name that meant both would have two readings.

**Constructors omit type parameters.** Otherwise every `.Nil` needs its type.

**A constructor is `.name`, found in the type that is expected or matched; its full name is `Type.name`.** A bare name that is a constructor or a variable by what the type has is the rule Rust guards with a deny-by-default lint, and Lean 4.10's linter says "write '.nil' (with a dot) or 'List.nil'". Swift, Zig, Lean and Dart resolve `.name` in the expected type, and C# decided that target-typed member access always uses the leading `.`. Their troubles, looking through wrappers (Swift's `.none` on `Foo?`), static members (Zig's decl literals) and overloading, do not exist here: the type is the former exactly. Two types may share a constructor name, a constructor needs nothing in scope, and a misspelling is an unknown constructor, not a new variable. Rejected: the bare name resolved by the type; `.name` reaching anything but a constructor; `Type.name` as an error where `.name` resolves, which moving an expression into an untyped binding would turn on and off.

**Pattern unification, plus one step on stuck calls for erased unknowns: taken last, in source order, never undone.** `vec.lus` needs `append(left, right)` solved against a known `append`. Picking one solution among several is harmless where nothing runs. A fixed order gives one solution or one error that names the equation. Rejected: backtracking, which makes the result depend on the search; any order on which two checkers could disagree.

**An unknown in the program never takes that step, and is solved only by what holds where it stands.** Otherwise what runs depends on how an equation was spelled: where `b` is `a`, `?m = .Succ(a)` and `?m = .Succ(b)` are one equation inside the branch and two programs outside it. The elaborator makes such an unknown for every named argument before it checks it, so the rule does not depend on a hole that runs.

**A `match` and a `loop` whose type is unknown are checked after the other arguments.** They take their type from where they stand, as a constructor and a lambda do.

**An equation that waits to the end is "cannot infer", not a mismatch.** Nothing showed its sides different, and "mismatch" sends the writer to repair a type that may be right. "Cannot infer", with the waiting equations, says what to write: the argument by name.

**Two lambdas are the same when their binders are, and then their bodies.** The binders are the type. What changes what runs is compared; names, defaults and roles are how a call is written. Rejected: bodies only, which equates two functions of different types.

### 2.4 Inductive types

**One `type` construct.** Record, variant and empty are one, many or no constructors.

**A `type` has the class of its fields, and a mark before `type` states it.** Structure gives `Option(T)` the class of `T` without a word. A mark is for where structure is wrong: `0 type` for specification data over types in the program (`List`, `Lex`), `tracked type` for a token a module makes, `1 type` for a resource made of copyable data, `* type` for a tag that runs (`Dec`). A stuck application in a field counts as `1`, so a proposition over an abstract relation says `0 type`. A declared type has no body to read the class off, so it writes it.

**A field is held at the class its type and its holder give.** A mark is no function on a type: `Entry` holds `at: Ref(Node)`, which is in the program, and inside a `List(Entry)` of a header it is not. So one `List` serves specification data and a list of tokens, by the mark on the binder that holds it. With the class fixed by the type alone, a list of tokens would need a second list type in the library.

**For `Self` inside another former, polarity is computed for a `type`, and a declared former is positive in its `Type` parameters only.** Coq and Agda compute polarity for nested inductives, and Agda lets a postulate declare it (`POLARITY`); a declaration here is already an assumption, and for `Ref` it is true. `Self` in any other argument is refused: a shared handle whose content could be its own type could hold its own last share and strand its content.

**Inside a constructor only the parameters of the type are names.** The name of an index could only mean a hidden field of each constructor, and the language has no hidden fields. So a constructor of a type with an index writes its result type: with it omitted there would be nothing to put at the index.

**Constructors are separated by `,`.** A constructor is an entry of a list, as in the enums of Rust and Zig. Rejected: `;`, which makes the body of a `type` read as a block.

### 2.5 Functions

**A function type is `*` when the function runs, and `0` when it is erased or tracked.** A function value that runs is a code address and owns nothing (4.5), so `1 function` has nothing to use once, and `* function` is redundant. An erased or a tracked function is no code, so a value of it has no address.

**A result names what comes back.** "Parameters are taken, results are given back" is one rule for every value. A tuple that repeats the arguments costs nothing at the call: a token is found, so the call writes none of them. Rejected: a token that comes back unless said otherwise, as in Mezzo, which makes two regimes, a value is taken and a token comes back, so that a signature is read only by knowing which types are tokens, and consuming needs a new mark; the gain of Mezzo was measured on people, and a token not given back is a clean error that names it.

**A result with nothing to name is found, and the body has no value.** Every field of a result of class `tracked` is found, as a found binder is at a call, so a tuple written at the end of the body would have no entry.

**A function type carries the marks of its binders.** A mark changes what a call gives: `x: 0 u64` takes nothing where `x: u64` takes a word. Two lambdas are compared with their marks for the same reason (2.3).

**A `function` without `->` has no value.** A function that keeps what it takes, as `free_libc` does, has nothing to give back.

**Lambdas stay in code that runs.** Most of what a body uses is erased context: indices, invariants, facts. A named function restates them in its signature, and a lambda captures them for nothing.

**A lambda may mention a key.** A key has one value per copy of the definition, so nothing is captured. Refusing it makes `ord.less` unusable in a lambda, the case keys exist for.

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

**A branch is `pattern { stmt* }`.** Every other body is a block after a head. Rejected: `=>`, and a separator between branches.

**A catch-all that covers exactly one constructor is an error.** It hides a constructor added later, which OCaml's warning 4, C's `-Wswitch-enum`, Swift's `@unknown default` and Rust's `non_exhaustive_omitted_patterns` repair, and it is a second spelling of `.C(_, _) as whole`. For two or more it stays: it is the only way not to enumerate.

**A scrutinee is taken apart at the class it is held at; any other expression is bound first.** One rule for `match e`, `pattern = e;` and a path, and a catch-all does not compute the value twice.

**A `match` on a value in the program is a use of it, whatever its constructors.** A use is read off the class, as everywhere, so a resource with no field is ended by a `match` in its module, and a generic body counts a `match` on a `T` in the program once at every instance. Rule 5 of 1.3 is about values that are not in the program. Rejected: a `match` that reads nothing counted as no use, which drops a `1` value with no word.

**A constructor has one branch, and a nested pattern covers its type alone.** The core `match` stays the source `match`. Branches that overlap, `.Succ(.Zero)` and `.Succ(.Succ(k))`, need a pattern matrix, whose output is not what was written. Rejected: or-patterns and guards, for the same reason.

**A pattern takes its form from its constructor, and follows the order of the declaration.** It reads as a value is written (2.3), whatever class the value is held at. Rejected: free order.

**The branches of a `match` leave the same tokens, and the first that falls through says which.** The code after the `match` is checked once, so it has one set of tokens in scope. Where the contents differ the content is the `match` of the scrutinee over them, which a later `match` reads back: a term that splits only where a read needs a constructor, as 3.1 splits a `sub`. A token whose address is known only inside a branch could not be asked after it, so it leaves in the value of the branch. Rejected: the join of the branches as the only content, which loses what each path knows.

**A field left out of a pattern leaves the hypotheses of 3.1 only when 3.1 cannot read it, and always stays in the value.** A field whose type is no goal form is no hypothesis of 3.1, but 3.2 reads it by its path. A `tracked` field left out goes into scope instead: it is found by its type, and a path to it would name it for nothing (2.3). Rejected: dropping a field left out from the value too, which makes "left out" mean "kept" in one sentence and "dropped" in the next.

**A branch that never returns counts what it reads and is excused only what it leaves.** Control never gets past `abort`, so a value used once that the branch leaves is not lost. A read there runs, so it adds to the uses before it on the same path. Rejected: leaving it out of the count, which passes a `1` value used before the branch and again inside it, a double free on the way out.

### 2.7 Blocks

**`;` discards, and a block's last expression without `;` is its value.** It is Rust's rule. It gives a block worth nothing, and `{ .Zero }` for a one-expression branch. Rejected: "the last statement is the value" with a form for "no value", a second spelling of `;`; "no value" inferred from the expected type, `{ e; }` meaning two things.

**Pattern bindings, with and without `else`.** Most nesting comes from taking apart types with one constructor. Both are defined by `match`, so the core does not grow.

**A variable that flows into a binder is counted at the binder's class.** A call's result is a fresh value, so `n = spend(h)` counts `h` once. Rejected: a variable counted once at a binding whatever the binder's class, which launders `z: 1 u64` into a `*` by `y: u64 = z`.

**`x = e` creates, `mut path = e` writes, and nothing marks a binder mutable.** Rust marks the binder because `v.push(1)` hides a write. Nothing here hides one, so the mark is on every write. Rejected: `x = e;` for both, where `count = count + 1` in a branch makes a new `count` that the branch drops, with no error; shadowing, after which a write is mistaken for a binding; `let` and `let mut`, a second mark of what the write says; `:=`, which marks the birth only (2.15); `var`; `mut` on a binder; a `set` function, which cannot take a place.

**A local may hide a top-level name.** Otherwise every new definition of the prelude breaks every body with a local of that name. A top-level name is never written, so no write is mistaken.

**A write in a branch reaches the enclosing block, with its content known per path.** One rule for a local and for memory, and the tokens of the branches follow it (2.6). Rejected: a write to a local scoped to its branch, one statement meaning two things by where the cell lives.

**Order is textual.** A block runs its statements in the order they are written. An effect takes the `Host` and gives it back (4.2), so the types say the same order.

**A statement keeps its tokens.** A result gives back every token the call took and did not use (2.5). If a statement dropped them, every call would be a pattern binding that names tokens, which a later call finds by their type anyway.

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

**No `+` on a `Ref`.** An address is made by `.ref`, a field, an index and `slice` only, so each stays in its allocation. One past the end is allowed, as in C.

**The content is a value in the access, not a type.** A local is already a type and a transparent value. A cell in memory adds `.Uninit`, and the access says what the cell holds. Rejected: the content as the type, a singleton type.

**`Content(T)` is what a cell holds, and "cell" is the place.** It is Verus's `MemContents<T>` and CompCert's `mem_contents`. `.Uninit` is C's and Rust's word, and never a value in the program: `x = .Uninit` would drop a resource. Rejected: `Cell(T)` for the sum, one word for the place and what it holds; `Contents` and `Slot`; `()`, a third meaning; `empty`, a reserved word; `.Empty`, which reads as the type `Empty`.

**A constructor of `T` where a `Content(T)` is expected is read under `.Init`.** A value of `T` already is, and a constructor is looked up in the expected type, where `.Node` would be an unknown constructor of `Content`. Rejected: `.Init(.Node(item, next))` in every access, the one place a program would write `.Init`.

**A read asks any part, a write and a move the whole, and the access says what is left.** A part is enough to know what the cell holds, and nobody else can change it while a part is held away from them. A write and a move change the content, so they need every part. The class of the type says which a read is, as it says everywhere what a use is (1.1).

**Reading is knowing.** A read gives its value and the equation with the content. Taking the equation apart where the value is bound makes the value the content by conversion, so no later proof cites the read, and a type that speaks of the content speaks of the value read.

**A write gives a cell a value of its type, and never changes the type.** The type of a cell leaves out the erased value parameters (2.3), so a `Vec` of other `items` is a value of the same type, and the full type is in the access. Rejected: a write that changes the type of the cell when the layout stays, with a relation between layouts to check it.

**The cell an address points to is the step `.deref`, and `.ref` gives the address of a place.** A coercion cannot say whether `pp: Ref(Ref(T))` is the word or the content. A named step is OCaml's `contents`, Swift's `pointee`, Ada's `.all` and Kotlin/Native's `pointed`. `deref` is reserved, so it is never a field, and it goes with `ref`. Postfix composes with a path left to right, which Sethi wanted for C, in Ritchie's history of it. `.ref` only computes an address and touches no access, so it stands on a place only: what is no place has no address to give. Rejected: the coercion; `.val`, which collides with a field of the cell; `.*`, Zig's, which reads badly and puts the copyable mark in a path; a prefix `*`, the mark, which forces `->` and `(*p)[i]`; a prefix `deref`, which forces `(deref p).f`; a postfix `^`, Pascal's and Odin's, which is the prophecy of RustHorn and Creusot and the xor of C.

**A field or an index step goes through any number of `Ref`s.** A `Ref` has no fields, so `p.item` has one meaning, C's `p->item`, and one load. Go, Zig, Odin, Nim, Ada and Oberon imply one dereference. Any depth is safe here: `.deref` is reserved, so no field shadows it, and Rust's trouble with more is `Deref`, a user's function, a hidden call. `p[i]` is never an offset from `p`, because a `Ref` has no arithmetic, as in Zig and Go. `.deref` before a field is an error, so a path has one spelling.

**A local is a value, and gets an address only where `.ref` is taken.** A local with no address is held where the backend wants. The local whose address is taken is a cell like any other: its access is in scope, a callee writes through it, and the name reads what the callee left.

**The cell of a local ends at its `}`, with its access whole.** The frame goes there. An access that left would be a right to memory that is gone.

**A `Ref` may outlive its cell.** Nobody holds the access, so nothing reads or writes through it. Only the address leaves, and the clang in use takes the address of a dead slot through `musttail` and `ret`, at `-O0` and `-O2` on arm64.

**`Array(T, n)` and `Ref(T)` are two formers.** A cell, an array, an array of addresses and a local array compose with no special case. `alloc` and `alloc_array` are two names because the backend computes two sizes. Rejected: `[T; n]` as the type, where `[u64; 3]` is three types for a `List(Type)` and an array type for a `Type`; `Cells(T, n)`, which needs an elision of `[0]` for one cell and mixes "how many" with "how held"; `Array(T, 1) ≡ T`, a former that is not injective, so unification has two solutions; one `alloc` over `Array(U, nat(count))`, a size that reads a variable of the program, as C's variably modified types do, with a hidden read and an unchecked product.

**The content of an array is the list of the contents of its cells.** An array is filled and emptied one cell at a time, so its content says which cells are full, and a read or a write at an index leaves `update` in it. `.Uninit` for the whole array is the list of `.Uninit`, and the checker goes from one to the other, so `alloc_array` and `free_array` speak of the list and a local array of the whole. An access to it is cut by range and by cell where a range or a cell is asked (4.6).

**A `*` content is `.Uninit` where `.Uninit` is asked.** A `*` content may be forgotten, so `free` needs no write first. It is a step of the checker, never the equation `Eq(.Init(v), .Uninit)`, which would prove `Empty`.

**A record in a cell is forgotten field by field.** A record in a cell is its fields in cells, so `pop` of `chain.lus` frees a node with its `*` field `item` still in it. Rejected: reading `item` out first, a load that nothing uses.

**No third cell state.** `.Out`, for a cell taken out of an array, breaks `move_array`, which leaves its source `.Uninit` whatever it held: two holders of one cell. Taking a cell out is a cut of the access (4.6). Rejected with it: `calloc` as a way to have no `.Uninit`, since zero bytes are a value of few types, and a cell of a type of class `1` must still be empty to be freed.

**A `Ref(T)` is typed, and a record in a cell is its fields in cells.** `p.next` has to be one load, and not a read of the whole record, which would also have to be copyable. As a library it is one hand-written offset per record, a memory bug in the trusted base; VST (`field_at`) and RefinedC build it in for that reason. So the address of a field and the cut of an access by field are built in, and a new record adds no `extern`. The cost: `Ref` and `Array` are known by name, and field order is a commitment, as in C.

**A record may be invalid in the middle of a change.** A field is written while the others stand, and the record is checked where the whole is asked: in a cell, where its access is mended, and in a local, where it is used whole. Rejected: a write that has to leave every later field well typed, after which a change of two fields that depend on each other takes the record apart and builds it again.

**A token inside a shared content comes out at its part, and only when it has one.** The tokens of a `Vec` are used by following the written path, with the part of the outer access: a reader of the `Vec` reads its buffer. A token with no part cannot be cut, so below 1 it stays in: two holders of a part of the cell would each hold it.

**No record update form.** `mut v.field = e;` followed by `v` says the same, with no special rule for a listed field that is used once.

**Field paths, with usage counted per path.** A record is its fields, so what is used once is counted field by field. Otherwise most of `vec.lus` is taking a record apart and building it again to touch one field.

**The core has projection, and no eta rule for records.** A type has no block to bind fields in, and a binding changes what the checker knows of `v` where a read should not. Rejected: eta in conversion, a rule of the trusted core that saves a pattern binding, which says what the program relies on.

**`Part` is the positive rationals.** Rejected: a tree of halves, which cannot say a third, and cannot scale a token held inside a shared value, which is a product. The cost is a second sort in the trusted arithmetic of 3.1, and it is taken. `m/n` is one literal, so a part stands in a type, where no operator does (2.12).

**`address` exposes nothing, and `from_exposed` is the only way from a number to an address.** A number says nothing of the allocation, so it gives no address back unless the allocation was exposed. `address` is `ptrtoaddr`, which is in LLVM 22; the clang in use has not got it, and `ptrtoint` there is the same number and only tells LLVM more than it needs. `expose` takes the access because it is no function of its argument (1.3). Rejected: `address(...)` as the way to copy only the address, when a `Ref` is the address already.

**`with_address` owes that the number is not zero.** `with_address(at, 0)` would make a null `Ref`, and `Option(Ref(T))` uses zero for `.None`.

**A value in a cell is its bytes, and there is no union type.** A cast and a union are one move: an access to a cell seen as an access to its bytes, and back when the bytes are a value of the type. An integer read from the bytes of an address is its number and exposes nothing, and no number is `Valid` at a `Ref`, so the way from a number to an address stays `with_address` and `from_exposed`. The clang in use has no byte type, so bytes move by `memcpy`, and an integer over the bytes of an address is a plain load. What stays trusted is the table of layouts, the order of bytes, what LLVM says of `load`, `store`, `memcpy` and `freeze`, and IEEE-754 (0).

### 2.11 Literals

**Literals are typed by expectation, and `nat(literal)` reduces.** No `zero_u64`, no `nat_zero`, and none of their casts.

**`Nat` is kept in binary by the checker.** Decided arithmetic needs it, and `pow2(64)` computes to a literal and is not an extern.

**One integer type for each width and sign, and no implicit conversion.** Bytes need `u8`. C's promotions are a known source of bugs, and Zig, Rust, Austral and Verus have none (2.12).

**`-` before a number is part of the literal, and there is no unary minus.** A negative constant is then a value form and owes nothing. The negation of a variable is a difference, `0 - x`, and owes that it fits as any difference does: the least value of a signed type has no negation.

**`[a, b]` and `[e; n]` are typed by the expected type, and `[e; n]` needs `e` copyable or `.Uninit`.** One literal serves `List` and `Array`, as a number serves `Nat` and `u64`. `n` copies of a value of class `1` would be `n` copies of one resource.

**A string literal is a `Ref(Str)` with its `Frozen`.** It is static data read in place. Nobody holds its whole access, so nobody writes or frees it, and the fact says so to every reader (4.6).

### 2.12 Operators

**Operators for machine integers only, fixed table.** An operator is one instruction and never a hidden call. `+` compiles only with a proof that it fits.

**An operator in a block's tail expression is hoisted after the block's statements.** Its equation stays in scope where the names it mentions are. A block with no statement is transparent, so `{ upper - lower } / 2` leaves its equation for the rest of the statement, where a measure reads it.

**Integers: an operator takes the width of its operands, `Int` in the prelude, wrapping by name, `*` for the product.** C's promotions are a known source of bugs, and Zig, Rust, Austral and Verus have none. Wrapping is rare, so it is `add_wrap`. The mark is a prefix, so `*` between two operands is not confused with it. `/` and `%` by a literal stay decided; a product of two variables takes a proof or `mul_checked`, as Verus turns nonlinear arithmetic off by default.

**`==` on two addresses compares their numbers, and never gives `Eq(a, b)`.** Two addresses of two allocations are never equal, whatever their numbers (2.10), so equal numbers do not make two addresses one.

### 2.13 Tuple types

**Tuple types replace the pair types of a library.** `Pair`, `Sigma`, `Exists`, `Refined` and `Pack` are one idea written five times, with predicates as lambdas, in the signatures a person reads.

**A tuple type is a list of binders in parentheses, with no keyword.** A parameter list is a telescope, and `:` against `=` tells the type from the value. Rejected: a word `tuple`; a `type` with a field list, which reads as nominal.

**A field mentions an earlier field bare.** As a parameter and a constructor field do. A field may hide an outer name, and renaming a structural field costs nothing. Rejected: a self name; in the 21 tuple types of the library that had one, the hazard never occurred.

**A tuple type has the class its fields give.** It is a `type` with one constructor (2.4), so it needs no tag, and the two answers of 1.1 are read off its fields.

**A tuple value and a tuple pattern follow the class of the tuple type.** As every call does (2.3).

**A some-type is a tuple type.** The parameters left out and the value are a tuple, packing is building it, and going through to the value is a projection. So the core gains nothing for it.

**`{ e }` groups, and `(e)` in a value is an error.** `(` opens a list and nothing else. Rejected: `(e)` as grouping, which Rust has beside `{ e }`, a third reading of `(`.

**A tuple pattern of one entry, `(name)`, binds the field of that name.** A call most often gives one value in the program beside tokens and facts that are found, so the pattern of one field is the common one, and `(got = found)` makes the writer invent a second name for it. Nothing groups in a pattern, so `(name)` there has one reading. Rejected: keeping `(name)` an error in a pattern because `(e)` is one in a value.

**A tuple of one field exists, and its value is written by name.** Code that builds tuple types from a `List(Type)` trips at one otherwise: Haskell added `Solo` (base 4.15) for generic code and Template Haskell, Rust has `(T,)`, with trait impls over tuples that start at one, and Python `(x,)`. A named field does not touch grouping. Rejected: no tuple of one; `(x: T)` equal to `T`, two spellings of one type, which is also why `()` stays out.

**A tuple value where a type is expected says to name the fields.** `(u64, u64)` is a tuple of two types and never a type. A writer who comes from Rust needs the repair, so the message gives it.

**No unnamed tuple fields, no `()` for `Unit`, no `in` clause on `match`.** Two spellings of one type; a production for one line of prelude; indices are unified.

### 2.14 `loop`

**`loop` is a function called where it is written; the back edge is a call.** With no SMT solver the new proofs are passed by hand, and an argument list is where they go. It is what the backend builds, a block with parameters, and of its two forms the one ATS recommends.

**A loop is a counted callee wherever it stands.** Rejected: an erased callee in an erased position, so that moving a loop into a proof rewrites every `self`.

**A loop captures a token it leaves as it found it, and a token that changes is a state.** A loop invariant is the rule that weighs most on a writer. VeriFast, Pulse and Viper frame by themselves what the loop invariant does not cite. CN and Verus have the writer repeat it, and CN documents the confusing errors that follow. So only what changes is written, and it is written where every other invariant is: in the type of a state.

**A state is taken, and leaves the loop only in its value.** A state is a parameter, and parameters are taken (2.5). A token that the loop changed is then in the type of its value, where the code after the loop reads what it holds.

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

**A closed computation without `const` is an error.** Otherwise an edit from `crc_step(crc = 255)` to `crc_step(crc = input)` moves work from the checker to the machine with no word; with `const` it is an error at the binding, "stuck at `input`". The writer chooses: `const`, an input, or the literal. A call that nothing could compute, of an extern with no equation or of a definition that may not end, runs as written. Rejected: folding in silence, the cliff of Zig's inferred "comptime-known"; running it as written, an `add` nobody asked for, and no rule for the top level, where nothing runs; `!` on a call that runs, a mark on every call; `'` on a name that depends on a parameter, a mark per mention, or at the declaration a mark on the common case; `:=` for a binding that runs, which cannot mark a parameter.

**`const` on what adds nothing is an error.** One spelling, as for a mark (2.1).

**`.ref` of a constant is the address of its value in read-only static data, with its `Frozen`.** A table as an immediate is copied at each mention; its address puts it in static data once. Nobody holds the whole access to it, so it is never written or freed, as Rust's `'static` and Mojo's `StaticConstantOrigin`, and the fact says so to every reader (4.6). It is `.ref`, the one way to take an address (2.10), on any constant, so every value form is emitted.

**A key, `name: const T`, is `const` read from the other side.** "What I receive is closed" lets the body treat it as known, match on it and use it as an immediate, and honoring that means one body per value, as `T: Type` already has. Rust's const generics and Zig's `comptime` parameters are this. A key that takes many values is an input, and costs code size, which the signature shows. Rejected: a key inferred from the body, so that a body change breaks callers; a key read off the signature by a rule, implicit where the word costs nothing.

**A key's argument is computed, not only closed.** A closed term that is stuck has no value to compile for, and with a key of class `1` it spends a token at the call and again after it. Rejected: closedness alone.

**A `const` over a key is computed per copy.** In the generic body a key has no value yet, and each copy has one. Rejected: refusing `const { n / 2 }` over a key `n`, which makes a key useless to compute with.

**What the checker evaluates is read off signatures, and the externs of `machine.lus` reduce on literals.** Only an extern with no equation and a definition that may not end stop a body. Go and Ada compute constants exactly and refuse overflow; here overflow is the decided obligation it is when the program runs, and a checked form carries its refutation in `.Error`, so it needs no rule. Rejected: refusing an extern over plain data that has no equation, "give it a `Host`", a false capability on a pure C function.

**The checker has memory of its own, and runs there the calls that are no terms.** Otherwise no `const` builds a table through a `Vec`, or runs an allocator written in Luminus. C++20 opened the same door (P0784) with the rule that every allocation is freed before the evaluation ends, "transient", which counting the tokens gives here for nothing. It has the target's layouts, so that what is computed is what would run. The number of an address is stuck, since the program that runs never has it, as C++ refuses `reinterpret_cast` in a constant. Rejected: no memory under `const`; an allocation that survives into the program, C++'s non-transient allocation (P1974), left pending.

**A constant may change, in the checker, on a path the checker decides.** `□A → □A` breaks nothing; it is Zig's `comptime var`. In a branch of a `match` on a value of the program the constant after the join would depend on the input, which Zig refuses as "store to comptime variable depends on runtime condition". Rejected: constants that never change; a constant inferred from a value form, which makes `count = 0; mut count = count + input` an error.

**A function whose result is `const` runs in the checker at every call.** A helper that only computes says so in its signature, as C++'s `consteval` and a Zig function whose return type exists only at compile time. The stage is read off the result, never off the body. Only its result reaches the program, so its binders may be addresses and tokens of the checker's memory. Rejected: a word such as `comptime fn`.

**`memory.static` runs in the checker.** The top level stays the checker's (2.2), and the value a cell of static memory starts with is computed, as every value at the top level is.

**A materialized value holds no token.** It is pasted into every place it stands, the `!` of linear logic, and a copied token is a resource from nothing (LUS2031). A constant of class `1` with no token is allowed, fresh at each mention: its copy duplicates nothing that exists. Inside what the checker runs nothing is copied, and a token is fine.

**`0` does not change.** `const` is not looked at in a type or a proof, and a mention of a `const` value does not make a definition erased.

**Other precedents.** Rust's `const` is inlined and has no address, unlike `static`. Zig's `const` is comptime-known, and Zig has no code before `main`. C 6.6 and C23 `constexpr` evaluate during translation. Go's untyped constants have arbitrary precision, and Ada's static expressions are "evaluated at compile time, exactly". Lean's kernel reduces a definition.

## 3. Proofs

**Lemmas are proved, not assumed.** An unproved lemma is a declaration in disguise.

**A hole of a function type to a proposition is decided under its parameters.** A lambda around `_` says nothing the type does not, and the parameters are hypotheses like any in scope.

**`Empty` is a goal form, and its certificate refutes the hypotheses alone.** The goal has no atoms. Rejected: `match _ { }` for an impossible branch, which needs a rule of its own for the scrutinee.

### 3.1 Decided arithmetic

**The checker decides linear arithmetic; nothing else is automated.** Bounds and overflow are most of what machine code proves, and the fragment is decidable: a proof or a counterexample, never a timeout. It is erased, so it hides nothing that runs.

**The arithmetic procedure emits a certificate, and a small checker verifies it.** A certificate is sums, divisions and case splits over big integers, and needs no unary derivation about `2^64`, which cannot be written down. The search is thousands of lines and the certificate checker a page, so the trusted part shrinks by that much, as in Rocq's `lia`. Rejected: trusting the whole procedure.

**Parts are a second sort, linear arithmetic over the rationals.** A part is a rational (2.10), and a token held inside a shared value has the product of two parts. Over the rationals the procedure is complete with no rounding, so a certificate there has no rounding step, and one that rounds a rational is refused. A product of two parts that are not literals is one unknown, as a product of two integers is outside the fragment. The cost is a second sort in the trusted checker of certificates, and it is taken.

**`Int` is read as `Nat` is.** A signed word has a value below zero, so its specification is an integer with no "at least zero". `pow2(w)` is a closed number, so the bound of every width is a literal to the procedure.

**A decided proof is written `_`.** `_` already means "the checker finds it", operators ask for these proofs with no word, and one spelling covers a later procedure for `List`. Rejected: a keyword `arith`.

**A fact matched by `_`, or left out, stays a hypothesis.** Operators already leave facts with no name. Rejected: dropping it, a trap, since `.Yes(_)` is what one writes for "I will not use this", and the arithmetic needs the fact; dropping it as a knob on the cost, when the knob is a lemma.

**The index equation and the `Eq` of a branch are hypotheses.** 3.1 is what refutes an impossible branch.

**`nat_inj` is assumed, and `Not(Eq(a, b))` is read as numbers.** It is true of the machine and cannot be proved, since the integer types and `nat` are declared. Without it the `.No` branch of `==` tells the arithmetic nothing.

**A `decided` term is equal to any other with the same goal.** Otherwise two reads of one index differ by which certificate was found, and nothing tells two proofs of a fact about numbers apart. It is not `Prop`: a proof written by hand is still compared as a term.

**The cost of `sub` is stated, and the language sets no limit on it.** Each truncated `sub` is a case split, and a limit on splits would be a third outcome beside the proof and the counterexample. Lazy splits and setting aside unrelated hypotheses keep the goals small, and the repair of a slow one is visible: fewer hypotheses in scope, or a lemma. The compiler has a budget of work, and a hole past it is LUS9003: a limit of the compiler, which says nothing about the program and is no outcome of the procedure.

**`Full` is a goal form.** A read asks it with no word, as an operator asks that its result fits. It is decided by the steps of the contents, so what makes a cell readable is the same term the core checks.

**A step of the content of an array carries the fact it decided.** `nth` takes the proof that the index is in range. `take` and `drop` have steps too, because a cut by range and `resize_array` state contents with them.

**`length(take(n, c))` is `n` when `n` is at most the length of `c`.** Rejected: `Lt`, which refuses the cut of a full block at `len` in `grow`.

### 3.2 Decided equality

**Equalities are decided by congruence closure and emit a term.** Chains of `trans`, `sym` and `cong` are the longest proofs of `vec.lus` without it, and language models do worst where every step is an explicit proof term: on the same tasks, 27% in Lean, 44% in Verus and 82% in Dafny (Bursuc et al., 2025). Verus has a solver and sits in the middle, so automation is not the whole story, but the routine steps are where it helps. The closure is decidable, complete for ground equations, and checked by the core. Rejected: a normalizer with `List` rules, a rule set to choose, to keep confluent, and that can be wrong.

**Congruence only at positions that nothing depends on.** Elsewhere `cong` needs an equality between values of two types: a second equality, its lemmas and uniqueness of identity proofs in the core, the price Lean pays. A lemma per function covers it, `nth_same`.

**No congruence under a call that is no term.** Two calls of `alloc` with equal arguments give two addresses (1.3), and a closure that equated them would hold two whole accesses of one address.

**One normalization step for the content of an array, the exception to "no rule about `List`".** It is McCarthy's read-over-write, which every verifier decides by a case on `i = j`; without it every store needs one lemma per earlier store. The lists are the checker's own, the step asks 3.1 as the closure already does, and each step is a lemma of the prelude, so only the length of an array is trusted. The step decides whether a cell may be read and leaves its value stuck on an undecided index, so a swap needs no `match i == j`. Each undecided split doubles the work, so more than eight in one content is LUS9006: a limit of the compiler that says nothing about the program, that a lemma or a test repairs, and that is not a third outcome of 3.1.

**"The same address" is proved, and so is "apart".** Guessing apart lets a holder of a part see a write. Guessing the same refuses a swap that the arithmetic proves safe. So an address that is neither is an error with the counterexample. Rejected: comparing addresses by conversion only, with a fact used by taking it apart by hand; it is why the checker decides such a goal where the statement stands (4.6).

### 3.3 No size

**Whether a `type` needs a tag is decided by unifying the results of its constructors.** That constructors must not unify is what tells `Dec`, which needs its tag, from a proof with two shapes. The class of a `type` used once rests on it (1.3).

**`NoSize` is a judgment the checker decides, and a sort says it of a type variable.** A hole puts the error where the fact is demanded, and adds no construct. A generic declaration cannot name the one type its content has, so it says `P: tracked Type`, with no proof to pass (1.3).

**Class and size are two things.** The class says whether a value is in the program and whether it is counted, and the size is layout: `Unit` is `*` and has no size; `u64` is `*` and has one.

**`Self` is the former at the same type parameters.** Rejected: any application of the former, which makes `Box(Box(u64))` sizeless, though the inner `u64` is in the program. Value parameters and indices are left free: a size cannot depend on an erased value, and comparing them makes the walk over a type with indices never end.

### 3.4 Equal types

**A mismatch between equal types is closed by the checker.** Only where there was an error, by decided procedures, on erased arguments: nothing that runs is affected, and failure is the old error plus the equation. It removes the casts whose target type is already written.

**An inserted cast goes one position at a time, and stops where a family is not a type.** Choosing which occurrences to abstract is higher-order and has no best answer. One position at a time has one answer.

**`Ref` and `Array` are injective.** Unification takes them apart like any former (2.10).

### 3.5 `Valid`

**`Valid` is a judgment on a type, decided as `NoSize` is.** Whether bytes are a value depends on the layout of the type and on nothing the program proves, so the checker reads it off the type, and the error is where the bytes are turned into a value.

**No number is `Valid` at a `Ref`, and the bytes of an address are `Valid` at an integer.** From an address to a number through bytes gives the number and exposes nothing. The other way a number says nothing of the allocation: `with_address` or `from_exposed` is used (2.10).

### 3.6 Depth

**The level of an invariant is above the depth of its content, and the checker computes the depth.** Levels keep an invariant from holding itself. PulseCore has this scheme, mechanized; what it gives up is an invariant that holds one of its own level. Verus avoids the paradox by having no closure in erased code. A `Trade` is one, so it counts in the depth. Rejected: a level written by hand, with the rule of one more for each nesting.

## 4. Resources

### 4.1 Private constructors

**A private constructor is what keeps a resource one.** `Fd = 1 type { Fd(raw: u64) }` with a public constructor is made from any `u64`.

**A `*` mark on a type with a `1` field is an error at the declaration.** So a resource field cannot be made copyable by mistake. At a construction site the error is far from its cause.

### 4.2 Tokens and capabilities

**`Host` is the root capability, lent and never threaded.** It marks what touches the world: a signature that takes no capability is one the checker may evaluate. Rejected: a token threaded from line to line, when the block gives the order, classes close the hole it closed, a resource from nothing, and no mark is inferred for it to guard.

**The name `Host`.** It is the word of WebAssembly and bare metal for what gives a program memory, I/O, time and the way out. Rejected: `World`, Clean's and GHC's `State# RealWorld`, which reads as a game, and "a heap opened from the world" explains nothing; `Io`, after Zig, one branch, so that `open_heap(io)` is memory from I/O, or memory is a second root in a `main` that grows with every capability; `Os`, false on a target with no system; `Env`, the environment variables; `System` and `Process`, which read worse in a call.

**One root, and branches.** Memory comes from the environment as I/O does: `mmap`, or a region on bare metal. A branch says less than "I do anything": `vec.lus` takes an allocator's state and never the root, so a data structure is pure to all reasoning but that about memory. Whether a signature names a console or a clock is the same choice, made per capability. Zig's one `Io` and Austral's `FileSystem` and `Network` from a root are both this shape.

**`Heap` is the state of the `malloc` allocator.** A data-structure library depends on it and not on effects. Another allocator's state opens from what it is built on.

**Nothing drops an owned value, so nothing leaks.** The two ways around are visible in the source: an `unbounded` loop, and `abort`.

**An array is freed by `free_array`, and `resize` gives the block back when it cannot.** `Eq(ptr.deref, .Uninit)` does not type on an array, and the backend lowers both to `free`. When `realloc` fails the block stays where it was, and the caller decides. Rejected: one `free` for both; a bare `Ptr` on failure, which loses what the block holds.

**The allocator's identity is in the type of a `Ptr`.** "Freed with the wrong allocator" is a type error, across the FFI too. Rust's `Box<T, A>` checks it; Zig, which passes the allocator at runtime, does not. The cost is an erased index on every structure that holds a `Ptr`, and the default `heap` keeps `Ptr(T)` short.

**C's memory is identities, not allocators.** An `alloc` for `libc` would always say `.None`. Rejected: `libc` and `files` as instances of `Allocator`.

**`alloca` is one extern, and `stack` is not an allocator.** A local `Array(T, n)` needs `n` known, because the frame does; `alloca` is C99's variable-length array, the one cell that dies without a call. Rust has no stable `alloca` and Linux removed every VLA, for stack overflow without warning; no stack bound is promised here outside recursion. It never leaves its frame, and the frame never grows in a loop. Rejected: `Stack` as an `Allocator`, which would lie about `free` and `.None`.

**`puts` has no result.** There is no `i32` yet.

**A thread gets a `Host` of its own.** Its body runs after the call returned, and the result of `spawn` does not cite the parent's reader, so the body cannot hold it. What a thread may do is what `main` may. Between two `Host`s there is no order until a `join`, a mutex or a channel gives one; Iris's `spawn` and `join` are this. Rejected: a smaller type for what a thread may do, a list of what it may not, which nobody has.

**A runtime is a trait, and a task is a state and a step.** Who runs tasks is a library choice (Zig's `Io`, Rust's executors, Embassy): OS threads, an event loop over io_uring, an interrupt loop on a microcontroller. An event loop cannot run a function, which does not suspend, so the shape every runtime runs is a state and a `step`: Rust's `poll` written by hand, the sans-I/O protocol, the protothread. The frame is a type the writer wrote, and it never moves, so nothing like `Pin` exists. A handle and an operation in flight are `1`, consumed by `join` or `cancel`, so "must await" is no convention, and nothing is cancelled by a drop, the source of Rust's cancel-safety bugs. No safety depends on a destructor, and nothing allocates in the machinery, as `Waker`, `swift_task_alloc`, Kotlin's continuation and OCaml's fibers do. What is given up is `await` inside a function. Rejected: `async`/`await` (Rust, Kotlin, Swift), with a hidden frame, `Pin` and cancellation by drop; stackful coroutines and green threads (Go, OCaml 5, Zig's evented backend), with a runtime, moving stacks and a stack switch per foreign call; an identity index on `Runtime`, when the instance is a key.

### 4.3 Copyable data

**A value is copyable when its type is `*`.** `T: * Type` says it once. Rejected: `Copy(T)` passed by hand (1.1).

### 4.4 Returning a token with a result

**A lent state gives nothing back, so a result is only what is new.** Rejected: the token threaded through every result, a tuple that repeats the arguments.

**A fact rides next to its value in a tuple with a `0` field.** It erases to the value, and the caller reads the equation where it reads the value. An owned state that changes is returned there too: a `pop` returns the rest of the stack.

### 4.5 Lambdas

**A lambda captures erased variables only, and what it needs at runtime is explicit state.** So a function value is a code address, always. A runtime capture is a struct that nothing in the text names, with a type of its own that monomorphization copies a callee for, and a rule against building one at every turn of a recursion. State goes in as a record and a function that takes it, as a `fold` would take it, and the call says where it goes. A lambda captures no lend, for the same reason. Rejected: runtime captures, and `1 function` for a lambda that owns one; `1` as the default class of a function type.

**No function that runs a lambda "maybe".** In Rust, `cached.unwrap_or_else(move || convert(buffer))` drops the closure on the `Some` path and a destructor frees `buffer`: a conditional call written nowhere. Here the choice is a `match` at the use site.

### 4.6 Lends

**Two words, `ref` to read and `mut` to write, at the call and on the type.** A C function that writes through a pointer, `void fill(size_t, uint64_t *, uint64_t)`, needs a true declaration: `(buf: Ptr) -> Ptr` claims a result C does not give, and `(buf: Ptr)` consumes the caller's buffer. It is a cell of the caller's, written by the callee and kept by the caller. Then the call says which lend it makes, or `f(x)` may or may not change `x`, the C++ reference problem; Rust writes `&mut x`, C# `ref x`, Hylo `&x`. A writer passed bare hides nothing: its declared type says it. Rejected: one `&` to read with consume-and-return as the only write, which has no `extern` form; `&` on the name of a binder, `&heap: Heap`, which leaves a stored reader with no type; a write through an erased existential, a change nobody declared; `&mut` as a type; `A -> B` and `&A -> B` as an in-out type, with nothing at the call.

**`ref` and `mut` are forms of the language, and so are their types; `Ptr` is a former of the library.** They need the place of `x`, and a function receives a value: `&x` is a form in C, Rust and Zig too. Their types take a place as the operand, which no applied former can (2.1). `Ptr` is a word an allocator gave, known as `u64` is. Rejected: `ref` and `mut` as ordinary functions.

**No lend on a temporary.** It has no owner after the call, and no destructor ends it, as Rust's does at the end of the statement.

**A doubled prefix, `ref ref e` or `mut mut e`, and `mut r.deref` of a reader are errors.** The inner lend is no cell. A lend of a lend is of the variable (2.10).

**The type of a lend names its cell, and one rule reads the types.** The cell is an erased index: Oxide's provenance, and Mojo's origins, `ref[origin]`, which Mojo requires in a result. A type as the operand is any cell of that content, found at the call, as Rust elides a lifetime; a place may be computed or chosen by a `match`, so a lend may be conditional. The rule is one question at every use: on this path, does a live value's type cite an overlapping cell? A type cites every cell its free variables can carry, so a record that holds a lend keeps the cell lent. Asked per path, it accepts what NLL accepts. A cell never comes from a number, so no arithmetic makes two cells one, and 3.1 or a proof decides overlap by index. Rejected: a borrow checker with regions and lifetimes, `&T` with a region; a lend that lives only during the call, which stores and returns nothing; "alive in every branch of a statement"; a reader count on the owner, `out = k` or `out(x)`, and `&(n) X`; fractions, a tree of halves with `halve` and `rejoin`, or a fixed denominator `2^64`, a count by another name and an index on every memory type.

**A result names its cell, and nothing of a signature is read off a body.** A cell read off the body makes a body change a signature change. Rust's elision reads the signature only, for that reason (RFC 141), and RFC 2115 deprecated the lifetimes it hid in paths. `Ref Const T` names none: static data has no owner. Rejected: a lend result only from a function with one lend parameter, which forbids a part of one of two arguments, and a choice between two; the cell inferred from the body.

**`Mut e -> U` says the type it leaves, and the promise is kept where the lend ends.** A `Vec` that is set has another `items`, and the caller learns it from the signature: `!T >> U` of ATS, and L3's strong update. The promise is not tied to one function's result, so a lend type stands in any position. `U` may depend on the arguments, on the result, and on the content the cell ends with, RustHorn's prophecy. The layout stays, because the cell is the caller's. Rejected: `Mut T -> U` on a parameter only; `U` read off the body; a way to say "this parameter comes back", when a lent cell never leaves: a list after the parameters, entries in the result, a body that gives them back, a call that rebinds its argument, an in-out mode.

**`1 Ref T` is allowed.** `1` before a `*` type counts the value once, as `1 u64` does: the binder uses the reader once. Rejected: refusing it as redundant, which a `1` is only before a type of class `1`.

**A lend is not counted.** A reader is mentioned at every read, handed on, and dies unused; none of that is "exactly once", and the tables of 1.1 have no row for "dies". The rule above protects the owner. So a reader is copied like a `*` value, which a comparator reading through a `Ref Vec` in a loop needs, and a writer is unique. Rejected: a lend of class `1`.

**A lend into the same value goes through a `Ptr`.** The allocation does not move when the record does, so a parser moves whole with its cursor, and only the lend field blocks the buffer. Rejected: a lend of a field held inline, which a move leaves pointing at the old place, unless the record is built in a heap cell and never moved; `Pin`, Rust's promise of that.

**The owner does not move while a lend lives.** A moved local is another cell. Rust refuses it, E0505, for a `Box` too, since the receiver could free it. Rejected: a `Ptr` that moves with readers out.

**A lend dies after the last statement that mentions it, on each path.** Finding it is a scan for the name, not an analysis. Rejected: a lend that lives to the `}`, which Rust had in 2015 and removed with NLL.

**A lend of a local does not leave its frame.** A body-local is a new cell each turn, and a tail call reuses the frame.

**A lend given to a thread comes back in its result.** `Thread(T)` is all the parent sees of the body, and it cites the cell until `join` gives it back.

**Two limits are accepted.** No view types, which lend some fields of a record and not others: a function takes the part it needs. Two writers at indices the checker cannot separate need a proof.

### 4.7 Traits and instances

**A trait is a record, an instance is a value of it, and the call says which.** Coq, Agda and Lean do the same and add the search, which is a function nobody wrote down, as `for` is (2.14). Without it there is no coherence rule and no orphan rule, two instances of `Ord(u64)` coexist, and nothing like `<T as Trait>::f` is needed. The price is one argument per constraint; found fields keep an instance short. Rejected: `T: Ord` for `T: Type, ord: Const Ord(T)`, which gives a proof parameter no name for the instance's relation, `Sorted(ord.less, items)`; instances found by a naming convention.

**The instance is a key, so a call through it is direct.** A call through a field is indirect unless the optimizer sees the target. Rust promises the direct call by monomorphizing on the `impl`; here the signature does, by `Const`, and without it the instance is chosen at runtime. Rejected: a rule on the argument, "a named definition gives the callee an instance of its own", decided at the call site.

**A relation field writes `-> 0 Type`.** A stuck application counts as `1` (1.1), so `less(a, b)` would be an owned value, and `Ord`, `Sorted`, `Acc` and `Lex` would carry one.

**`A: 0 Allocator(id)` where the allocator is only named, `A: Const Allocator(id)` where it is called.** `Allocator` is `*`, so a bare `A` is a record of addresses passed at every call. `get` and `push` only mention `A` in types and need no value of it. `new`, `grow` and `free` call through it, and need the direct call and the layout of `A.State`, which only a key gives.

**The identity is an erased index of the trait.** A `Ptr` has to name the instance that frees it, and a field's type cannot mention the record being built: a `type` is a telescope, and `self` names a function or a loop, not a value. A `Region` is never constructed: it comes fresh from an extern or as a declared constant, so two allocators never unify. Rejected: allocators by region alone, `Heap(region)`, which names an allocator and not its code, so a pool and `malloc` could not differ; `Ptr(X, self)`, the instance as its own index; the allocator as a runtime value, as in Zig, freed by the wrong one.

**An arena is not an instance; it hands out lends.** Pieces as `Ptr`s are `1` values with no consumer, and a `close` that ignored them frees under live pieces. As lends they cite the block, and 4.6 refuses the `close`. An arena that takes pieces back is a real allocator, and pays for it; Rust's `bumpalo` takes only types with no destructor, "only `*`" here. Rejected: an arena as an `Allocator`; a copyable `Ptr` into one, two copies writing one cell, so that the content the checker keeps goes false.

**An instance is named `of_<type>`.** `pub u64: Ord(u64)` would hide the type `u64` in its own signature (2.9).

**`malloc` is in `memory.lus`.** `Region`, `Allocator`, `Ptr` and `malloc` depend on each other in that order.

## 5. Compilation

**Erasure is sound by two known arguments, and both rest on the externs.** A function over an erased argument is constant in it, the non-interference theorem of Theocharis and Brady, which covers rules 1 to 4 of 1.3. Rule 5 is the singleton elimination of Coq's extraction: the one constructor that fits is the only value there can be, so the `match` has nothing to look at, and with none the code is unreachable. Both need the erased context to be consistent, so the types of the externs have to be true of the machine, all together (2.2).

**A function value is a code address; a call through a key is direct.** The C trade: what you read is what runs, and the optimizer removes an indirection it can see. A key promises it where the writer asks (2.15, 4.7). Rejected: placement rules in the style of Futhark, more language than the gain is worth.

**The backend's table only says which externs are instructions.** "`+` is one instruction" and "an extern is an external symbol" cannot both hold without it, and an instruction is what the backend knows how to emit. The rest is in the source: a `0 function` produces nothing, and any other extern is a C symbol.

**A declared type the backend does not know has no size, and a type with a size is defined.** A token and an opaque C type are the same thing: no byte of it is the program's. A C struct that crosses by value is a `type` with the same fields in the same order, because the layout is the C struct of the target. An opaque type is held behind a `Ptr`, and the C side owns the memory; returned by value it is a false prototype, like `puts` declared without `text`, and the prototype is part of what an `extern` asserts. Rejected: an error on an unknown declared type, which catches one false prototype and makes every token need a second word.

**`Str` is the bytes of a string.** It has no size of its own, so it is held behind `Ref` or `Ptr`: `Ref Str` is `const char *`, and `Ptr(Str, libc)` is what `strdup` returns and `free_libc` takes back. Rejected: `Str` as the address, a `*` word, which cannot say who frees a string.

**The C prototype of a lend is a pointer.** So a C function that writes through a pointer has a true prototype (4.6).

**Every runtime binder has a layout that erased values cannot change.** Without it "`cast` compiles to its argument" does not follow: a type computed by `match` on an erased `Nat` has two sizes.

**Layout is the C struct of the target, padding included.** `p.field` is an offset, and an `extern` symbol reads the same bytes.

**A `Type` field forbids a layout only where a runtime field's type mentions it.** The rule guards that a layout never depends on an erased value. A `Type` field that no runtime field mentions changes nothing about the bytes, so `Tagged(T: Type, n: u64)` is one word. Rejected: "any `Type` field", which refuses it for no gain.

**A type that holds itself by value in a runtime field has no layout.** `List(T)` and `Nat` are specification, not data: a linked structure at runtime holds the address of its next node, and a count is a `u64`. A layout for them would need a hidden pointer or a hidden allocation, which the language never makes. The checker accepts a loop over a `List` state and `lus build` refuses it, LUS6002: rules about types and rules about memory stay apart.

**A type that holds itself at a larger type has no layout either.** `Nest(T)` holding `Nest(Pair(T))` is finite at each `T`, and its layout never ends. The test mirrors that of polymorphic recursion: the former met again at a `Type` argument that strictly contains the earlier one. An index that grows and ends, `Down(k)`, is not refused.

**Polymorphic recursion is LUS6004, found in two ways.** An instance larger at every position and strictly larger at one is the common case, and is named exactly, with the two instances, so that the writer sees which call grows the type; `f(A, B)` calling `f(B, A)` ends and passes. `f(A, B)` calling `f(B, List(A))` escapes that test, and a bound on the depth of the chain catches it: only a bound promises that monomorphization ends. Keys pass unchanged in a cycle for the same reason.

**A family binder is monomorphized like a `Type` binder, and a type's variables are not part of an instance.** Without the first, `value: Family(from)` in `cast` has no layout; a family is erased, so keying on it costs nothing at runtime. For the second, `Vec(items, T = u64)` names `items`, an erased variable of the caller that the layout cannot depend on, so folding such variables gives one instance and not one per call site.

**A tail call inside a recursion cycle is a jump.** The stack grows without bound only through recursion, and the cycles are known from `self`, labels and forward declarations. No keyword and no new error.

**An owned parameter that is returned is updated in place.** `mut x = f(x)` is free for a record of any size, and a `Mut` parameter is the same passing with no return. Cogent threads linear values the same way, copied them, and measured about twice the CPU load of C for it. Ownership gives the exclusivity that `inout` needs in Swift and Hylo.

**A lend is one word.** The address, as for an owned value of more than two words that comes back; nothing for a token. A local that is lent gets an address, as in C.

**`Option(Ptr(T, id))` is one word.** A `Ptr` is never null: a null from `malloc` is `.None`, for `malloc(0)` too, so zero is free for `.None`. It is the niche Rust promises for `Box<T>` and `NonNull<T>`. It is structural, on any variant whose one runtime leaf is a pointer, so `Option(Ref T)` and `Option((p: Ptr(T), fact))` are one word, and a linked list needs no permission type beside the pointer.

**A top-level value is its value form, and a mention of it is an immediate.** Rejected: a function with no arguments called at every mention, folded by an optimizer the language does not promise.

**A C symbol has one type, LUS6006.** The linker binds one name to one prototype, and two are a call with the wrong arguments somewhere, which C leaves undefined. A generic `extern` at two layouts is the same fact; a `0 function` is no symbol.

**A generic `pub` definition of the root module is not a symbol.** It has as many C types as instances, or none when nothing calls it. Rejected: exporting one chosen instance, which picks for the program; an error, which forbids a generic helper beside `main`.

**`main` has one type, LUS6005.** Every effect goes through the capability, and the runtime has nothing else to give.

**A read through `Ptr(T, static)` is `volatile`.** Hardware changes the cell, so no load or store is kept or dropped.

**`[e; n]` is a loop of stores, and `[.Uninit; n]` is nothing.** An uninitialized content is a fact, not an instruction. `resize` is `realloc`, and `free_libc` is C's `free`.

**A field path on a module reduces, and a `pub` alias is a symbol alias.** The backend sees no module, and a re-export is no call.

## 6. System library

**`succ_u64` requires `succ(nat(x)) < 2^64`.** `nat(x) < 2^64` is always true and prevents nothing.

**Allocation returns an `Option`.** `malloc` can fail, and every guarantee rests on the externs being true. Stopping is `abort` in the `.None` branch; the reverse cannot be written.

**A test that may give a proof returns a `Maybe`.** `grow` of `vec.lus` says whether there is room. `Maybe` is a `* type`: the tag runs and the proof is erased, as with `Dec`. Rejected: `Dec`, whose `.No` needs a refutation, and a failed allocation refutes nothing; an `Option` of a proof, which is class `0`, so no runtime `match` takes it apart (rule 5 of 1.3).

**`vec.free` takes an empty `Vec`, and `clear` writes only `len`.** Freeing a `Vec` of `1` items would drop them; a `*` item may be forgotten.

**Library names say what the thing is, in the words of C, Rust, Lean or Verus where they have one.** `Ptr`, `Content`, `.Uninit`, `join`, `Region`, `Host` (2.10, 4.2). The names of Lean, Coq, Agda and Rust stay as they are: `Eq`, `Refl`, `Acc`, `Dec`, `Option`, `Vec`.

**`files` and `fopen` are an example, not library.** `fclose` returns an `i32`, which does not exist yet.

## 8. Errors

**Errors are part of the reference.** The writer is a language model, and what it reads back decides whether it can fix its code.

**One error for each definition, stable codes, JSON by line.** A model repairs a root cause better than its echoes, which is what most errors after the first are in a dependently typed definition, and retries help little after the first few (DafnyBench), so the first message has to be complete. A stable code lets a model, and a test, name an error without matching prose, and a retired one is never read with a new meaning.

**Three codes for "this only works erased".** "A ghost is used at runtime" (LUS4001 at class `0`), "this lemma cannot run" (LUS4002) and "this value is not there to look at" (LUS4003) have three repairs: change the type, move the call into a type or a proof, pass a runtime test.

**A message says what to write.** "Missing `cap = ...`", "`T` is erased; write it after `cap`", "write `.None`". A type is printed as it is written, implicit arguments left out, and when the two sides of a mismatch would print the same, the first argument that differs is printed by name on both; Lean, Rocq and GHC need a global switch for that, and here by-name is how an implicit is written. A missing branch is printed, as Zig and Rust print a witness.

**One code for the kernel, and its message says it is a bug in the compiler.** When the second checker (`compiler.md` 1) refuses what the checker accepted, the program is not wrong, and no repair by the writer is right. Rejected: the code of the pass that disagreed, which sends the writer to repair a program with no error.

**The kernel runs only on a run with no other error.** To report more, callers of a failed declaration are checked against the type it claims: a `0 function` that hands over a `u64` keeps its type after its LUS6001. That reads a refused declaration as if it held. The kernel has no notion of a failed declaration, and must not have one, since reading the declaration as written is exactly what it refuses. So it would add one LUS7001 per caller, beside the one error to repair. Rejected: giving the kernel only the definitions that reach no failed declaration, a walk to report a compiler bug in a run that must be repaired first anyway.

**Codes that start with 9 are limits of the compiler.** A model that reads LUS2001 repairs its program. One that reads "too deep" or "not built yet" must not: nothing in it is wrong, and a repair would make it worse.

**The evaluation of a `const` has a limit, LUS9005.** A proof of termination says nothing of time: `const build(2^40)` ends in years. So the checker stops after a fixed number of steps and names the `const`, as a limit of the compiler. Zig cuts at a branch quota; Lean's kernel has no cut.
