# Concurrency: how other languages do it, what can be proved, what fits

Research only. No design is decided here and no code is written. The aim is
to lay the options side by side so a choice can be made on evidence.

Tags on claims: **[P]** read in the primary source; **[S]** from a summary,
abstract or search snippet only; **[M]** from memory, not confirmed;
**[inference]** my own reasoning, not a source's claim. A claim with none of
these has a URL beside it. Section 12 lists what could not be confirmed.

## 1. Summary

1. **The question is not "which async".** Luminus has OS threads, linear
   handles, atomics and an Iris-based model today (section 2). The open
   question is how to run *many* waiting operations without a thread each
   (sockets, timers, `poll`), and how to say it so that suspension is visible
   and proofs still erase.
2. **Every model that makes suspension visible puts a colour on functions.**
   Rust (`async`), Kotlin (`suspend`), Swift, Trio, Zig (an `Io` parameter),
   effect systems (a row in the type). None escapes. They differ in *where* the
   colour sits (keyword, parameter, type row) and in whether the colour is
   checked. Luminus already has a colour that is checked and erased: the
   `Host` token in a signature. A suspension capability can be the same kind
   of thing. [inference]
3. **Linearity is the thing Rust lacks and every other language checks only at
   run time.** Rust's scoped async tasks are unsound because a future can be
   forgotten. OCaml 5 and WasmFX check "resume exactly once" dynamically and
   leak the stack when it is not met. Hazel proves "at most once" and says the
   fix for leaks is a *linear* continuation. Luminus has class `1`: a
   `Thread(R)` cannot be dropped today, and the same rule can cover a task or
   a continuation. This is the strongest fit between Luminus and the
   literature.
4. **What is provable is memory safety across suspension, protocol
   adherence, and no double resume. What is not provable by any logic read
   here is liveness, cancellation correctness, and deadlock freedom.** Leak
   freedom is provable only where continuations are linear (section 8).
5. **Recommendation (section 10):** do not add effect handlers or a hidden
   stack switch. Make suspension an explicit, linear, erased-capability thing
   in the style of `Host`, with the state of a suspended computation a plain
   class-`1` value whose layout the program can read. Choose the runtime as a
   *static instance* (the existing `Allocator` and `Ord` idiom: compiled once
   per instance, calls direct). A runtime value chosen at run time is not
   possible: the record's fields have `Type` binders, so a value of it is
   LUS2018 (lang.md 2.15), and a late choice is a `match` over const
   instances; see `tasks.md` section 6. Build structured concurrency out of linear
   task handles, which Luminus gets with no new rule. Two designs fit; they
   differ in whether the compiler writes the state machine (section 9).

## 2. What Luminus has today

Facts from `docs/lang.md` and `std/`, since every model below is judged
against them.

- **Threads are OS threads.** `spawn` and `join` of `std/threads.lus`, lowered
  over `pthread_create` and `pthread_join` (lang.md 4.2). `Thread(R)` is
  class `1`: it is joined once, or held in a field that carries the
  obligation, and never dropped. There is no detached thread. This is
  structured concurrency by linearity. [inference]
- **State goes by move.** `spawn` takes the state, tokens included. A
  borrowed view is a part of an `Access`; `halves.lus` gives each half of an
  array to a thread and gets it back at `join`.
- **A function value holds nothing.** A lambda that runs captures erased
  variables only; a function value is a code address, the same on every thread
  (lang.md 4.5). What a function needs goes in as state and comes back in its
  result.
- **`Host` is a linear token for "anything observable".** Every function that
  does I/O takes it and gives it back, so the effect is in the signature and
  erased in the build. Each thread has its own `Host`; between two there is no
  order until a `join`, a mutex or a channel gives one.
- **Traits are compiled once per instance.** A constrained function takes the
  instance as a `const` key; "every call through a field of it is direct"
  (lang.md 4.7). `Allocator` already works this way: the allocator is in the
  type of a `Vec`.
- **There is no callback into the program from C** (LUS6011): a function of the
  program uses its own calling convention, so C cannot call it through an
  address (rationale.md, "A code address crosses to C in no way").
- **The operating system is reached by plain externs with tokens**:
  `wait_readable`, `wait_writable`, `poll`-style readiness, `accept`, `sleep`
  (`std/system.lus`). They block the calling thread.
- **Loops are join points; tail calls are jumps** (lang.md 2.14, 5). A
  `loop ... unbounded` may not end, as a server may not.
- **The model is Iris over iRC11/gpfsl in Rocq**, with every `extern` of
  memory and concurrency a lemma (rationale.md, first entries). The model
  already proves that a racing non-atomic access is stuck and that atomics
  carry their memory orders.
- **There is no stack bound promised outside recursion** (rationale.md,
  `alloca`).
- **There is no `async`, coroutine, continuation or green-thread feature.**

## 3. The axes

The five axes of the question, each stated so it can be tested.

| Axis | Test |
|---|---|
| **Zero-cost erasure** | Does the proof part erase to nothing? Does the run-time part cost no more than the hand-written C of the same design? |
| **Visible suspension** | Can a reader tell, from the source of a function and its callers, where it may stop and let something else run? A type-level marker counts as visible only if the call site or the signature always carries it. |
| **No GC, no hidden runtime** | No tracing collector, no scheduler the program did not ask for, no allocation the source does not show. |
| **FFI-friendly** | C can be called from, and call, the program without a special stack or convention; works with no heap and no OS (embedded, wasm). |
| **Verifiable** | Which of memory safety, no double resume, no leak, cancellation, liveness can the checker or the model prove, and at what trusted cost? |

Two extra costs are named as they come up: **code shape** (does the compiler
choose a layout the source does not show) and **stack** (is a stack per task
needed).

## 4. The models

### 4.1 Rust: stackless state machines, `Pin`, `.await`

**What it is.** `async fn` compiles to an anonymous type that implements
`Future`; the compiler turns the body into a state machine; an executor,
which is a library, drives it by `poll`. `.await` is the only suspension
point. [RFC 2394](https://rust-lang.github.io/rfcs/2394-async_await.html).

**Why stackless.** withoutboats' history [P]
([Why async Rust?](https://without.boats/blog/why-async-rust/)): green threads
were removed before 1.0 (RFC 230) because segmented stacks had unpredictable
cost at call boundaries, stack copying would need GC-like pointer tracking
that Rust lacks, and the runtime made FFI expensive and clashed with
embedding. The answer was a state machine as "a perfectly sized stack" in a
struct. Turon's 2016 post claims combinators allocate nothing, one allocation
per task, and one dynamic dispatch per event
([Zero-cost futures](https://aturon.github.io/blog/2016/08/11/futures/));
these are the author's own measurements. RFC 2394 lists as rejected, for
lack of research at the time: a built-in green-thread runtime, stackful
coroutines, effect systems, monadic do-notation.

**Why `Pin`.** A future that awaits while holding a borrow of its own local
refers to itself, so moving it leaves a stale pointer. `Pin` says "once an
object enters the pinned typestate, it can never be moved again" and its
memory is not invalidated before its destructor runs
([Pin](https://without.boats/blog/pin/)). Costs [P]: no implicit reborrow,
projection needs macros, `Drop::drop(&mut self)` predates `Pin` and can move a
pinned field out. Soundness record: two confirmed unsound safe abstractions in
13 popular crates by a checker ([PinChecker](https://arxiv.org/html/2504.14500v2));
[RUSTSEC-2023-0005](https://osv.dev/vulnerability/RUSTSEC-2023-0005); and, as
reported in October 2026, an open `I-unsound` issue where the future of
`AsyncDrop::drop` is pinned, polled and freed without being dropped
([rust#164753](https://github.com/rust-lang/rust/issues/164753)).

**Coloured, and on purpose.** Nystrom's five rules apply
([What colour is your function](https://journal.stuffwithstuff.com/2015/02/01/what-color-is-your-function/)),
and he concedes `await` "makes the division cheaper to work with but doesn't
eliminate it". The async book says crossing between thread and async code
"usually requires major refactoring, including changes to public interfaces"
([why async](https://rust-lang.github.io/async-book/01_getting_started/02_why_async.html)).
The keyword-generics effort ([announcement 2022](https://blog.rust-lang.org/inside-rust/2022/07/27/keyword-generics/),
[progress Feb 2023](https://blog.rust-lang.org/inside-rust/2023/02/23/keyword-generics-progress-report-feb-2023/),
[Wuyts, RustConf 2023](https://blog.yoshuawuyts.com/extending-rusts-effect-system/))
proposed `?async` and effect generics to stop the duplication of sync and async
APIs. What can be established as of this research: the repository is named
`effects-initiative`, its last update is Feb 2024, and no 2026 project goal
covers it. "Shelved" or "folded into const traits" is **[unconfirmed]**; the
honest reading is stalled. Const traits is a separate 2026 goal and not yet
stable ([goal](https://goals.rust-lang.org/2026/const-traits.html)).

**Cancellation is drop, and drop is not enough.** A future is cancelled at an
`.await` by being dropped, which makes the cancel points greppable. But
destructors are sync, so cleanup that must await cannot run
([Asynchronous clean-up](https://without.boats/blog/asynchronous-clean-up/)).
Oxide's RFDs name the damage: values lost when a `send` future is dropped
([RFD 400](https://rfd.shared.oxide.computer/rfd/0400)), and "futurelock", a
future that holds a lock while its task no longer polls it
([RFD 609](https://rfd.shared.oxide.computer/rfd/609)). Async drop is still
nightly after more than two years
([#126482](https://github.com/rust-lang/rust/issues/126482)), with several
soundness reports filed in October 2026 (titles seen in search results only).

**Scoped tasks are unsound because values can be forgotten.** `thread::scoped`
was removed in 2015 when safe `mem::forget` and `Rc` cycles showed a
destructor may never run
([RFC 1066](https://rust-lang.github.io/rfcs/1066-safe-mem-forget.html)). Sync
`thread::scope` is sound because the closure is lexical. For async the same
guarantee is missing: Mandry names "forgetting" as the danger, not
cancellation
([formulation](https://tmandry.gitlab.io/blog/posts/2023-03-01-scoped-tasks/));
Matsakis' `moro` is safe only because nothing runs after the scope future is
dropped, so no parallelism
([moro](https://github.com/nikomatsakis/moro)); withoutboats puts it as a
trilemma of concurrency, parallelism and borrowing
([trilemma](https://without.boats/blog/the-scoped-task-trilemma/)). The fix
named by all of them is guaranteed destruction: linear or "unforgettable"
types, which Rust does not have. The 2026 roadmap lists "guaranteed
destructors" as an exploration
([roadmap](https://goals.rust-lang.org/2026/roadmap-just-add-async.html)).

**Costs of the state machine.** The layout is chosen by the compiler and the
source does not show it. Rust's own goals admit futures "always naively
generate a full statemachine even when it's not required"
([goal](https://goals.rust-lang.org/2026/async-future-memory-optimisation.html)),
with a reported nested case of 8,236 bytes expected and 8,396,796 produced
([#62958](https://github.com/rust-lang/rust/issues/62958)) and `memcpy` of
futures the hottest function in some profiles
([#99504](https://github.com/rust-lang/rust/issues/99504)).

**The executor as a library.** `Waker` is a `RawWakerVTable`: four function
pointers (`clone`, `wake`, `wake_by_ref`, `drop`) over a data pointer
([docs](https://doc.rust-lang.org/std/task/struct.RawWakerVTable.html)). That
is why Rust works with no runtime in `std` and on embedded, where
[Embassy](https://embassy.dev/) runs tasks as state machines with no heap.
The price is "Tokio defaultism", `Send` bounds spread through generic code, and
the ambient spawn as a "secret argument" (a third-party 2026 essay,
[where does the scheduler live](https://herecomesthemoon.net/2026/10/async-rust-where-does-the-scheduler-live/);
opinion).

**What is verified.** Borrows across `.await` fall out of the ordinary borrow
checker because the state machine owns them (RFC 2394). `Send` across await
points is checked at compile time [M]. No machine-checked proof of the lowering
or of `Pin` was found; the runtime-liveness work Jackdaw trusts the lowering
([paper](https://www.cs.ubc.ca/~alexsumm/lib/exe/fetch.php?media=lietal27.pdf)).
Verus, Creusot and Aeneas have partial or no async support
([Verus#3175](https://github.com/verus-lang/verus/issues/3175),
Aeneas request #1265, Creusot ICE #2212 closed) [S].

**Against the axes.**

| Axis | Rust stackless |
|---|---|
| Zero-cost | Yes in run time (no runtime, no stack per task). Not in code shape: layout is the compiler's, and can be large. |
| Visible suspension | Yes: `.await` and nothing else. The price is the colour. |
| No GC | Yes. |
| FFI / embedded | Strong. Embassy proves heapless. The `Waker` vtable is the one indirection. |
| Verifiable | Borrow and `Send` across await are checked. Leaks and cancel cleanup are not. `Pin` has an unsoundness record. |

**Fit to Luminus: good in kind, wrong in two details.** Stackless state
machines are the only model that needs no stack switch and no runtime, and
they keep `.await` visible. Two things do not transfer. (a) A compiler-chosen
layout breaks "what you read is what runs"; Luminus would want the frame to
be a named type the program can size. (b) `Pin` exists to patch what a
borrow checker cannot say about self-reference. Luminus does not have
borrows; it has tokens by move and addresses as values. A frame that holds the
address of one of its own cells would need a token saying the frame is placed
(cannot move) [inference]. That is a design to be made, not a borrowed answer.
What transfers fully is Rust's *negative* lesson: guaranteed destruction is
the missing piece, and Luminus has it.

### 4.2 Zig: `std.Io`, the capability as a parameter

**What it is.** `Io` is a non-generic struct of a user-data pointer and a
vtable pointer, passed explicitly like `Allocator`
([Io.zig](https://codeberg.org/ziglang/zig/raw/branch/master/lib/std/Io.zig)).
The vtable has about 105 entries (a count from a forum thread,
[ziggit](https://ziggit.dev/t/the-limits-of-devirtualization/14015)). Zig 0.16
(reported released 2026-04-14 by a secondary source) states "all input and
output functionality requires being passed an `Io` instance"
([0.16 notes](https://ziglang.org/download/0.16.0/release-notes.html)); `main`
receives a default one ("Juicy Main").

**Relation to "writergate".** In 0.15 the old generic readers and writers,
which forced `anytype` through the code, became concrete
`std.Io.Reader/Writer` with the buffer in the interface; the vtable is called
only when the buffer is full
([0.15.1 notes](https://ziglang.org/download/0.15.1/release-notes.html);
[Don't Forget To Flush](https://ziggit.dev/t/systems-distributed-dont-forget-to-flush/11431)).
This is the same cost move as batching: one indirect call per buffer, not per
byte.

**`async` is not `concurrent`.** `io.async(f)` says the call *may* run out of
order and is allowed to run `f` directly. `io.concurrent(f)` says it *must*
run concurrently for correctness and may fail with `error.ConcurrencyUnavailable`.
Using `async` where `concurrent` is needed deadlocks under a blocking `Io`,
and the language cannot catch it
([Cro](https://kristoff.it/blog/zig-new-async-io/);
[LWN](https://lwn.net/Articles/1046084)). Futures must be awaited or
cancelled; leaking one is a programming error, enforced by nothing but
`defer future.cancel(io)`.

**Cancellation is explicit and in the types.** A request may or may not be
acknowledged; an acknowledged one makes a cancelable operation return
`error.Canceled` at the next cancellation point; only the requester may ignore
it, others propagate, `recancel` or protect
([0.16 notes](https://ziglang.org/download/0.16.0/release-notes.html)). The
cancel point is in an error set, which is more visible than Rust's drop. But
every `Io` call is a possible cancel point, so every `Io` function has an
extra exit.

**Implementations.** `Io.Threaded`: complete, with cancelation; the default.
`Io.Evented`: experimental, stack switching with work stealing (green
threads); io_uring and GCD backends landed 2026-02
([devlog](https://ziglang.org/devlog/2026/#2026-02-13)); the compiler itself
runs on it with an undiagnosed slowdown. A stackless implementation is not
there: Zig removed the keywords (issue
[#6025](https://github.com/ziglang/zig/issues/6025) closed "not planned"
2025-07: "Zig will not have async/await keywords. Stackless coroutines may
return to Zig, but if they do, it will be in a different form") and a
keyword-free proposal for stackless primitives is open and unaccepted
([#23446](https://github.com/ziglang/zig/issues/23446)). Why the keywords went:
the stated reason is that `Io` decouples the execution model; no longer
statement by Kelley was found.

**Is it colourless?** Cro: "Zig has completely defeated function coloring",
because the source does not change when the execution model changes. Against:
a function that takes `Io` is a distinct kind from one that does not
(commenters on [LWN](https://lwn.net/Articles/1046084)); `async` versus
`concurrent` is a semantic colour no check sees; a stackful `Evented` needs a
stack per task, and Zig has no static stack-size bound yet (tracked in #157,
per a commenter). Kelley's own position is that the added parameter is a
deliberate breaking change and that objections to threading it through "miss
the point" ([transcript](https://pod.liujiacai.net/2025-10-10-zig-creator-andrew-kelley-talks-zig-s-io-design-and-function-coloring-problem/transcript/)).
The fair summary: the colour is a *parameter* and it is polymorphic over
implementations, but it is a colour, and a plain `file.read(io, ...)` may
suspend with no mark at the call site. **Suspension is visible in the
signature, not at the call.**

**Cost.** One indirect call per `Io` operation unless devirtualized. The
guarantee Cro cites, "guaranteed de-virtualization when there is only one Io
implementation", is a compiler feature proposed in
[#23367](https://github.com/ziglang/zig/issues/23367) (closed callee sets);
with two implementations in one program it is not guaranteed and would double
the code. Evidence of cost is anecdotal: a hello-world growing from about 8 KB
to about 61 KB, blamed on the whole vtable being kept alive
([ziggit](https://ziggit.dev/t/the-limits-of-devirtualization/14015)); a ~7%
regression in one wasm interpreter, cause not isolated [S]. No official
benchmark found.

| Axis | Zig `Io` |
|---|---|
| Zero-cost | Conditional: an indirect call per operation unless one implementation; a stack per task if evented. |
| Visible suspension | In the signature (`io`), not at the call. |
| No GC | Yes; the user picks the `Io`. |
| FFI / embedded | Threaded works anywhere. Stackful evented does not work on wasm or SPIR-V; stackless is only a proposal. |
| Verifiable | The interface is plain and easy to model. Cancellation is in error sets. `async` versus `concurrent` is unchecked. |

**Fit to Luminus: the shape is right, the mechanism is not copied.** Passing
the capability is exactly what `Host` and `Allocator` already do. Two
differences matter. Luminus can *check* what Zig leaves to convention
(the future must be awaited: class `1`; `concurrent` needed: a token the
blocking runtime cannot give). And Luminus has a cheaper way to pick the
implementation than a vtable value (section 5).

### 4.3 Effect handlers: OCaml 5, Koka, Effekt, Eff, WasmFX

**How they get concurrency without a keyword.** A `perform` captures the
continuation up to the nearest handler; the scheduler is a handler that parks
it and runs another. The same code runs under any scheduler, and a pure
function needs no change. [Retrofitting effect handlers onto OCaml](https://arxiv.org/abs/2104.00250) [P].

**OCaml 5.** Fibers are heap-allocated, growable stacks; small initial stacks
and stack-overflow checks in every function; C code runs on a separate system
stack; effects cannot cross a C callback frame and raise `Unhandled`
(paper; [manual](https://ocaml.org/manual/5.3/effects.html)). Continuations
are **one-shot**: "since our primary use case is concurrency, continuations
will be resumed at most once". At-most-once is checked at run time
(`Continuation_already_resumed`); at-least-once is **not**: an unresumed
continuation "leaks its fiber memory and any resources the suspended
computation holds". A finaliser that calls `discontinue` fixes it and costs
4.1x on one benchmark (paper §5.6, §6.3.3). Text-section size grew 19–30%
from the overflow checks. Effects are *untyped*; a typed system "failed to
gather steam" as of late 2026
([discuss](https://discuss.ocaml.org/t/whats-the-status-of-typed-effects/18439)).
Eio builds structured concurrency on top: `Switch`, a cancellation-context
tree, capabilities from `env`
([Eio](https://github.com/ocaml-multicore/eio)).

**Koka.** Effects are rows in the type; compiled by evidence passing to C with
Perceus reference counting and no tracing GC
([Generalized evidence passing](https://www.microsoft.com/en-us/research/uploads/prod/2021/08/genev-icfp21.pdf)
[P]). Tail-resumptive operations run in place; turned off, one benchmark was
about 10x slower. A `std/async` module is reported (v3.2.8, 2026-09, [S]) and
async libraries are the stated main gap. Leijen's
[structured asynchrony](https://www.microsoft.com/en-us/research/publication/structured-asynchrony-algebraic-effects/)
report is a technical report, not refereed.

**Effekt** is the nearest to Luminus's values: handlers are lexical, an effect
is a capability passed as a parameter, functions are second-class so no
closure escapes ([Effects as capabilities](https://handin-ps.informatik.uni-tuebingen.de/publications/brachthaeuser20effects) [S]),
and a later paper relaxes that with boxes. Self-described "research-level".
Compilation cost not read. **Eff**: types do not express effects.

**WasmFX / stack switching** is a Phase 3 Wasm proposal: typed continuation
references, explicit `suspend` and `resume`, one-shot, consumed destructively.
It checks linearity dynamically on purpose ("follows the lead of OCaml 5"),
and states the rule: correct code "consume[s] all continuations linearly",
`resume` or abort with `resume_throw`
([Explainer](https://github.com/WebAssembly/stack-switching/blob/main/proposals/stack-switching/Explainer.md),
[paper](https://arxiv.org/abs/2308.08347)). Preliminary numbers for 10 million
coroutines: WasmFX 2700 ms and 55.5 MB, Asyncify 700 ms and 54.1 MB, a
hand-written state machine 140 ms and 13.4 MB; fibers live outside the Wasm
world and values are boxed (paper §6, one prototype).

**Is it colourless?** Honestly: effects are colours that are polymorphic. The
colour is a row in the type, not a keyword at the call. withoutboats states
the "hidden control flow" objection most sharply
([Coroutines and effects](https://without.boats/blog/coroutines-and-effects/)
[P]): coroutines yield to the caller and need call-site syntax to forward;
effects yield to the nearest handler, "dynamic scoping with static typing",
and the call site "looks the same whether or not it can produce an effect", so
a reader must check the signature of every callee. He prefers coroutines for
Rust because control flow is more visible, and says that outside Rust's
constraints he would prefer stackful ones. Zig's own claim is that there is
"no hidden control flow" ([overview](https://ziglang.org/learn/overview/)).
The replies from Koka and Effekt are that the effect is in the type, which is
visible to a tool and to the checker, not to a reader of one call. No
systems-language critique beyond these was found.

| Axis | Effect handlers |
|---|---|
| Zero-cost | No in OCaml (stack checks, heap fibers). Koka: yes where tail-resumptive; otherwise allocates resumptions. WasmFX: needs a runtime stack manager. |
| Visible suspension | No at the call. In types only for Koka and Effekt. |
| No GC | OCaml and WasmFX: a heap of stacks. Koka: reference counting. |
| FFI / embedded | Poor for stack capture (OCaml: separate C stack, no effects over callbacks; Java virtual threads pin on native frames, [JEP 444](https://openjdk.org/jeps/444)). |
| Verifiable | The best-studied logic (section 8), but needs one-shot to keep the frame rule; leaks are not ruled out. |

**Fit to Luminus: no.** It fails "no hidden control flow" at the call site,
needs a stack that is a runtime object, and its main verified property
(Hazel's protocols) is bought by one-shot discipline that Luminus already has
for free in class `1`. What Luminus can take from it is the *semantics* of a
one-shot continuation as a linear value, without the handler machinery.

### 4.4 Structured concurrency: Kotlin, Swift, Trio, Java, Python

**The idea.** Sústrik (libdill, 2016) and Smith
([Go statement considered harmful](https://vorpus.org/blog/notes-on-structured-concurrency-or-go-statement-considered-harmful/),
2018) treat spawn as `goto`: a child task must not outlive the block that made
it, so a function that returns has finished all its work, errors reach the
parent, and cleanup (`with`) is correct. Kotlin reached the same by itself
([Elizarov 2018](https://elizarov.medium.com/structured-concurrency-722d765aa952) [S]).
Sústrik's essay could not be fetched, and the old libdill domain now redirects
elsewhere; do not cite it.

| | Scoping | Cancellation | Marks suspension | What the language checks |
|---|---|---|---|---|
| **Trio** [P] | Nursery: no child without an open one; block waits for all. | Level-triggered cancel scopes; `Cancelled` at the next checkpoint; optional shield. | `await`. | Nothing static; structure by API. |
| **Kotlin** [P] | `CoroutineScope`, `Job` tree; parent waits for children. | Cooperative: "react to cancellation only when they cooperate"; `CancellationException`; cleanup that suspends is cancelled unless `NonCancellable`. | `suspend` on the function, not at the call. Compiled to CPS and a state machine. | Structure by API; no data-race check. |
| **Swift** [P] | `async let`, `TaskGroup`; children cannot outlive the scope. | Cooperative: "no effect at all unless something checks". | `await`. | `Sendable` and region-based isolation for data races, with `@unchecked` and unsafe-pointer holes; runtime and ARC underneath. |
| **Java 21+** [P] | `StructuredTaskScope`, still in preview (JEP 525). | Interruption; a task that ignores it "can delay `close()` indefinitely". | None: virtual threads suspend inside blocking calls. | Structure enforced at run time (`StructureViolationException`). |
| **Python 3.11** [P] | `TaskGroup`; first failure cancels the rest. | `CancelledError` at the next `await`. | `await`. | Nothing static. Bare `create_task` can even be garbage-collected mid-run. |
| **Rust** | `thread::scope` (sync only, sound by a lexical closure). | Drop. | `.await`. | Lifetimes plus `Send`/`Sync`; async scopes unsound (4.1). |

**Observations.** Every escape hatch is where leaks return (Swift `Task {}`,
Kotlin `GlobalScope`, Python `create_task`, Eio `fork_daemon`, Lean
`disown`). Every cancellation is cooperative: a loop with no check cannot be
cancelled, and an uncancellable child can block scope exit forever. None of
these systems uses linearity to enforce structure; they use API shape or a
run-time check. Data-race freedom is a separate axis with its own holes.

**Fit to Luminus: structure is already there; cancellation is the open part.**
`Thread(R)` of class `1`, never dropped, no detached thread, joined once, is
the nursery. The scope rule needs no new syntax: a task handle that must be
joined *is* "no child outlives the block", and it holds its tokens, which
is the sound version of "borrow from the parent" that Rust cannot write
(section 8). Cancellation is not provided and no model gives it for free. The
option that matches the language is Zig's: a cancel request is a flag the
task reads at points it names, and the cancelled path returns `Result(T,
Canceled)` so the checker makes it return every token it holds. [inference]

### 4.5 A model not on the brief: stackful fibers as an explicit library

Zig `Evented`, Eio, Go, Java virtual threads, and withoutboats' stated
preference outside Rust. Each task has its own stack and a switch is a call
that saves registers and swaps the stack pointer. The costs: a stack per
task, which is a number someone must choose (no static bound exists in Zig, and
Luminus "promises no stack bound outside recursion"); C frames and the system
stack do not mix (OCaml uses a separate system stack, Java pins); no use on
wasm or SPIR-V.

What is different for Luminus is that the switch can be a visible call. If
`yield` is an extern that takes a linear `Fiber` token and the `Host`, the call
is in the source and in the signature, and the switch is "no hidden call". A
cooperative fiber on one OS thread is a *schedule* of a thread, so every proof
for threads (the existing spawn/join model) holds, with fewer interleavings.
[inference] The model would have to add the stack as owned memory and the
switch as a step; that is a new `extern` with a lemma.

| Axis | Stackful fibers as an explicit library |
|---|---|
| Zero-cost | A stack per task; one switch per suspend; no state machine rewrite. |
| Visible suspension | Yes if `yield` is a call that needs a token. A callee that yields inside is visible only by its signature. |
| No GC | Yes. |
| FFI / embedded | Works where one can allocate stacks and switch; no wasm. C frames on a fiber stack are fine if the stack is large. |
| Verifiable | Reuses the thread model; stack size is not provable today. |

**Fit to Luminus: viable, second to stackless, because of the stack.**

### 4.6 The model Luminus has: threads, plus hand-written state machines

A server today is OS threads, or one thread that loops on `poll` and keeps
its state in a record. Suspension is a return; the continuation is the record;
it is class `1` if it holds a token; resuming consumes it. No feature is
needed and all of it is checked now (`loop`, tail calls, `Host` threaded).
The cost is that the programmer writes the state machine. For a language whose
user is an LLM the verbosity is a smaller cost than for a human, but the
frame layout, the dispatch `match` and the saving of live variables are
exactly what a compiler transform would write more reliably, and the
mismatch between the source and the transformed program is where a proof
would otherwise need trust. This is the baseline every other option must beat.

## 5. Choosing the runtime: static instance or vtable value

| System | How the runtime is chosen | Cost |
|---|---|---|
| Rust `Waker` | A vtable of four pointers in each waker. | An indirect call per wake, clone and drop. No number found. |
| Rust `Allocator` | A trait; `dyn Allocator` possible (nightly). | Generic: none. `dyn`: cannot inline, but smaller code ([dyn docs](https://doc.rust-lang.org/std/keyword.dyn.html)). |
| Zig `Allocator`, `Io` | Pointer plus vtable, passed. | One indirect call per operation; devirtualized only with one implementation. |
| C++ `pmr::memory_resource` | Abstract class, a pointer in `polymorphic_allocator`. | A virtual call. |
| C++ P2300 `std::execution` | Schedulers are compile-time types; type erasure "can be built on top". | None when static. Erased cost not found. Motivation: futures and coroutine frames force allocation and "indirect function calls" that are "a deal-breaker" in hot paths ([P2300R10](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2024/p2300r10.html)). |
| libuv | An explicit loop handle. | Callbacks. |
| Linux ops tables | `file_operations`, filled per object. | An indirect call; retpolines made it dearer, so *static calls* patch a direct jump ([LWN](https://lwn.net/Articles/815908/)). |
| Eio | Capabilities from `env`. | Not stated. |

**Cost of an indirect call.** Driesen and Hölzle (1996) measured a median 5.2%
of time and 3.7% of instructions in C++ dispatch, 29% worst, 13.7% median
when every function is virtual; the larger cost was the optimisation the
unknown target blocks, not the call
([paper](https://static.aminer.org/pdf/PDF/000/522/086/the_direct_cost_of_virtual_function_calls_in_c.pdf)).
Dated hardware. A plain vtable call is about 2 ns in a crate's own benchmark
[S]. Indirect-branch misprediction is a major limiter ([Kim et al.](https://hps.ece.utexas.edu/pub/kim_isca07.pdf) [S]).
LLVM can devirtualize a whole program only if it sees every user of the vtable
([TypeMetadata](https://llvm.org/docs/TypeMetadata.html)).

**When each is right.** A static type is right when the choice is fixed per
build or per call tree: no indirection, inlining, a closed world. The costs are
code bloat per instance and that the runtime is not a value that can be put in
a heap structure or chosen late. A vtable value is right when the choice is
dynamic, crosses a library or FFI boundary, or must be a value; the cost is one
indirect call per operation and blocked inlining. The common middle path is a
static instance for the hot path and a vtable for lifecycle operations
(clone, drop). Batching hides most of the cost (Zig's buffer in the
`Reader`). [inference from the sources above]

**Luminus already has both mechanisms.** Section 2: a trait instance is a
`const` key, compiled once per instance, calls direct; its operations are
fields of function type, so a *record of function values* is also expressible
and is an ordinary indirect call. So the runtime can be chosen either way
with no new feature. An `Executor` trait with a `const` instance costs
nothing; a program that must choose late stores the instance as a value and
pays one call. [inference] A function value has no captures, so a stored
runtime has to carry its state as an explicit pointer, as Zig's `userdata`
does.

## 6. How the models compare

`●` meets the axis, `◐` partly or conditionally, `○` does not.

| Model | Zero-cost erasure | Visible suspension | No GC, no hidden runtime | FFI / embedded | Verifiable | Fits Luminus |
|---|---|---|---|---|---|---|
| Rust stackless | ◐ run-time ●, code shape ○ | ● `.await` | ● | ● | ◐ borrows and `Send` yes; leaks, cancel, `Pin` no | **Yes in kind**, if the frame is a named type and linear |
| Zig `Io` | ◐ vtable unless one instance | ◐ in the signature, not at the call | ● | ◐ stackless absent | ◐ plain interface; `async` vs `concurrent` unchecked | **Shape yes**, mechanism better done by static instance |
| OCaml 5 effects | ○ | ○ | ○ heap of stacks | ○ | ○ untyped, leaks | **No** |
| Koka effects | ◐ tail-resumptive | ◐ types only | ◐ reference counting | ◐ C backend | ● logics exist | **No**: call site not visible |
| Effekt | ? not measured | ◐ lexical | ? | ? | ● | **Ideas only**: lexical, second-class |
| WasmFX | ○ runtime manager | ● `suspend` | ◐ | for wasm only | ◐ dynamic linearity | **No**, but its linearity rule is right |
| Kotlin / Swift / Trio / Python | ○ runtime and allocation | ● `await`, ◐ `suspend` | ○ GC or ARC | ○ | ○ by convention; Swift partial | **Structure ideas only** |
| Java virtual threads | ○ | ○ | ○ GC | ○ pins on native | ○ | **No** |
| Stackful fibers, explicit | ◐ stack per task | ◐ visible if `yield` needs a token | ● | ◐ | ◐ reuses the thread model | **Viable**, second choice |
| Hand-written state machines | ● | ● returns | ● | ● | ● checked now | **The baseline** |

## 7. Why the colour is not a reason to refuse

A reader might object that every option above is coloured and "no colour" is a
goal. Three points against the objection.

- **There is no colourless option that keeps suspension visible.** The
  colourless ones (Go, Java virtual threads, OCaml effects, Zig's call to
  `file.read(io)`) put the suspension inside a call. That is the opposite of
  "what you read is what runs".
- **Luminus is already coloured, and the colour is checked and free.** A
  function that does I/O says `-> (host)`. A function that cannot suspend is one
  that holds no suspension token. The checker enforces the "red calls red only"
  rule that Nystrom describes as a pain, but the cost he names is the
  rewrite of callers, and a token that is passed and given back does that
  without a keyword. [inference]
- **The pain of colour is duplicated APIs.** The Rust effort (4.1) is about
  that. A capability parameter that is a trait instance removes the
  duplication: one `read` that takes a runtime, where the blocking runtime
  runs it in place and an evented one parks it, as Zig's does. Whether Luminus
  can do the same depends on the choice in section 9.

## 8. What is verifiable

**Foundation.** Hazel (de Vilhena and Pottier, POPL 2021,
[paper](https://hal.science/hal-03049514/document) [P]) is an Iris logic for
shallow and deep handlers with heap state. A protocol is "a contract between a
program that performs effects and a context that handles these effects": a
precondition at `perform` and a postcondition the performer may assume from
the reply. The logic keeps the frame rule and the bind rule.

**How resources travel with a parked continuation.** The handler receives the
continuation as a value whose resumption spec is an *affine* magic wand. The
resources captured by the suspended computation are inside that spec. To
resume is to consume the wand, so the resources cannot be used twice, and the
rest of the world cannot touch them while it is parked, because ownership is
held there. [P, by structure of the paper] Calling it twice "breaks certain
fundamental laws of reasoning": "a code block can be entered once and exited
twice", and the frame rule fails. Hazel's calculus crashes on a second
resume, and soundness says a verified program does not crash; the authors say
this "proves that our logic enforces an affine usage of continuations". For
multi-shot the frame rule must be restricted to persistent (duplicable)
assertions. The same split is in
[Affect](https://popl25.sigplan.org/details/POPL-2025-popl-research-papers/5/Affect-An-Affine-Type-and-Effect-System)
[S] and [blaze](https://iris-project.org/pdfs/2026-popl-blaze.pdf) [P]
(POPL 2026), the first relational logic for handlers with heap and
concurrency, supporting both. [Osiris](https://iris-project.org/pdfs/2025-icfp-osiris.pdf)
[P] formalises sequential OCaml with one-shot only; concurrency and liveness
are its stated future work. A July 2026 submission on one-shot undelimited
continuations ([de Vilhena and Leroy](https://xavierleroy.org/publi/call1cc-logic.pdf))
reports that the one-shot restriction recovers both the frame and bind rules;
not yet refereed.

**Provable.**
- Memory safety across suspension: what the suspended computation owns is in
  its continuation, and nobody else can use it.
- No double resume (affine).
- Protocol adherence between `perform` and the handler.
- Functional correctness of a cooperative scheduler and promise library
  (Hazel's case studies; blaze's refinement of an effect-based async library
  to a concurrent one).
- Proofs erase: Pulse's ghost functions are total and "erased when a program
  is compiled" ([PulseCore](https://fstar-lang.org/papers/pulsecore-indirection-2025.pdf) [P]);
  Verus's tracked permissions likewise [S]. PulseCore's task pool has
  `spawn: pool_alive f p ** pre -> handle` and `await` returning `post`:
  ownership of `pre` moves to the task and `post` comes back at the join, which
  is the shape of Luminus's `spawn`/`join`.

**Not proved by what was read.**
- **Leaks.** Hazel and blaze allow a continuation never resumed. blaze states
  the problem outright: "if the continuation is discarded... some resources
  may never be released". Hazel §8 proposes the fix: make one-shot
  continuations *linear*, "either invoked or explicitly discarded", where the
  discard resumes the continuation by raising an exception, so "every code
  block, once entered, must be exited". [P] Iron-style obligations
  ([Iron](https://iris-project.org/iron/) [S]) give leak freedom in plain
  Iris, but no combination of Iron and handlers was found.
- **Liveness, termination of a parked task, fairness.** Hazel says "there is
  no termination guarantee" and "deadlocks in fibers are not ruled out"; a
  scheduler that stops when every fiber is deadlocked tells you nothing from
  its termination. Transfinite Iris
  ([site](https://iris-project.org/transfinite-iris/) [S]) and Trillium/Fairis
  ([paper](https://arxiv.org/abs/2109.07863) [S]) give liveness and fair
  refinement in Iris generally; none was combined with handlers. blaze's
  refinement is partial: a handler-based async library *terminates* on a
  deadlock client (the awaiting continuation is parked in a promise and the
  queue empties) where the concurrent version *diverges*, and nothing in the
  logic flags the parked continuation.
- **Cancellation correctness.** No logic found; every system read makes it
  cooperative.
- **Stack bounds** for stackful designs.

**What this means for the Luminus checker.** [inference]
- A *stackless* design reduces to what the checker already does. The suspended
  state is an ordinary class-`1` value. It owns its tokens, resume consumes it,
  and nothing is aliased. Hazel's one-shot discipline is class `1`. The only
  new proof is that the transform, if the compiler writes it, preserves
  meaning: it is trusted as a desugaring, or checked per use, or avoided by
  writing the machine by hand. That trusted step is the same size as `loop`
  becoming jumps, which the language already trusts (section 5 of lang.md).
- A *stackful* design reuses the thread model: cooperative fibers are a
  subset of thread schedules, so what holds for `spawn` and `join` holds. The
  new extern is the stack and its switch.
- Neither design gives leaks for free beyond what class `1` gives, but class
  `1` gives them: a linear task or continuation cannot be dropped. The two
  explicit holes in Luminus are `memory.leak`, which names its `Alloc`, and
  `exit`, whose path leaves what it holds. Both are visible in the source.
  This is the property Rust cannot state and Hazel names as future work.
- Liveness, cancellation and deadlock freedom are not provable in the model
  as it stands (iRC11 is a safety model). Taking Transfinite Iris or Trillium
  into `model/` is a large, separate piece of work. A design should not need
  it.

## 9. Candidate designs for Luminus

Three, so the choice is clear. None is implemented or decided.

**A. Nothing in the language; a library of explicit state machines.**
Threads and `poll` as today, plus a library pattern for a loop over a
readiness set. No new rule, no new extern, everything checked. Cost: the
programmer writes the state machines and the dispatch, and the compiled form
is as written. Fit: certain, but it does not answer "many waiting operations"
better than today, and it gives an LLM the most code to get right.

**B. A suspendable function, compiled to a named frame (stackless).** A
function marked as one that may suspend has a *frame type* the program can name
and size (`size_of`), a class-`1` record of its live variables and a state
tag. A suspension point is a visible expression that returns the frame; resume
is a call that takes it. Tokens held across the point sit in the frame, so the
checker counts them exactly as for any record. The runtime is a trait instance
(section 5). Pin is replaced by a token saying a frame with addresses into
itself is placed. [inference] Cost: a compiler transform to write, specify in
lang.md, and either trust or check; the layout is specified, not left to the
compiler, which is the one place Rust's design is weakest. Fit: the closest
to every axis. Open: what happens to locals whose address is taken
(`x.ref`, lang.md 2.10) across a suspension.

**C. Explicit stackful fibers.** A `Fiber` is a linear resource owning a
stack; `switch` is an extern that takes the `Host`; no transform. The runtime
is still an instance. Cost: a stack per task, a choice of size that nothing
checks, C frames on a user stack, no wasm. Fit: simpler to build, weaker on
embedded and on "what you read", because a call can return in a different
state of the world; as with a blocking call, only the signature says so.

**A with B later** is also a path: A proves the library shape; B is added
when the pattern in A is seen to be mechanical. [inference]

Structured concurrency, in all three, is the same and needs no new rule: a
`Task(R)` of class `1` like `Thread(R)`, owning the tokens it was spawned
with, joined once. Scope for borrows is a part of an `Access` given by move and
returned at the join, as `halves.lus` does.

## 10. Recommendation

Lean **B, with A as the first step and the Zig shape for the runtime**, and
reject effect handlers and a hidden stack switch.

1. **Reject handlers and stack capture as a default.** They fail visible
   suspension at the call, need a runtime object (a stack) and break the C
   boundary the language has set (no callbacks into the program, LUS6011).
   What Luminus wants from them, one-shot continuations with their resources
   attached, it already has as class `1`.
2. **Make suspension a capability, as `Host` is.** A function that may suspend
   takes and returns a token. The checker enforces the colour; the build erases
   it. The token needs bytes only if the runtime needs them (a pointer to the
   current task).
3. **Choose the runtime as a static instance by default.** It matches the
   existing `Allocator` and `Ord` idiom, costs nothing, and gives Zig's
   "same code, any runtime" without a vtable. No vtable value: a record
   whose fields take `Type` binders has no value in the program (lang.md
   2.15, LUS2018), so a choice at run time is a `match` over const
   instances, compiled once per instance (`tasks.md` section 6, G3).
4. **Prefer a stackless frame the program can read.** Rust's costs come from
   the compiler choosing the layout and from `Pin`. Luminus can specify the
   layout and use a token for "placed". Stackless works with no heap, on wasm
   and with C. Keep explicit fibers as an optional runtime only if a program
   needs deep recursion across a suspend.
5. **Structured concurrency is linear task handles.** No new rule. Cancel as a
   flag read at named points, ending in `Result(T, Canceled)` so every path
   returns its tokens. Do not promise liveness; say so in `lang.md`.
6. **State plainly what is not proved**: liveness, deadlock freedom,
   cancellation delivery, stack bounds. The model proves safety; making it
   prove liveness is separate work and no design here should depend on it.

## 11. Open questions for you

1. **Is the target "many waiting operations on a few threads" (a server, a
   protocol client) or "no OS at all" (embedded)?** Embedded points to B with
   a static runtime; servers on Linux and macOS are well served by A or C.
2. **Does "visible suspension" mean visible in the signature, or visible at the
   call site?** The checked token satisfies the first. Rust's `.await` is
   the second. Zig and effects are the first only. A call-site mark is a
   syntax cost on every suspendable call.
3. **May the compiler write the state machine, or must the programmer?** B
   needs a trusted transform (or a per-use check). A needs none.
4. **What happens to the address of a local across a suspension?** Refuse it,
   require a placed token, or allocate the frame once? (This is Luminus's
   `Pin` question.)
5. **Is a runtime a value or an instance?** If late choice is a requirement
   (one binary, runtime picked at start), the cost of the vtable is accepted.
6. **Cancellation.** Cooperative flag with `Result(T, Canceled)`, or none in
   the first version? Any choice must say what a task that never checks does.
7. **How much of the liveness gap may be left open?** If a server must be
   shown to answer, the model has to take on Transfinite Iris or Trillium.
8. **Stack bounds.** If fibers are wanted, the checker needs a bound or the
   user an `alloca`-style promise; the language currently promises none.
9. **Does a suspension token cross `spawn`?** The state of a thread may hold
   tokens; a parked frame holds them too. A frame sent to another thread
   needs the `Objective` rule of lang.md 3.8.

## 12. Not confirmed

- Whether keyword generics was formally shelved or replaced.
- Any measured cost of the `RawWakerVTable` call; any official Zig `Io`
  benchmark; the cost of a type-erased P2300 scheduler.
- The Zig 0.16 release date (a secondary source); the body of its "This
  Release Contains Bugs" section; Kelley's own reason for removing the
  keywords beyond the 0.15.1 notes and issue #6025.
- Sústrik's original essay.
- Koka's handler classes and async API; Effekt's compilation strategy; OCaml
  resumption across domains or systhreads.
- Whether WasmFX adopted the `barrier` block.
- Swift 6 migration claims; Swift actors; Go and Hoare on effects.
- Any proof of Eio, of `Pin`, or of Rust's async lowering; any combination of
  Iron with handlers; Prusti on async.
- The October 2026 async-drop soundness issue numbers other than #164753
  (titles from search results only).
- Time credits and receipts (from memory, not used above).
- The Rust `Forget` RFC number.

## 13. Sources

Rust: [RFC 2394](https://rust-lang.github.io/rfcs/2394-async_await.html),
[Why async Rust?](https://without.boats/blog/why-async-rust/),
[Pin](https://without.boats/blog/pin/),
[Asynchronous clean-up](https://without.boats/blog/asynchronous-clean-up/),
[Coroutines and effects](https://without.boats/blog/coroutines-and-effects/),
[the scoped task trilemma](https://without.boats/blog/the-scoped-task-trilemma/),
[io_uring](https://without.boats/blog/io-uring/),
[Zero-cost futures](https://aturon.github.io/blog/2016/08/11/futures/),
[RFC 1066](https://rust-lang.github.io/rfcs/1066-safe-mem-forget.html),
[Mandry on scoped tasks](https://tmandry.gitlab.io/blog/posts/2023-03-01-scoped-tasks/),
[moro](https://github.com/nikomatsakis/moro),
[tasks are the wrong abstraction](https://blog.yoshuawuyts.com/tasks-are-the-wrong-abstraction/),
[Extending Rust's effect system](https://blog.yoshuawuyts.com/extending-rusts-effect-system/),
[keyword generics 2022](https://blog.rust-lang.org/inside-rust/2022/07/27/keyword-generics/),
[progress 2023](https://blog.rust-lang.org/inside-rust/2023/02/23/keyword-generics-progress-report-feb-2023/),
[effects initiative](https://github.com/rust-lang/keyword-generics-initiative),
[async book](https://rust-lang.github.io/async-book/01_getting_started/02_why_async.html),
[RawWakerVTable](https://doc.rust-lang.org/std/task/struct.RawWakerVTable.html),
[Embassy](https://embassy.dev/),
[2026 goals: const traits](https://goals.rust-lang.org/2026/const-traits.html),
[pin ergonomics](https://goals.rust-lang.org/2026/pin-ergonomics.html),
[future memory](https://goals.rust-lang.org/2026/async-future-memory-optimisation.html),
[roadmap](https://goals.rust-lang.org/2026/roadmap-just-add-async.html),
[rust#126482](https://github.com/rust-lang/rust/issues/126482),
[#164753](https://github.com/rust-lang/rust/issues/164753),
[#62958](https://github.com/rust-lang/rust/issues/62958),
[#99504](https://github.com/rust-lang/rust/issues/99504),
[PinChecker](https://arxiv.org/html/2504.14500v2),
[RUSTSEC-2023-0005](https://osv.dev/vulnerability/RUSTSEC-2023-0005),
[RFD 400](https://rfd.shared.oxide.computer/rfd/0400),
[RFD 609](https://rfd.shared.oxide.computer/rfd/609),
[Jackdaw](https://www.cs.ubc.ca/~alexsumm/lib/exe/fetch.php?media=lietal27.pdf),
[Nystrom](https://journal.stuffwithstuff.com/2015/02/01/what-color-is-your-function/).

Zig: [Io.zig](https://codeberg.org/ziglang/zig/raw/branch/master/lib/std/Io.zig),
[0.16 notes](https://ziglang.org/download/0.16.0/release-notes.html),
[0.15.1 notes](https://ziglang.org/download/0.15.1/release-notes.html),
[devlog 2026](https://ziglang.org/devlog/2026/),
[Cro](https://kristoff.it/blog/zig-new-async-io/),
[LWN](https://lwn.net/Articles/1046084),
[#6025](https://github.com/ziglang/zig/issues/6025),
[#23446](https://github.com/ziglang/zig/issues/23446),
[#23367](https://github.com/ziglang/zig/issues/23367),
[Don't Forget To Flush](https://ziggit.dev/t/systems-distributed-dont-forget-to-flush/11431),
[devirtualization thread](https://ziggit.dev/t/the-limits-of-devirtualization/14015),
[Kelley on colouring](https://pod.liujiacai.net/2025-10-10-zig-creator-andrew-kelley-talks-zig-s-io-design-and-function-coloring-problem/transcript/),
[overview](https://ziglang.org/learn/overview/).

Effects and structured concurrency:
[OCaml 5 paper](https://arxiv.org/abs/2104.00250),
[OCaml manual](https://ocaml.org/manual/5.3/effects.html),
[typed effects status](https://discuss.ocaml.org/t/whats-the-status-of-typed-effects/18439),
[Eio](https://github.com/ocaml-multicore/eio),
[Generalized evidence passing](https://www.microsoft.com/en-us/research/uploads/prod/2021/08/genev-icfp21.pdf),
[Structured asynchrony](https://www.microsoft.com/en-us/research/publication/structured-asynchrony-algebraic-effects/),
[Effekt](https://effekt-lang.org/),
[Effects as capabilities](https://handin-ps.informatik.uni-tuebingen.de/publications/brachthaeuser20effects),
[WasmFX paper](https://arxiv.org/abs/2308.08347),
[stack switching explainer](https://github.com/WebAssembly/stack-switching/blob/main/proposals/stack-switching/Explainer.md),
[Smith](https://vorpus.org/blog/notes-on-structured-concurrency-or-go-statement-considered-harmful/),
[Trio](https://trio.readthedocs.io/en/stable/reference-core.html),
[Kotlin basics](https://kotlinlang.org/docs/coroutines-basics.html),
[Kotlin cancellation](https://kotlinlang.org/docs/coroutines-cancellation.html),
[Kotlin KEEP](https://github.com/Kotlin/KEEP/blob/master/proposals/coroutines.md),
[SE-0304](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0304-structured-concurrency.md),
[SE-0302](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0302-concurrent-value-and-concurrent-closures.md),
[SE-0414](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0414-region-based-isolation.md),
[JEP 525](https://openjdk.org/jeps/525),
[JEP 444](https://openjdk.org/jeps/444),
[Python tasks](https://docs.python.org/3/library/asyncio-task.html),
[Scala capture checking](https://docs.scala-lang.org/scala3/reference/experimental/cc.html),
[Lean Std.Async](https://lean-lang.org/doc/api/Std/Async/ContextAsync.html).

Verification: [Hazel](https://hal.science/hal-03049514/document),
[AD library](https://arxiv.org/pdf/2112.07292),
[Osiris](https://iris-project.org/pdfs/2025-icfp-osiris.pdf),
[blaze](https://iris-project.org/pdfs/2026-popl-blaze.pdf),
[Affect](https://popl25.sigplan.org/details/POPL-2025-popl-research-papers/5/Affect-An-Affine-Type-and-Effect-System),
[one-shot continuations](https://xavierleroy.org/publi/call1cc-logic.pdf),
[Transfinite Iris](https://iris-project.org/transfinite-iris/),
[Trillium](https://arxiv.org/abs/2109.07863),
[Iron](https://iris-project.org/iron/),
[PulseCore](https://fstar-lang.org/papers/pulsecore-indirection-2025.pdf),
[nomicon on leaking](https://doc.rust-lang.org/nomicon/leaking.html).

Runtime and indirection:
[dyn](https://doc.rust-lang.org/std/keyword.dyn.html),
[P2300R10](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2024/p2300r10.html),
[Driesen and Hölzle](https://static.aminer.org/pdf/PDF/000/522/086/the_direct_cost_of_virtual_function_calls_in_c.pdf),
[Kim et al.](https://hps.ece.utexas.edu/pub/kim_isca07.pdf),
[static calls](https://lwn.net/Articles/815908/),
[LLVM type metadata](https://llvm.org/docs/TypeMetadata.html),
[libuv design](https://docs.libuv.org/en/v1.x/design.html).
