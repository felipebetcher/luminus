# A cache of elaboration that survives edits

Goal: a check reuses what an earlier check made, in this worktree or in
another worktree of the same repository, and an edit invalidates only what
read what the edit changed.

`design.md` is the design now: one SQLite store per compiler for the
whole machine, entries by content with reads under a binding, BLAKE3-256,
libraries read by interface, verdicts of the kernel kept. It replaces what
follows where the two differ. Since the verdicts are kept, the store is
trusted as the compiler is. `prototype.md` is what is built so far.

## Design

Three layers, each keyed by content, never by position or by an id handed
out in order.

1. **Identity.** A definition is known by its qualified name. An entry
   names the globals it refers to by qualified name, through a table of
   local ids (as Unison's codebase does). Spans are relative to the start
   of the definition (as rustc does since PR 84373), so a line added above
   a definition does not touch its entry.
2. **One entry per definition, with early cutoff.** The key is a hash of
   the compiler and of the definition's text without positions. The entry
   records every read the elaboration made outside the definition, each
   with the fingerprint of what it read:
   - the type of a global;
   - the body of a global (an unfolding);
   - a flag of a global (action, ghost, checker, variadic, compile);
   - a name lookup and its answer, a failed one included (a new name can
     shadow);
   - the tables read in order: fuels, statics, devices, builtins, levels,
     what the passes found.

   An entry is taken when every fingerprint equals the current one. The
   fingerprint is a Merkle hash of the elaborated term, with globals by
   name. A definition elaborated again whose type and body come out with
   the same fingerprints leaves every later entry valid. Old entries stay,
   so switching branches reuses them. This is GHC's per-declaration usages,
   Zinc's name hashing and rustc's red-green, kept across processes.
3. **One entry per decided hole.** A decision of lang.md 3.1 is kept by a hash of
   its problem in canonical form: the goal and the hypotheses. An edit
   inside a definition then reuses the decisions of the holes the edit did
   not touch. Boogie does this per statement (Leino and Wüstholz, CAV
   2015), and measured 17% on average and 42% at best over its cache per
   procedure.

Storage: an entry is a few KB, and there are thousands. SQLite reads blobs
under about 100 KB faster than separate files
(https://www.sqlite.org/intern-v-extern-blob.html). WAL mode lets several
worktrees read and write at once, and entries are only ever inserted. A
file per module is the alternative, and a measurement decides.

Rejected: writing the checker as incremental Datalog or dataflow (DBSP,
differential dataflow). Unification, metas and Omega do not fit finite
monotone relations, and no checker with unification was found built that
way.

## Measurement before building

The ceiling first, with no cache built:

1. A probe prints, for each top-level definition, its name, the hash of its
   text, the fingerprints of its type and body, its elaboration time, and
   its full read set as above.
2. A simulation replays a sequence of versions: a definition is a hit where
   an earlier version had its key and every read fingerprint still holds.
3. Versions:
   - the git history of `std/`, `examples/` and `tests/build/`, checked
     by one fixed compiler;
   - synthetic edits over every definition: a body changed with its type
     kept, a type changed, a definition added at the top of a module, a
     line added above, a definition added whose name shadows another.

   `std/` is a small part of what the language will hold, so the numbers
   are a floor, read per kind of edit.
4. Holes: after an edit inside a definition, the share of its decisions
   whose problem hash was seen before.
5. A missed read gives a false hit. A mode that elaborates every hit
   anyway and compares the result finds each one.

## Saved work, not carried

Branch `backup/perf-checker-hash-dcvcfj` (7c587702) holds speedups made
over `perf/checker-hash` at bec1f457. Six of them are in `main` at
4a99ba362. These twelve are not:

- `perf(kernel)`: grow a list of more than two items in place.
- `perf(elab)`: check a last tracked lambda after the tokens of its call
  (changes lang.md 2.3 and rationale.md 2.3).
- `perf(elab)`: read the closure over a list of equations once per
  decision.
- `perf(elab)`: decide a goal asked quietly under the whole scope at once.
- `perf(kernel)`: check a program with several kernels at once, dealt by
  cost (`LUS_X_THREADS`).
- `perf(elab)`: run the passes over the core on a thread beside the
  elaborator.
- `perf(core)`: keep the term of each tuple type a quote writes.
- `perf(elab)`: keep a token read until what it asked of the scope changes
  (conflicts with `main` in the goldens `driver.core` and `halves.core`
  only).
- `perf(core)`: read the class of a written type off a summary.
- `perf(core)`: keep a class formula across changes to what came after it.
- `perf(kernel)`: the kernels share one copy of the store.
- `perf(elab)`: make the bodies of definitions in forked processes behind
  a declaration spine (`LUS_JOBS`). Its `lus_core::watch` records the reads
  of bodies a definition makes, and `parallel.rs` relocates what one
  definition left into the run: both are a start for the probe and for
  loading an entry.

The fix `fix(elab): compare a kept hypothesis with the scope with every
value written out` is not carried: `main` fixed the same fault in 96e67f016.
The other eleven apply to 4a99ba362 without a conflict, but were not built
there. Measured over bec1f457, best of 5, all of them together: vec −27%,
channel −19%, evented −19%, driver −18%, ring −21%; with `LUS_JOBS=3`,
evented −25% and ring −33%.
