# The cache of elaboration as built

`LUS_CACHE_DIR=<dir>` turns it on; every worktree can name the same
directory. `LUS_CACHE_SAY=1` says what a run took and wrote, and
`LUS_CACHE_DEBUG=1` why an entry was not taken. With neither set, nothing
changes: the tests of `lus_elab` (1794) and `lus_core` (1236) pass.

## What an entry holds

One file per entry, under a directory named by a hash of the compiler
(its version and the size and time of its binary), the statement's key
(module, item, declaration or definition) and its text. An entry holds:

- the body, and the type when the statement wrote none, as a piece of the
  store (`lus_core::store::portable`), each node with the bytes of its
  statement it came from;
- the type formers and constructors the statement made;
- the universe levels the body made and their constraints;
- the fuels its statement ended with, counted from the place of its value;
- what the passes found of it when it is alone in its group, and which way
  the passes ran;
- every read the elaboration made of what earlier statements made, and of
  the passes over it, each with a hash of what it read.

A thing a statement makes is known by the statement and its place among
what the statement made. A decided hole the table of builtins holds by its
id, an equation of a machine extern, is known by its place in the table.

## When an entry is taken

The statement's text and the hash of the type its declaration gave are the
same, and every read reads the same now; the reads of the passes are asked
when the passes would run. Then the body, the types and the levels are made
again at the ids the piece named them by, and the run goes on: the steps
after the body and the kernel run on it.

Not kept: a part of an `async` function, a statement that says anything, a
body that makes a global other than its own.

## Evidence

- std and examples, checked with no cache, with a cache being written and
  with the cache written: the same diagnostics, byte for byte; the same
  core for vec, evented, rounding, prelude, memory, channel, bytes, ring and
  examples/widths.
- Three commits of main, the cache written by the version before:
  diagnostics and the core of the module changed the same as with no cache.
- std/evented.lus alone from a cache written by std and examples: every
  statement taken.

## Times

Best of two on the 4-core machine, one check each:

| | no cache | writing | taken |
|---|--:|--:|--:|
| std/vec.lus | 1.89 s | 2.24 s | 0.66 s |
| std/channel.lus | 5.03 s | 6.62 s | 2.14 s |
| std/evented.lus | 9.73 s | 11.77 s | 3.42 s |
| std and examples | 28 s | 35 s | 10.4 s |

After the commit that changed the file, from the cache of the version
before: memory.lus 18.7 s to 4.0 s, stream.lus 22.4 s to 6.8 s,
rounding.lus 28.6 s to 12.3 s.

Of a check of evented from the cache, the kernel is 2.4 s and the
elaborator 1.1 s.

## Left

- Decided holes by their problem, for the statements elaborated again: the
  decision reads its whole scope, the definitions in force and the lemmas
  of the library, and the key must be all of it.
- The kernel checks every definition again in every run.
- No entry is ever removed from the directory.
