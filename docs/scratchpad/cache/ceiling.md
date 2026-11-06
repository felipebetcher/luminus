# How much a cache of one entry per statement keeps

Measured at main 4a99ba362 on the 4-core machine. A release build of a
probe wrote, for each top-level statement, what it read of what earlier
statements made (`lus_core::read_set`), and a fingerprint of every global,
type former, constructor and table at the end of the run; a script read
those files. The probe and the script are gone since the cache was built;
git has them at that commit. `sites.py` says which places that read a
declaration go on to read its body.

## What a statement reads

| read | where it is noted |
|---|---|
| the declaration of a global: type, kind, flags | `Signature::global` and the flag accessors, with the place that asked |
| the body of a global | `Lazy::peek` and `Lazy::run` of a glued global; a place that reads `.body` after `Signature::global` |
| whether a global has a body | a place that reads only `.body.is_some()` or `.is_none()` |
| a type former, a constructor | `Signature::type_con`, `Signature::ctor`, the class formulas |
| a table: builtins, statics, devices, actions | their accessors |
| a name of the top level, and what it reached | `Session::lookup`, `Session::member` |
| what the table of `check::closed` derives of a global | `Table::facts` |

The table of `check::closed` keeps what it found of a global across
statements, so a later statement asked it and read nothing the probe saw.
Treating its answer as a read of its own fixes that, and is also more
precise: a proof whose body changes keeps its facts, so its readers stay
valid. Every table of the run that keeps an answer across statements must be
treated so: each is a query of its own, with its own fingerprint.

## Bounds over the read graph

`std` whole at 80533e06a, 2703 statements, 35.7 s of elaboration. For each
statement, one edit of each kind; the share of the run's elaboration time
the entries of the other statements still cover. `cut`: a statement
elaborated again makes what it made before (early cutoff at the first
reader). `all`: every statement elaborated again changes everything it
makes, and the change runs on.

| edit | bound | mean | p10 | median | min |
|---|---|--:|--:|--:|--:|
| body, type kept | cut | 0.980 | 0.969 | 0.999 | 0.058 |
| body, type kept | all | 0.930 | 0.828 | 0.992 | 0.015 |
| type | cut | 0.956 | 0.891 | 0.996 | 0.000 |
| type | all | 0.878 | 0.550 | 0.955 | 0.000 |
| a new name that shadows | cut | 0.987 | 0.971 | 0.999 | 0.388 |
| a new name that shadows | all | 0.878 | 0.571 | 0.960 | 0.006 |

One file alone keeps less, since it has fewer leaves: body edits with
cutoff keep 0.929 of vec on average, 0.940 of channel and 0.964 of evented.

The low tail is the definitions the checker computes inside types: the
bodies of `Eq`, `Nat`, `Le`, `List`, `u64` and `length` are unfolded by 80
to 98% of the elaboration time of evented. A change to one of them changes
the meaning of every type that mentions it, so their readers must be read
again. That is the nature of dependent types, not of the cache.

## Real versions

Each pair is std before and after one commit of main, both checked by the
probe compiler. Old versions of std meet newer rules of the checker, so
some of their statements fail; a statement that failed has no body.

| commit | change | covered | elaborated again |
|---|---|--:|--:|
| 80533e06a | rounding: 87 lines; 35 failing lemmas fixed | 0.912 | 3.14 s of 35.7 s |
| fa7cc5e45 | stream: +109 −53 | 0.901 | 3.05 s of 31.0 s |
| 404b9ff0c | parts: 4 lines | 0.997 | 0.06 s of 23.6 s |

What is not covered is the statements whose text changed, and the readers
of whether a fixed lemma has a body.

Hand edits of std at 80533e06a:

| edit | covered | elaborated again |
|---|--:|--:|
| a blank line at the top of every module | 1.000 | 0 |
| a comment inside `std.vec.lend`, the costliest statement (2.2 s) | 0.929 | 2.11 s: `lend` alone |
| a new definition before the first one of `std.memory` | 1.000 | the new one |

An entry is keyed by module, name and text: a key with the place of the
statement among the module's items would miss every statement after an
insertion.

## Missed reads

A statement covered by an old entry whose globals, types, constructors or
diagnostics differ in the new run names a read the probe missed. There were
none in the six comparisons above, after the table of `check::closed` was
read as its own query.

## Holes

A hole is known by a hash of its goal and its hypotheses as the dump writes
them. Of the holes of the statements elaborated again in the comparisons,
every one had a problem the old run asked too: 562, 136, 72 and 18 holes.
Deciding holes is about half of elaboration, so a cache of decisions by
problem would cut the time of what is elaborated again by about half. The
key a real cache uses must be the problem as the decision reads it, with
the definitions in force, not the printed text.

## Cost of the probe

Off: vec 1.81 s against 1.73 s for main, best of 3 (the place of each
declaration read is passed to `Signature::global`). On: twice that, most of
it the printing of every term for the fingerprints. The core of vec and
channel is byte-identical with the probe off.

## Conclusion

Build layer 2 (an entry per statement) and layer 3 (a decision per
problem). With the read set above and every derived table as a query, an
edit elaborates again a few percent of a check, and the holes of what is
elaborated again were all decided before.
