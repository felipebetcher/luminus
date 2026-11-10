# bourse: a realistic Luminus project

An exchange written in Luminus (`bourse/`, 43 modules), on top of `std` and of a
third-party library (`vendor/tessera/`, 21 modules: containers, parsing,
encoding, hashing, numeric code with its proofs). It exists so that a cache of
checking can be measured on the work a real user does.

Check everything:

```
../../compiler/target/release/lus check --root std=../../std \
    --root tessera=vendor/tessera --root bourse=bourse vendor/tessera bourse
```

- `bourse/core`: shared types, limits, faults, ids, clock (`core.types` is
  imported by 40 of the 43 modules).
- `bourse/util`: validation, scans, money, rates, codec, digests, text, log.
- `bourse/domain`: orders, levels, book, matching, auction, quotes; fees,
  ledger, positions, risk, margin, settlement; candles, tape, statistics,
  journal.
- `bourse/service`: engine, gateway, feed, sessions and scheduler (async),
  recorder, recovery, clearing, reports.
- `bourse/bin`: `server`, `replay`, `stress`, `report`, `audit`, each with a
  `main`.

`python3 -I layout.py` prints the modules and lines per layer, the longest
import chain and the most imported modules. `edits.py` holds the edits of a
session: `apply(name, root)` applies one to a copy of the project under
`root`, `EDITS` lists them, and `python3 -I edits.py [NAME...]` checks each
on a fresh copy.

The project is written in the language of main c39a57aaf. That compiler checks it with 114 errors, all LUS9002, and no other. They are a defect of the kernel: a function that binds the result of a call returning a record whose field bounds a word by a literal of 100 or more, as `natural(price) <= natural(max_price)`, is refused. The minimal cases are in Board file f_08o8lj443h. A full check takes about two to three minutes and peaks near 3.2 GB.
