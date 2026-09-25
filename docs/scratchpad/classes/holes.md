# A fact bound with `_` stays a hypothesis

Independent of the other files of the round. `recursion.md` relies on it in
one example. The spelling of the examples is the README's business.

## Decision

A `_` in a pattern, for an erased field whose type has a goal form of 3.1
(`Eq(Nat, ...)`, `Le`, `Lt`, `Not` of one of these, `Lex` over them, and an
`Eq` or `Not(Eq)` between machine values), keeps the fact in scope as an
anonymous hypothesis, the way an operator's equation is kept (2.12). The
sentence of 3.1 "a variable bound with `_` in a pattern is not in scope"
goes. An erased field that a pattern on a runtime value leaves out
(`labels.md` N5), `.Yes = lower < upper else { ... };`, is the same case:
the fact stays in scope as if the field were `_`.

## Why

The rule was a consequence and not a decision: `_` binds no name anywhere,
so there was no variable to be in scope, and `rationale.md` 3.1 gives no
reason for it. What it bought was small. Named facts read well, and the
error LUS3001 lists hypotheses by name; and dropping a fact was the one
knob on the cost of the procedure, which 3.1 says can double with each
truncated `sub` in play.

Against that, anonymous facts already exist and already feed the
arithmetic: `mid = lower + (upper - lower) / 2` leaves an equation in scope
with no name. There is no reason for the fact of a test, `yes(_) = i < n`,
to count for less than the fact of a `+`. And the rule is a trap: `yes(_)`
is what one writes for "I will not use this", and the checker was going to
use it.

## Rules

### H1. What is kept

At a pattern, every erased field matched by `_` whose type has a goal form
is a hypothesis for every hole in the scope of that pattern, exactly as if
it had been given a name. It is not a variable: it cannot be mentioned, and
a `_` still binds nothing. The same goes for `_` as a whole branch and for
`_` inside a nested pattern, `some((x, _))`.

A field whose type is not a goal form, a proof of `Acc` or a lemma about
`List`, is dropped as today: the procedure could not read it, and a fact
outside the fragment is used by name, through a lemma.

A statement `e;` whose value is erased and has a goal form
(`blocks.md` B2) keeps the fact the same way: `lemma(items);` is the
instance of the lemma in scope with no name, as `_ = lemma(items);` would
be.

### H2. How it is reported

LUS3001 lists hypotheses by name. An anonymous one is listed by origin: the
pattern and its position, "the proof of `i < n` bound by `_` at line N". The
counterexample is unchanged.

### H3. Cost

A kept fact that shares no atom with the goal, directly or through other
hypotheses, is set aside with the others and checked once for a
contradiction among them (3.1); one that shares an atom is read. A
`Not(Eq)` or a truncated `sub` in a kept fact is a case split in whichever
group it lands, so a kept fact is never free. The repair for a slow goal is
the one 3.1 already names: a lemma. That a fact bound with `_` is not in
scope stops being a way to have fewer.

Nothing runs: every fact concerned is class 0.

## Before and after

```
// binary_search.lus and lang.md 2.14: the name was only there for the hole
yes(nonempty) = lower < upper else { no(_) => (none, vector), };
yes(_) = lower < upper else { no(_) => (none, vector), };

yes(in_range) = index < count else { no(_) => (none, vector), };
(item, _, vector) = vec.get(vector, index, in_bounds = _);
yes(_) = index < count else { no(_) => (none, vector), };
(item, _, vector) = vec.get(vector, index, in_bounds = _);
```

A name stays where the fact is passed somewhere by hand, `search(vector,
mid + 1, upper, upper_ok)`, or where reading it in the source is the point.

## What each document does

- `lang.md` 3.1: the hypotheses bullet: "every erased variable in scope
  whose type has one of the goal forms, every such field matched by `_`, the
  erased fields of a record in scope, and the equations that operators leave
  behind". The sentence about `_` goes.
- `lang.md` 8: LUS3001 names an anonymous hypothesis by origin.
- `rationale.md` 3.1: this entry. Rejected: keeping the rule as the knob on
  cost; the lemma is the knob.
- `std/`, `examples/`: names that served only a hole may go. Not required.
- Compiler: the pattern checker records the type of a `_`-matched erased
  field with a goal form as a hypothesis with an origin instead of skipping
  it; the reporter prints the origin.

## Open

- Whether an `Eq(T, a, b)` between values that are not machine values is
  kept too. It is not a goal form; the procedure ignores it today by name as
  well, so nothing changes if it is kept. Simplest is to keep everything
  erased and let the procedure select, which is what it does with named
  variables.
