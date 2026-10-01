# The certificate of 3.1, with the rational sort

The text `lang.md` 3.1 has to have for a problem and its certificate, from
the writer of the rational arithmetic. A checker written from it alone
accepts what the checker of `lus_core` accepts, but for one corner named at
the end. Until it is in `lang.md`, this file is what the kernel is written
from. The two rules marked "(proposed)" in the first draft are taken: the
factor that clears fractions, and where the facts `p > 0` are stated.

## The text

**The problem.** A goal and its hypotheses are read as a problem: unknowns,
facts, differences and guarded facts.

An unknown has a number, from zero, and one of two sorts. An unknown of the
integer sort stands for a natural number. An unknown of the rational sort
stands for a rational, of either sign. A `Part` atom is an unknown of the
rational sort. So is a `part_of` of two parts that are not literals: the
problem says nothing of what it is a product of.

A term is a constant and a coefficient for each unknown it names. The
constant and the coefficients are whole numbers, in both sorts. Two terms are
the same when they have the same constant and the same coefficient for every
unknown.

A fact is a term `t` and means `t >= 0`. A fact may be strict, and then it
means `t > 0`. A fact names unknowns of one sort only. A strict fact names no
unknown of the integer sort: over integers `a < b` is the fact
`b - a - 1 >= 0`. A fact with no unknown is of neither sort, and may be
strict.

A fact over parts is brought to whole coefficients before it is stated. It is
multiplied by the least common multiple of the denominators of its
coefficients and its constant, and by nothing else. `PartLe(p, 1/2)` is
`1 - 2p >= 0`. `PartLt(part_half(p), q)` is `2q - p > 0`. An `Eq` between
parts is two facts that are not strict, `t >= 0` and `-t >= 0`.

A difference is a term `t` and means `t != 0`. It names unknowns of one sort
only, and exists in both sorts. `Not(Eq(a, b))` is the difference `a - b`,
over `Nat` and over `Part`.

A guarded fact is a guard `g` and a list of terms, and means: when `g >= 0`,
every term of the list is at least zero. It exists over integers only: no
term of it names an unknown of the rational sort. A truncated `sub` is two
guarded facts.

Every unknown of the integer sort carries `x >= 0`. It is not a fact of the
problem and has no number. An unknown of the rational sort carries nothing.
That a part is above zero is a strict fact of the problem, `p > 0`, stated
for every `Part` atom and every product, and it has a number like any other
fact.

**Problems that are refused.** A problem is refused before any step when:

- a term names an unknown the problem does not have;
- a fact or a difference names unknowns of both sorts;
- a strict fact names an unknown of the integer sort;
- the guard or a term of a guarded fact names an unknown of the rational
  sort.

A refused problem has no proof and no counterexample. It is a fault of the
compiler.

**Numbering.** Unknowns are numbered from zero in the order the reading
first meets them. Facts are numbered from zero in the order they are stated,
strict or not, in one list. Differences are numbered from zero in their own
list, and guarded facts in theirs. The facts `p > 0` are stated where the
bounds of the atoms `nat(x)` are stated, in the order of the unknowns.

A step names a fact in one of three ways: a fact of the problem by its
number; the `x >= 0` of an unknown of the integer sort by the number of the
unknown; a derived fact by its number. Derived facts are numbered from zero
along a branch, from the root down. A step that derives `n` facts gives them
the next `n` numbers, in order. Each side of a split starts with the facts
derived above the split and with one more, which has the same number on both
sides. What one side derives is not in scope on the other.

**Facts in hand.** A fact in hand is a term, strict or not, and a sort.

- A fact of the problem is of the rational sort when it is strict or names
  an unknown of the rational sort. Otherwise it is of the integer sort. It is
  strict when the problem says so.
- The `x >= 0` of an unknown of the integer sort is the term `x`, not strict,
  of the integer sort. An unknown of the rational sort has none, and a step
  that names one is refused.
- A derived fact has the sort of the step that derived it.

A fact of the integer sort has whole coefficients and a whole constant, and
is never strict. A derived fact of the rational sort may have fractions as
coefficients and as constant.

A step over integers reads a fact of the integer sort and no other. A step
over rationals reads a fact of the rational sort, and a fact of the problem
that has no unknown. A step that names a fact that is not in scope, or one it
does not read, is refused, even where it multiplies that fact by zero.

**Steps over integers.**

- *Add.* It names facts, each with a natural number. It derives one fact of
  the integer sort: the sum of the terms, each times its number. With no
  fact named it derives `0 >= 0`.
- *Divide.* It names one fact and a natural number `d`. `d` is above zero and
  divides every coefficient of the fact. It derives one fact of the integer
  sort: each coefficient divided by `d`, and the constant divided by `d` and
  rounded towards minus infinity. A fact with no unknown is divided by any
  `d` above zero.
- *Split.* It gives a term `t` and a whole number `c`. `t` names no unknown
  of the rational sort. It has two sides. The low side starts with the fact
  `c - t >= 0`, the high side with the fact `t - c - 1 >= 0`, both of the
  integer sort. The certificate holds when both sides hold.
- *Use.* It names a guarded fact of the problem and one fact in hand. The
  fact in hand is the guard itself, the same term. It derives each term of
  the guarded fact, in order, as a fact of the integer sort.

**Steps over rationals.**

- *Add over rationals.* It names facts, each with a rational that is not
  below zero. It derives one fact of the rational sort. Its constant is the
  sum of the constants, each times its multiplier, and its coefficient for
  an unknown is the sum of the coefficients, each times its multiplier,
  exact. An unknown whose coefficient comes to zero is not in the fact.
  Nothing is scaled back to whole numbers. The fact is strict when one of
  the facts with a multiplier above zero is strict. A fact with multiplier
  zero adds nothing and no strictness. With no fact named it derives
  `0 >= 0`.
- *Split over rationals.* It gives a term `t` and a rational `c`. `t` names
  no unknown of the integer sort. The low side starts with the fact
  `c - t >= 0`, not strict. The high side starts with the fact `t - c > 0`,
  strict. Both are of the rational sort. Nothing is added to `c`.

No step over rationals rounds. *Divide* reads no fact of the rational sort,
so a certificate that rounds an inequality with a rational unknown in it is
refused.

**Ends.** A branch ends in one of three ways.

- *At a constant below zero.* It names one fact in hand, of either sort,
  strict or not. The fact has no unknown and its constant is below zero.
- *At `0 < 0`.* It names one fact in hand of the rational sort. The fact is
  strict, has no unknown, and its constant is zero or below.
- *At a difference.* It names a difference `t` of the problem and two facts
  in hand, of either sort, strict or not. The term of the first is `t` and
  the term of the second is `-t`. The two are named in that order.

A certificate is nested at most 10,000 steps deep. Past that it is refused
as a limit of the compiler.

**A difference over rationals.** `t != 0` over rationals holds when `t` is
below zero or above zero. The procedure reads a difference only when the
values it found make `t` zero. It then decides the problem twice, once with
`-t > 0` and once with `t > 0`. A solution of either is a counterexample.
When neither has one, the certificate is a split over rationals on `-t` at
zero. Its high side holds `-t > 0` and is the first refutation. Its low side
holds `t >= 0` and is a split over rationals on `t` at zero. The high side of
that one holds `t > 0` and is the second refutation. Its low side holds
`-t >= 0`, and ends at the difference, with `t >= 0` and `-t >= 0` in hand.
A certificate may also end at a difference with no split, where both facts
are in hand already.

**A counterexample** gives each unknown of the integer sort a natural number
and each unknown of the rational sort a rational. A rational is shown as
`m/n` in lowest terms, and as `m` when `n` is one.

## Sentences of 3.1 that are out of date

- "An unknown of the first is an integer, and a `Nat` is one that is at
  least zero." Until `Int` is read: "An unknown of the first stands for a
  natural number and carries `x >= 0`." When `Int` comes, the bound becomes
  a fact, as it is for parts.
- "Of `Part`, the literals, `part_sum`, `part_half`, and `part_of` with a
  literal on one side are interpreted." Add that a fact over parts is
  multiplied by the least common multiple of its denominators.
- "Built in. … That a part is above zero." It is a strict fact of the
  problem, for every `Part` atom and every product, and it is numbered.
- "A goal outside the fragment (a product of two variables, …)": a product
  of two `Nat` variables. A product of two parts is one unknown.
- "A certificate is a tree of four steps": six, four over integers and two
  over rationals.
- "Add inequalities, each multiplied by a number that is not negative":
  a natural number over integers, a rational over rationals.
- "End a branch at `0 <= -1`": at a fact with no unknown that cannot hold,
  `0 <= -c` with `c` above zero, or over rationals `0 < 0`.
- "`Not(Eq(a, b))` over `Nat` is `a != b`": over `Nat` and over `Part`.
- The paragraph "Each unknown of a certificate has its sort. …" is true and
  too little to write a checker from. The text above replaces it.

## Where the code of `lus_core` differs from the text

- A step over rationals also reads a derived fact of the integer sort that
  has no unknown. The text refuses it. `lus_core` is brought to the text
  when parts are wired to the core.
