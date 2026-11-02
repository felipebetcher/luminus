"""How much of a check a cache of one entry per top-level statement keeps.

Reads the files `LUS_READS` writes. With one file it applies, to each
statement in turn, an edit of each kind, and gives the share of the run's
elaboration time that the entries of the other statements still cover:

- `body`: the body of a definition changes, its type does not;
- `type`: everything the statement makes changes;
- `shadow`: a definition is added whose name is that of the statement.

Two bounds per edit. `cut`: a statement elaborated again makes what it made
before, so only those that read what the edit changed are elaborated again
(early cutoff at the first reader). `all`: every statement elaborated again
changes everything it makes, and the change runs on through every reader.

With two files, an old and a new version of the sources, it gives the share
of the new run that entries of the old one cover: a statement is covered when
its text is the same and everything it read holds as it was. A covered
statement whose own result differs names a read the probe missed.
"""
import json
import statistics
import sys
from collections import defaultdict

from sites import kind_of


class Run:
    def __init__(self, path):
        self.items = []
        self.globals = {}
        self.closed = {}
        self.global_at = {}
        self.types = {}
        self.type_at = {}
        self.ctors = {}
        self.ctor_at = {}
        self.tables = {}
        for line in open(path):
            row = json.loads(line)
            kind = row["k"]
            if kind == "item":
                self.items.append(row)
            elif kind == "global":
                self.globals[row["id"]] = (row["ty"], row["body"], row["flags"])
                self.closed[row["id"]] = row.get("closed")
                self.global_at[row["at"]] = row["id"]
            elif kind == "type":
                self.types[row["id"]] = row["fp"]
                self.type_at[row["at"]] = row["id"]
            elif kind == "ctor":
                self.ctors[row["id"]] = row["fp"]
                self.ctor_at[row["at"]] = row["id"]
            elif kind == "table":
                self.tables[row["id"]] = row["fp"]
        self.holes = []
        for line in open(path):
            row = json.loads(line)
            if row["k"] == "hole":
                self.holes.append(row)
        self.names = defaultdict(set)
        for item in self.items:
            item["targets"] = list(targets(item))
            item["cost"] = item["elab"] + item["left"]
            for read in item["reads"]:
                if read[0] == "name":
                    self.names[(read[1], read[2])].add(read[3])
        self.made = {}
        for at, item in enumerate(self.items):
            nxt = self.items[at + 1]["made"] if at + 1 < len(self.items) else None
            self.made[at] = made_by(self, item, nxt)

    def total(self):
        return sum(item["cost"] for item in self.items)

    def value(self, target):
        """What a target is in this run."""
        kind = target[0]
        if kind == "type-of":
            found = self.globals.get(target[1])
            return found and (found[0], found[2])
        if kind == "body-of":
            found = self.globals.get(target[1])
            return found and found[1]
        if kind == "has":
            found = self.globals.get(target[1])
            return found and found[1] is not None
        if kind == "type":
            return self.types.get(target[1])
        if kind == "ctor":
            return self.ctors.get(target[1])
        if kind == "table":
            return self.tables.get(target[1])
        if kind == "name":
            return frozenset(self.names.get((target[1], target[2]), ()))
        if kind == "derived":
            return self.closed.get(target[2])
        raise ValueError(target)


def targets(item):
    """What a statement read, as the targets whose value it depends on."""
    for read in item["reads"]:
        kind = read[0]
        if kind == "decl":
            yield ("type-of", read[1])
            if len(read) == 3:
                site = kind_of(read[2])
                if site == "body":
                    yield ("body-of", read[1])
                elif site == "has":
                    yield ("has", read[1])
        elif kind == "body":
            yield ("body-of", read[1])
        elif kind == "has":
            yield ("has", read[1])
        elif kind in ("type", "ctor", "table"):
            yield (kind, read[1])
        elif kind == "name":
            yield ("name", read[1], read[2])
        elif kind == "derived":
            yield ("derived", read[1], read[2])


def made_by(run, item, nxt):
    """The globals, types and constructors a statement made, by name."""
    g0, t0, c0 = item["made"]
    g1, t1, c1 = nxt if nxt else (max(run.global_at, default=-1) + 1, max(run.type_at, default=-1) + 1, max(run.ctor_at, default=-1) + 1)
    own = f'{item["m"]}.{item["name"]}'
    globals_ = {run.global_at[at] for at in range(g0, g1) if at in run.global_at}
    if own in run.globals:
        globals_.add(own)
    types = {run.type_at[at] for at in range(t0, t1) if at in run.type_at}
    ctors = {run.ctor_at[at] for at in range(c0, c1) if at in run.ctor_at}
    return globals_, types, ctors


def outputs(run, at):
    globals_, types, ctors = run.made[at]
    out = set()
    for g in globals_:
        out |= {("type-of", g), ("body-of", g), ("has", g), ("derived", "closed", g)}
    out |= {("type", t) for t in types}
    out |= {("ctor", c) for c in ctors}
    return out


def bounds(run):
    readers = defaultdict(set)
    for at, item in enumerate(run.items):
        for target in item["targets"]:
            readers[target].add(at)
    total = run.total()

    def dirty(start, changed, spread):
        hit = {start}
        todo = list(changed)
        seen = set(todo)
        while todo:
            target = todo.pop()
            for at in readers.get(target, ()):
                if at in hit:
                    continue
                hit.add(at)
                if spread:
                    for out in outputs(run, at):
                        if out not in seen:
                            seen.add(out)
                            todo.append(out)
        return hit

    results = defaultdict(list)
    for at, item in enumerate(run.items):
        globals_, types, _ = run.made[at]
        edits = {}
        if not types and globals_:
            edits["body"] = {("body-of", g) for g in globals_}
        edits["type"] = outputs(run, at)
        edits["shadow"] = {target for target in readers if target[0] == "name" and target[2] == item["name"]}
        for edit, changed in edits.items():
            for spread, bound in ((False, "cut"), (True, "all")):
                hit = dirty(at, changed, spread)
                redone = sum(run.items[h]["cost"] for h in hit) - (item["cost"] if edit == "shadow" else 0)
                results[(edit, bound)].append(1 - redone / total)
    return results


def compare(old, new):
    """The share of the new run that entries of the old one cover."""
    entries = {}
    for at, item in enumerate(old.items):
        key = (item["m"], item["name"], item["text"])
        entries[key] = (at, {target: old.value(target) for target in item["targets"]})
    covered = 0
    covered_items = set()
    missed = []
    why = defaultdict(int)
    for at, item in enumerate(new.items):
        key = (item["m"], item["name"], item["text"])
        if key not in entries:
            why["text"] += item["cost"]
            continue
        old_at, reads = entries[key]
        broken = [target for target, value in reads.items() if new.value(target) != value]
        if broken:
            why[broken[0][0]] += item["cost"]
            continue
        covered += item["cost"]
        covered_items.add(at)
        if result_of(old, old_at) != result_of(new, at):
            missed.append(item)
    return covered / new.total(), why, missed, covered_items


def holes_of(run):
    """Each hole with the statement it is in, by place."""
    spans = defaultdict(list)
    for at, item in enumerate(run.items):
        if "span" in item:
            spans[item["m"]].append((item["span"][0], item["span"][1], at))
    found = []
    for hole in run.holes:
        owner = next((at for start, end, at in spans[hole["m"]] if start <= hole["pos"] < end), None)
        found.append((owner, hole["key"]))
    return found


def compare_holes(old, new, covered_items):
    """Of the holes of statements the old entries do not cover, the share
    whose problem the old run asked too."""
    seen = {key for _, key in holes_of(old)}
    redone = [key for owner, key in holes_of(new) if owner not in covered_items]
    if not redone:
        return 0, 0
    return len(redone), sum(key in seen for key in redone) / len(redone)


def result_of(run, at):
    globals_, types, ctors = run.made[at]
    return (
        run.items[at].get("said"),
        sorted((g, run.globals[g]) for g in globals_),
        sorted((t, run.types[t]) for t in types),
        sorted((c, run.ctors[c]) for c in ctors),
    )


def summary(values):
    values = sorted(values)
    n = len(values)
    return f"mean {statistics.mean(values):.3f}  p10 {values[n // 10]:.3f}  median {values[n // 2]:.3f}  min {values[0]:.3f}"


if __name__ == "__main__":
    if len(sys.argv) == 2:
        run = Run(sys.argv[1])
        print(f"{len(run.items)} statements, {run.total() / 1e9:.2f} s of elaboration")
        for (edit, bound), values in sorted(bounds(run).items()):
            print(f"{edit:6} {bound:3}  n={len(values):4}  kept: {summary(values)}")
    else:
        old, new = Run(sys.argv[1]), Run(sys.argv[2])
        share, why, missed, covered_items = compare(old, new)
        redone = sum(item["cost"] for at, item in enumerate(new.items) if at not in covered_items)
        print(f"covered {share:.3f} of {new.total() / 1e9:.2f} s; elaborated again {redone / 1e9:.2f} s")
        count, seen = compare_holes(old, new, covered_items)
        if count:
            print(f"holes in statements elaborated again: {count}, problem asked before: {seen:.3f}")
        for reason, cost in sorted(why.items(), key=lambda kv: -kv[1]):
            print(f"  not covered, {reason}: {cost / new.total():.3f}")
        print(f"covered with a different result: {len(missed)}")
        for item in missed[:20]:
            print(f'  {item["m"]}.{item["name"]}')
