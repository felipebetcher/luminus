"""Seconds of elaboration done again for an edit of each statement, with
early cutoff at the first reader: the distribution, and the costliest."""
import sys, statistics
sys.path.insert(0, sys.argv[2])
from simulate import Run, outputs
from collections import defaultdict
run = Run(sys.argv[1])
readers = defaultdict(set)
for at, item in enumerate(run.items):
    for t in item["targets"]:
        readers[t].add(at)
print(f"{len(run.items)} statements, {run.total()/1e9:.1f} s")
for edit in ("body", "type"):
    costs = []
    for at, item in enumerate(run.items):
        globals_, types, _ = run.made[at]
        if edit == "body":
            if types or not globals_:
                continue
            changed = {("body-of", g) for g in globals_}
        else:
            changed = outputs(run, at)
        hit = {at}
        for t in changed:
            hit |= readers.get(t, set())
        own = item["cost"]
        others = sum(run.items[h]["cost"] for h in hit if h != at)
        costs.append((others, own, len(hit) - 1, f'{item["m"]}.{item["name"]}'))
    xs = sorted(c[0] / 1e9 for c in costs)
    n = len(xs)
    print(f"\n{edit}: n={n}; readers done again, s: median {xs[n//2]:.3f}  p75 {xs[int(n*.75)]:.3f}  p90 {xs[int(n*.9)]:.3f}  p99 {xs[int(n*.99)]:.2f}  max {xs[-1]:.1f}  mean {statistics.mean(xs):.3f}")
    zero = sum(1 for x in xs if x == 0)
    print(f"  no reader done again: {zero} ({zero/n:.0%}); under 0.1 s: {sum(1 for x in xs if x < 0.1)/n:.0%}; under 1 s: {sum(1 for x in xs if x < 1)/n:.0%}")
    for others, own, k, name in sorted(costs, reverse=True)[:8]:
        print(f"  {name}: {others/1e9:.1f} s in {k} readers")
