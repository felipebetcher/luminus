"""Of the library a module reads, how much it reads: for each module, the
entities of other modules its statements read, against every statement of
the modules it reaches."""
import json, sys, collections
items = []
for l in open(sys.argv[1]):
    r = json.loads(l)
    if r["k"] == "item":
        items.append(r)
mod_of_item = collections.defaultdict(list)
for it in items:
    mod_of_item[it["m"]].append(it)
def ent_module(e):
    e = e.split(" ", 1)[-1]
    parts = e.split(".")
    for k in range(len(parts), 0, -1):
        m = ".".join(parts[:k])
        if m in mod_of_item:
            return m
    return None
reads = collections.defaultdict(set)   # module -> outside entities
deps = collections.defaultdict(set)
kinds = collections.Counter()
for it in items:
    for rd in it["reads"]:
        k = rd[0]
        if k in ("decl", "body", "has", "type", "ctor"):
            e = rd[1]
        elif k == "name":
            e = rd[3] if len(rd) > 3 and rd[3] else None
        else:
            continue
        if not e:
            continue
        m = ent_module(e)
        if m and m != it["m"]:
            reads[it["m"]].add((k if k in ("type", "ctor") else "g", e.split(" ", 1)[-1]))
            deps[it["m"]].add(m)
            if k == "body":
                kinds["body", it["m"]] += 1
def closure(m):
    seen, todo = set(), [m]
    while todo:
        x = todo.pop()
        for d in deps[x]:
            if d not in seen:
                seen.add(d); todo.append(d)
    return seen
rows = []
tot_read = tot_avail = 0
for m in mod_of_item:
    cl = closure(m)
    if not cl:
        continue
    avail = sum(len(mod_of_item[d]) for d in cl)
    used_globals = {e for k, e in reads[m] if k == "g"}
    bodies = set()
    for it in mod_of_item[m]:
        for rd in it["reads"]:
            if rd[0] == "body" and ent_module(rd[1]) != m:
                bodies.add(rd[1])
    rows.append((m, len(cl), avail, len(used_globals), len(bodies), len(mod_of_item[m])))
    tot_read += len(used_globals); tot_avail += avail
print("| module | its statements | modules reached | statements there | globals read | bodies read |")
print("|---|--:|--:|--:|--:|--:|")
for m, ncl, avail, used, bodies, own in sorted(rows, key=lambda r: -r[2]):
    print(f"| {m} | {own} | {ncl} | {avail} | {used} ({used/avail:.0%}) | {bodies} ({bodies/avail:.0%}) |")
print(f"\nall: {tot_read} of {tot_avail} = {tot_read/tot_avail:.1%}")
