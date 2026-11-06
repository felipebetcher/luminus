"""Which places that read a global's declaration go on to read its body.

A place is a file and line that called `Signature::global`. It reads the body
when the function around it reads `.body` of a declaration. The glued value of
a global (`eval::global_value`) only holds the body: unfolding it is noted on
its own, so it counts as a read of the type.
"""
import re
import sys
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3] / "compiler"
FN = re.compile(r"^\s*(pub(\([a-z]+\))?\s+)?(const\s+)?(unsafe\s+)?fn\s+(\w+)")
BODY = re.compile(r"(\bdecl|\bd|\bglobal|\bfound|\bdeclared|\)\??)\.body\b|\|decl\|\s*decl\.body")
PRESENCE = re.compile(r"\.body\.is_(some|none)\(\)")
TYPE_ONLY = {("crates/lus_core/src/eval.rs", "global_value")}


@lru_cache(maxsize=None)
def lines_of(file):
    return (ROOT / file).read_text().splitlines()


@lru_cache(maxsize=None)
def kind_of(site):
    """`body` for a place that reads the body, `has` for one that reads only
    whether there is one, `type` for the rest."""
    file, line = site.rsplit(":", 1)
    line = int(line) - 1
    lines = lines_of(file)
    start = line
    while start >= 0 and not FN.match(lines[start]):
        start -= 1
    if start < 0:
        return "body"
    name = FN.match(lines[start]).group(5)
    if (file, name) in TYPE_ONLY:
        return "type"
    depth, end, opened = 0, start, False
    while end < len(lines):
        depth += lines[end].count("{") - lines[end].count("}")
        if "{" in lines[end]:
            opened = True
        if opened and depth <= 0:
            break
        end += 1
    found = [text for text in lines[start : end + 1] if BODY.search(text)]
    if not found:
        return "type"
    if all(PRESENCE.search(text) for text in found):
        return "has"
    return "body"


if __name__ == "__main__":
    import json

    sites = {}
    for path in sys.argv[1:]:
        for line in open(path):
            row = json.loads(line)
            if row["k"] != "item":
                continue
            for read in row["reads"]:
                if read[0] == "decl" and len(read) == 3:
                    sites[read[2]] = sites.get(read[2], 0) + 1
    for site, count in sorted(sites.items(), key=lambda kv: -kv[1]):
        print(f"{kind_of(site):4} {count:6d} {site}")
