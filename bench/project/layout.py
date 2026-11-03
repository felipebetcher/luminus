"""Print the shape of the project: modules and lines per layer, the depth of
the import graph, and the most imported modules.

usage: python3 -I layout.py [LUS]
LUS is the compiler (default: the release build of the compiler in this repository). The
graph is read from `lus dump modules`, so it is the graph the checker loads.
"""
import collections, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LUS = sys.argv[1] if len(sys.argv) > 1 else os.path.normpath(os.path.join(HERE, '..', '..', 'compiler', 'target', 'release', 'lus'))
STD = os.path.normpath(os.path.join(HERE, '..', '..', 'std'))
ROOTS = ['--root', f'std={STD}', '--root', 'tessera=vendor/tessera', '--root', 'bourse=bourse']

env = dict(os.environ, LUS_CACHE='off')
out = subprocess.run([LUS, 'dump', 'modules', *ROOTS, 'vendor/tessera', 'bourse'],
                     cwd=HERE, capture_output=True, text=True, env=env, check=True).stdout

edges, paths, module = collections.defaultdict(set), {}, None
for line in out.splitlines():
    if line.startswith('module '):
        module = line.split()[1]
        edges[module]
    elif line.startswith('  path ') and module:
        paths[module] = line.split(None, 1)[1]
    elif line.startswith('  reaches ') and module:
        target = line.split()[1]
        if not target.startswith('std.'):
            edges[module].add(target)

ours = sorted(m for m in edges if not m.startswith('std.'))


def layer(m):
    parts = m.split('.')
    return parts[0] if parts[0] == 'tessera' else '.'.join(parts[:2])


def lines(m):
    with open(os.path.join(HERE, paths[m])) as f:
        return sum(1 for _ in f)


depth = {}


def deep(m):
    if m not in depth:
        depth[m] = 1 + max((deep(t) for t in edges[m]), default=0)
    return depth[m]


importers = collections.Counter(t for m in ours for t in edges[m])
reach = {}


def closure(m):
    if m not in reach:
        reach[m] = set(edges[m]).union(*(closure(t) for t in edges[m]))
    return reach[m]


reached_by = collections.Counter(t for m in ours for t in closure(m))

by_layer = collections.defaultdict(list)
for m in ours:
    by_layer[layer(m)].append(m)
print(f'{"layer":16} {"modules":>7} {"lines":>7}')
for name in sorted(by_layer):
    ms = by_layer[name]
    print(f'{name:16} {len(ms):7} {sum(lines(m) for m in ms):7}')
app = [m for m in ours if m.startswith('bourse.')]
lib = [m for m in ours if m.startswith('tessera.')]
print(f'{"bourse":16} {len(app):7} {sum(lines(m) for m in app):7}')
print(f'{"tessera":16} {len(lib):7} {sum(lines(m) for m in lib):7}')
longest = max(ours, key=deep)
chain, m = [longest], longest
while edges[m]:
    m = max(edges[m], key=deep)
    chain.append(m)
print(f'import depth (modules on the longest chain): {deep(longest)}')
print('  ' + ' -> '.join(chain))
print(f'app modules that import tessera directly: '
      f'{sum(1 for m in app if any(t.startswith("tessera.") for t in edges[m]))} of {len(app)}')
print('most imported (direct importers, modules that reach it):')
for m, n in importers.most_common(12):
    print(f'  {m:34} {n:3} {reached_by[m]:4}')
