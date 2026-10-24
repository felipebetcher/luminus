"""Rewrites `builtins.field = Some(x);` into `builtins.set(Known::K, Found::Kind(x));`."""
import re, sys, glob, os
root = sys.argv[1]
apply = '--apply' in sys.argv
lib = open(os.path.join(root, 'lus_core/src/library.rs')).read()
table = lib[lib.index('table! {'):]
row = re.compile(r'^\s+([A-Z]\w*):\s+"[^"]*" "[^"]*" (Global|Type|Ctor)(?:\((\w+)\))?\s*(?:=>\s*(\w+)(?:\[(\d+)\])?)?;', re.M)
where = {}
for m in row.finditer(table):
    known, kind, _, field, slot = m.groups()
    if field:
        where[(field, None if slot is None else int(slot))] = (known, kind)
excluded = {
    'lus_core/src/check/action.rs', 'lus_core/src/check/erased.rs', 'lus_core/src/check/nosize.rs',
    'lus_core/src/check/positivity.rs', 'lus_core/src/check/typing.rs',
    'lus_core/src/eval.rs', 'lus_core/src/index_unify.rs', 'lus_core/src/quote.rs', 'lus_core/src/strict.rs',
    'lus_core/src/valid.rs', 'lus_core/src/value.rs', 'lus_core/src/walk.rs', 'lus_core/src/zonk.rs',
    'lus_core/tests/nosize.rs', 'lus_core/tests/typing.rs', 'lus_core/src/signature.rs', 'lus_core/src/library.rs',
    'lus_elab/src/unify/rename.rs', 'lus_elab/src/matching.rs', 'lus_kernel/tests/agree.rs',
    'lus_kernel/src/matching.rs', 'lus_cli/tests/check.rs',
}
start = re.compile(r'((?<![\w.])builtins(?:_mut\(\))?|(?<=\.)builtins_mut\(\))\.(\w+)(?:\[(\d+)\])? = Some\(')
total = 0
for path in sorted(glob.glob(os.path.join(root, '*/**/*.rs'), recursive=True)):
    rel = os.path.relpath(path, root)
    if rel in excluded:
        continue
    text = open(path).read()
    out, at, count = [], 0, 0
    for m in start.finditer(text):
        if m.start() < at:
            continue
        key = (m.group(2), None if m.group(3) is None else int(m.group(3)))
        if key not in where:
            continue
        # The argument of `Some`, to its closing parenthesis.
        depth, k = 1, m.end()
        while depth and k < len(text):
            depth += {'(': 1, ')': -1}.get(text[k], 0)
            k += 1
        if not text[k:].startswith(';'):
            continue
        known, kind = where[key]
        inner = text[m.end():k - 1]
        out.append(text[at:m.start()])
        out.append(f'{m.group(1)}.set(Known::{known}, Found::{kind}({inner}));')
        at = k + 1
        count += 1
    if count:
        out.append(text[at:])
        new = ''.join(out)
        total += count
        print(f'{count:5} {rel}')
        if apply:
            crate = rel.split('/')[0]
            base = 'crate' if crate == 'lus_core' and '/src/' in rel else 'lus_core'
            lines = new.split('\n')
            need = [n for n in ('Found', 'Known') if not re.search(rf'library::(\{{[^}}]*\b{n}\b|{n}\b)', new)]
            if need:
                use = f'use {base}::library::' + (need[0] if len(need) == 1 else '{' + ', '.join(need) + '}') + ';'
                tops = [i for i, l in enumerate(lines) if l.startswith(f'use {base}::')] or [i for i, l in enumerate(lines) if l.startswith('use ')]
                i = tops[-1]
                while not lines[i].rstrip().endswith(';'):
                    i += 1
                lines.insert(i + 1, use)
            open(path, 'w').write('\n'.join(lines))
print('total', total)
