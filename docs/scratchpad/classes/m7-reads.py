"""Rewrites the reads of the fields of `Builtins` into lookups by `Known`."""
import re, sys, glob, os
root = sys.argv[1]
apply = '--apply' in sys.argv
lib = open(os.path.join(root, 'lus_core/src/library.rs')).read()
table = lib[lib.index('table! {'):]
row = re.compile(r'^\s+([A-Z]\w*):\s+"[^"]*" "[^"]*" (Global|Type|Ctor)(?:\((\w+)\))?\s*(?:=>\s*(\w+)(?:\[(\d+)\])?)?;', re.M)
method = {'Global': 'global', 'Type': 'type_con', 'Ctor': 'ctor'}
scalar = {}   # field -> (Known, method)
slotted = {}  # (field, slot) -> (Known, method)
arrays = {}   # field -> method of the kind
for m in row.finditer(table):
    known, kind, _, field, slot = m.groups()
    if not field:
        continue
    if slot is None:
        assert field not in scalar, field
        scalar[field] = (known, method[kind])
    else:
        slotted[(field, int(slot))] = (known, method[kind])
        arrays[field] = method[kind]
groups = {f: f.upper() for f in arrays}
excluded = {
    'lus_core/src/check/action.rs', 'lus_core/src/check/erased.rs', 'lus_core/src/check/nosize.rs',
    'lus_core/src/check/positivity.rs', 'lus_core/src/check/typing.rs',
    'lus_core/src/eval.rs', 'lus_core/src/index_unify.rs', 'lus_core/src/quote.rs', 'lus_core/src/strict.rs',
    'lus_core/src/valid.rs', 'lus_core/src/value.rs', 'lus_core/src/walk.rs', 'lus_core/src/zonk.rs',
    'lus_core/tests/nosize.rs', 'lus_core/tests/typing.rs', 'lus_core/src/signature.rs', 'lus_core/src/library.rs',
    'lus_elab/src/unify/rename.rs', 'lus_elab/src/matching.rs',
    'lus_kernel/tests/agree.rs',     'lus_kernel/src/matching.rs', 'lus_cli/tests/check.rs', }
recv = r'(?<![\w.])((?:self\.)?builtins(?:\(\))?)'
pat = re.compile(recv + r'\.(\w+)(?:\[(\d+)\])?(?!\w)(?!\s*\()')
total = 0
for path in sorted(glob.glob(os.path.join(root, '*/**/*.rs'), recursive=True)):
    rel = os.path.relpath(path, root)
    if rel in excluded:
        continue
    text = open(path).read()
    count = 0
    def sub(m):
        global count
        r, field, slot = m.group(1), m.group(2), m.group(3)
        after = text[m.end():m.end() + 4]
        # A write stays: the fields are what the table is held in until the end.
        if re.match(r'\s*=[^=]', after):
            return m.group(0)
        # So does a write through an index the source computes.
        if re.match(r'\[[^\]\n]*\]\s*=[^=]', text[m.end():m.end() + 120]):
            return m.group(0)
        before = text[max(0, m.start() - 5):m.start()]
        if before.endswith('&mut '):
            return m.group(0)
        if slot is not None and (field, int(slot)) in slotted:
            known, meth = slotted[(field, int(slot))]
        elif slot is None and field in scalar:
            known, meth = scalar[field]
        elif slot is None and field in arrays:
            count += 1
            return f'{r}.{arrays[field]}s(Known::{groups[field]})'
        else:
            return m.group(0)
        count += 1
        return f'{r}.{meth}(Known::{known})'
    new = pat.sub(sub, text)
    if count:
        total += count
        print(f'{count:5} {rel}')
        if apply:
            crate = rel.split('/')[0]
            use = 'use crate::library::Known;' if crate == 'lus_core' and '/src/' in rel else 'use lus_core::library::Known;'
            if 'library::Known' not in new and not re.search(r'library::\{[^}]*\bKnown\b', new):
                lines = new.split('\n')
                at = max((i for i, l in enumerate(lines) if l.startswith('use ')), default=None)
                # A `use` may run over several lines: the new one goes after its `;`.
                while at is not None and not lines[at].rstrip().endswith(';'):
                    at += 1
                if at is None:
                    # A test module: the use goes after `use super::*;`.
                    at = next(i for i, l in enumerate(lines) if 'use super::*;' in l)
                    lines.insert(at + 1, lines[at].replace('use super::*;', use))
                else:
                    lines.insert(at + 1, use)
                new = '\n'.join(lines)
            open(path, 'w').write(new)
print('total', total)
