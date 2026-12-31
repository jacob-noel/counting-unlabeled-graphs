"""Materialize the pinned GraphIso import closure for this project's Lean version."""

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

REV = '70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a'
MANIFEST = Path(__file__).with_name('lean437.json')
IMPORT = re.compile(r'^(?:(?:public|meta) )*import +(GraphIso[.A-Za-z0-9_]+)', re.M)
EDIT_COUNTS = {'Groups/PCore': 5, 'Groups/LinearPGroup': 5, 'Graph/Twins': 8, 'Groups/Coprime': 11}


def apply_edits(name, source, entry):
    """Require each original line exactly once, at the stated one-based position."""
    edits = entry['edits']
    if len(edits) != EDIT_COUNTS[name]:
        raise ValueError(f'{name}: expected {EDIT_COUNTS[name]} edits, got {len(edits)}')
    lines = source.split('\n')
    last = 0
    for number, old, new in edits:
        if not last < number <= len(lines) or old == new or '\n' in new:
            raise ValueError(f'{name}:{number}: invalid line edit')
        if lines[number - 1] != old or lines.count(old) != 1:
            raise ValueError(f'{name}:{number}: expected one exact match for {old!r}')
        lines[number - 1] = new
        last = number
    result = '\n'.join(lines)
    if sha256(result.encode('utf-8')).hexdigest() != entry['sha256']:
        raise ValueError(f'{name}: edited source differs from the checked SHA-256')
    return result


def sources(repo, work):
    """Read only the pinned Lean blobs. Never load the external Lake project."""
    changes = json.loads(MANIFEST.read_text(encoding='utf-8'))
    if changes.keys() != EDIT_COUNTS.keys():
        raise ValueError('Expected compatibility edits for exactly the four pinned modules')
    graph = {}
    todo = ['GraphIso.Solver.ValenceBounded', 'GraphIso.Solver.LuksBounded', 'GraphIso.TM.Main',
            'GraphIso.Coherent.ListProg']
    while todo:
        module = todo.pop()
        if module in graph:
            continue
        name = module.replace('.', '/')
        source = subprocess.check_output(
            ['git', '-C', repo, '--no-replace-objects', 'cat-file', 'blob',
             f'{REV}:lean/{name}.lean']).decode('utf-8')
        key = name.removeprefix('GraphIso/')
        if key in changes:
            source = apply_edits(key, source, changes.pop(key))
        path = work / (name + '.lean')
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(source.encode('utf-8'))
        graph[module] = set(IMPORT.findall(source))
        todo.extend(graph[module])
    if changes:
        raise ValueError(f'Unused compatibility edits: {list(changes)}')
    return graph


def prepare(repo, work):
    modules = sources(repo, work)
    expected = {work / (m.replace('.', '/') + '.lean') for m in modules}
    if len(modules) != 149 or set(work.rglob('*.lean')) != expected:
        raise ValueError('Expected exactly the 149 pinned GraphIso source files')
    print(f'Prepared {len(modules)} GraphIso modules at {REV} with {MANIFEST.name}.', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 3 or not sys.argv[1]:
        sys.exit('Usage: python3 experiments/lee/prepare.py REPO WORK')
    prepare(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
