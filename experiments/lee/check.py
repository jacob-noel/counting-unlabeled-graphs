"""Check the Lee experiment against an immutable local source revision."""

from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

REV = '70d55e26b7fbf8a8725b5faf65c3372a2aa5c26a'
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIBRARIES = [
    'Specification',
    'CslibFrontier.Computability.Machines.Turing.TM2.PolyTime',
    'CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime',
    'CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure',
    'Mathlib.Algebra.Module.ZMod',
    'Mathlib.Data.List.FinRange',
    'Mathlib.Data.List.Lex',
    'Mathlib.Data.Finset.Sort',
    'GraphCounting.Wilf.DegreeLeaves',
    'GraphCounting.Wilf.DegreeSignedReader',
    'GraphCounting.Wilf.DegreeCorollaries',
    'GraphCounting.Wilf.DegreeQueries',
    'GraphCounting.Wilf.DegreeReflectionUniform',
    'CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div',
    'GraphCounting.Wilf.FiniteGraphs',
    'Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected',
    'Mathlib.Computability.TuringMachine.Computable',
    'Mathlib.GroupTheory.Abelianization.Finite',
    'Mathlib.GroupTheory.Nilpotent',
    'Mathlib.GroupTheory.Perm.Support',
    'Mathlib.GroupTheory.SpecificGroups.Alternating.Simple',
    'Mathlib.NumberTheory.Padics.PadicVal.Basic',
    'Mathlib.RepresentationTheory.Maschke',
]
IMPORT = re.compile(r'^(?:(?:public|meta) )*import +(GraphIso[.A-Za-z0-9_]+)', re.M)


def sources(repo, work):
    """Read only the pinned Lean files. Never load the external Lake project."""
    changes = json.loads((HERE / 'lean437.json').read_text())
    graph = {}
    todo = ['GraphIso.Solver.ValenceBounded', 'GraphIso.Solver.LuksBounded', 'GraphIso.TM.Main',
            'GraphIso.Coherent.ListProg']
    while todo:
        module = todo.pop()
        if module in graph:
            continue
        name = module.replace('.', '/')
        source = subprocess.check_output(
            ['git', '-C', repo, 'show', f'{REV}:lean/{name}.lean'], text=True)
        for old, new in changes.pop(name.removeprefix('GraphIso/'), []):
            if old not in source:
                raise ValueError(f'Missing compatibility edit in {name}: {old}')
            source = source.replace(old, new)
        path = work / (name + '.lean')
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(source)
        graph[module] = set(IMPORT.findall(source))
        todo.extend(graph[module])
    if changes:
        raise ValueError(f'Unused compatibility edits: {list(changes)}')
    return graph


def check(repo):
    os.chdir(ROOT)
    os.environ.pop('LEAN_PATH', None)
    os.environ['LAKE_CACHE_DIR'] = str(ROOT / '.lake/artifacts')
    os.environ.setdefault('LEAN_NUM_THREADS', '2')
    subprocess.run(['lake', 'build', *LIBRARIES], check=True)
    path = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], text=True).strip()
    with tempfile.TemporaryDirectory(prefix='placement.', dir=ROOT / '.lake') as tmp:
        work = Path(tmp)
        graph = sources(repo, work)
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + path)
        lean = ['lean', '-DautoImplicit=false']

        def build(module):
            name = module.replace('.', '/')
            result = subprocess.run(lean + ['-o', name + '.olean', name + '.lean'],
                                    cwd=work, env=env, capture_output=True, text=True)
            if result.returncode:
                sys.exit(result.stdout + result.stderr)
            return module

        order = TopologicalSorter(graph)
        order.prepare()
        with ThreadPoolExecutor(4) as pool:
            while order.is_active():
                for module in pool.map(build, sorted(order.get_ready())):
                    order.done(module)
        print(f'Checked {len(graph)} GraphIso modules at {REV} with lean437.json.', flush=True)
        # Check every local module, including the dependency audit.
        local = {p.stem: p for p in HERE.glob('*.lean')}
        deps = {m: set(re.findall(r'^import (\w+)$', p.read_text(), re.M)) & local.keys()
                for m, p in local.items()}

        def check_local(module):
            subprocess.run(lean + ['-DwarningAsError=true', '-R', HERE, '-o',
                                   work / (module + '.olean'), local[module]],
                           env=env, check=True)
            return module

        order = TopologicalSorter(deps)
        order.prepare()
        with ThreadPoolExecutor(3) as pool:
            while order.is_active():
                for module in pool.map(check_local, sorted(order.get_ready())):
                    order.done(module)
        print(f'Checked {len(local)} local modules.', flush=True)


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit('Usage: python3 experiments/lee/check.py /path/to/graph-iso-lean')
    check(Path(sys.argv[1]).resolve())
