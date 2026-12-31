"""Build all the external and local degree modules with the same Lake targets as the comparator."""

from pathlib import Path
import os
import subprocess
import sys

from prepare import prepare

ROOT = Path(__file__).resolve().parents[2]


def check(repo):
    prepare(repo, ROOT / '.prepared')
    os.environ.pop('LEAN_PATH', None)
    os.environ.setdefault('LAKE_CACHE_DIR', str(ROOT / '.lake/artifacts'))
    os.environ.setdefault('LEAN_NUM_THREADS', '4')
    subprocess.run(['lake', 'build', 'GraphIso', 'Placement'], cwd=ROOT, check=True)
    # Catch a new top-level placement file omitted from the Lake roots.
    compiled = ROOT / '.lake/build/lib/lean'
    for path in Path(__file__).parent.glob('*.lean'):
        if not (compiled / (path.stem + '.olean')).is_file():
            raise ValueError(f'Missing placement module: {path.name}')


if __name__ == '__main__':
    if len(sys.argv) != 2 or not sys.argv[1]:
        sys.exit('Usage: python3 experiments/lee/check.py /path/to/graph-iso-lean')
    check(Path(sys.argv[1]).resolve())
