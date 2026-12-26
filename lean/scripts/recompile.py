"""Recompile just the project with one Lean worker and an isolated search path.

Run after lake build, under lake env. No Lake package target is compiled here.
The new files and comparison.tsv stay in a separate .lake folder.
Columns: module name, source SHA-256, equality flag and SHA-256 of .olean,
.olean.server, .olean.private (a dash for an absent optional file).
"""
from pathlib import Path
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
import re
import subprocess
import tempfile
import time

if not __debug__:
    raise SystemExit("Run without Python optimization flags")
root = Path(__file__).resolve().parents[1]
os.chdir(root)
baseline = (root / '.lake/build/lib/lean').resolve()
packages = (root / '.lake/packages').resolve()
system = Path(subprocess.check_output(['lean', '--print-libdir'], text=True).strip()).resolve()
assert (baseline / 'StanleyM3.olean').is_file(), 'Run lake build first'
output = Path(tempfile.mkdtemp(dir=root / '.lake', prefix='recompile-'))
print('Fresh output:', output, flush=True)
search = [output]
for part in os.environ.get('LEAN_PATH', '').split(os.pathsep):
    path = Path(part).resolve()
    if path.is_relative_to(packages) or path == system:
        search.append(path)
assert baseline not in search
assert any((path / 'Mathlib.olean').is_file() for path in search), 'Run under lake env'
for path in search:
    assert not (path / 'StanleyM3.olean').exists() and not (path / 'StanleyM3').exists()
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_NUM_THREADS='1')
sources = [*sorted(Path('StanleyM3').rglob('*.lean')), Path('StanleyM3.lean')]
paths = {'.'.join(p.with_suffix('').parts): p for p in sources}
imports = re.compile(r'^(?:public )?import (StanleyM3(?:\.[\w.]+)?)\s*$', re.M)
deps = {m: imports.findall(f.read_text()) for m, f in paths.items()}
order = list(TopologicalSorter(deps).static_order())
assert set(paths) == set(order)
def digest(file):
    return sha256(file.read_bytes()).hexdigest()
initial = {f: digest(f) for f in sources}
setup = output / 'module.json'
start = time.monotonic()
def run(*args):
    r = subprocess.run(['lean', '-j1', *map(str, args)], env=env,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        print(r.stdout, flush=True)
        r.check_returncode()
    return r.stdout
count = 0
warnings = 0
report = output / 'comparison.tsv'
with report.open('w') as dst:
    for j, m in enumerate(order, 1):
        src = paths[m]
        dst_path = output / src.with_suffix('.olean')
        dst_path.parent.mkdir(exist_ok=True, parents=True)
        setup.write_text(json.dumps(dict(package='stanleyM3', name=m, isModule=True,
                                         options={}, plugins=[], dynlibs=[], importArts={})))
        result = run('--setup=' + str(setup), '-o', dst_path, src)
        if result.strip():
            warnings += 1
            print(m, result, flush=True)
        checks = []
        digests = []
        for suffix in ('.olean', '.olean.server', '.olean.private'):
            p = src.with_suffix(suffix)
            if suffix == '.olean' or (baseline / p).exists() or (output / p).exists():
                h = digest(output / p)
                checks.append(digest(baseline / p) == h)
                digests.append(h)
            else:
                digests.append('-')
        identical = all(checks)
        count += int(identical)
        dst.write('\t'.join((m, initial[src], str(identical), *digests)) + '\n')
        dst.flush()
        if j == 1 or j % 25 == 0 or not identical:
            print(f'{j}/{len(order)} {m} identical={count} elapsed={time.monotonic()-start:.1f}s', flush=True)
assert all(digest(f) == initial[f] for f in sources), 'Project sources changed during the run'
assert count == len(order), 'At least one set of artifacts differs from the Lake build'
assert run('VerifyAxioms.lean').encode() == Path('AXIOMS.txt').read_bytes()
print(f'OK {len(order)} modules from source. Identical exported/server/private sets: {count}. '
      f'Modules with diagnostics: {warnings}. Axiom output matches byte-for-byte.', flush=True)
