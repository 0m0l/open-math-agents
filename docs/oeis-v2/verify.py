"""Run from the repository root with Python 3.11+. Verifies data and generates no source code."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")
root = Path(__file__).resolve().parent
index = json.loads((root / "index.json").read_bytes())
cache = Path(sys.argv[1])
cache.mkdir(exist_ok=True)
revision = 'ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc'

def fetch(file, url, expected):
    target = cache / file
    if not target.exists():
        raw = subprocess.check_output(['curl', '-fsSL', '--max-time', '60', url])
        assert hashlib.sha256(raw).hexdigest() == expected, file
        target.write_bytes(raw)
    raw = target.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected, file
    return raw.decode()

def entry(k, h):
    name = k + '.seq'
    return fetch(name, f'https://raw.githubusercontent.com/oeis/oeisdata/{revision}/seq/{k[:4]}/{name}', h)

def git_blob(rev, path):
    return subprocess.check_output(['git', 'rev-parse', rev + ':' + path], text=True).strip()

records = index['records']
assert index['version'] == 2 and len(records) == 16
cells = 0
for k, r in records.items():
    assert re.fullmatch('A[0-9]{6}', k)
    assert r['id'] == 'oeis-' + k.lower()
    src = entry(k, r['sha256'])
    text = ''.join(l.split()[2] for l in src.splitlines() if l.startswith(('%S ', '%T ', '%U ')))
    lo, hi = r['index']
    assert int(re.search(r'^%O \w+ (\d+)', src, re.M)[1]) == lo
    old = text[:200].split(',')
    new = text.split(',')[:hi-lo+1]
    assert len(old) == len(new) == hi-lo+1 and old[:-1] == new[:-1]
    assert old[-1] == r['before'] != r['after'] == new[-1]
    lean = (root / r['path']).read_text()
    for path, digest in r['blobs'].items():
        assert git_blob(index['base'], path) == git_blob('HEAD', path) == digest, path
    st = subprocess.check_output(['git', 'show', index['base'] + ':statements/' + r['id'] + '.lean'], text=True)
    target = st.split('theorem main :')[1].split(':= by')[0].strip()
    ns = 'namespace OMA.S_' + r['id'].replace('-', '_')
    binding = re.sub(r'/-.*?-/', '', st.split(ns)[1].split('theorem main :')[0], flags=re.S).strip()
    assert 'namespace Received\n' + binding + '\ndef claim : Prop := ' + target + '\n' in lean
    assert lean.count('def claim : Prop := ' + target + '\n') == 2
    for terms in [old, new]:
        assert ' = [' + ', '.join(terms) + '] := by\n  decide' in lean
    assert '([' + ', '.join(new) + '] : List ℤ).map some' in lean
    assert f'(List.range {len(new)}).map (fun i => lookupV2 (i + {lo}))' in lean
    assert ('theorem refuted' in lean) == ('theorem successorV2' in lean) == (r['path'].startswith('successors/'))
    cells += len(new)
    print(k, lo, hi, old[-1], new[-1])
assert cells == 633
for k, h in {
    'A249351':'2a28a2a7440ee8cbd5a77222e01b827162a00e02293414916ab06c79ef0c136d',
    'A280851':'553cb645692134b5ff9df3a2fb9c398e4482e84e687b2ba122703e423ba1a002',
    'A347367':'04b8dcd5ad02138c5475a67fdfd0d2b8d3bca50f3e6102feab5bfa9b3b3782bb',
}.items():
    entry(k, h)
fetch('b316984.txt', 'https://oeis.org/A316984/b316984.txt',
      'bea5215d6d2f7e58940d89d5d684dd3859821364a33f5a60c848f956b7a05656')
print('Verified', cells, 'finite cells. Run Lean for the computational equalities.')
