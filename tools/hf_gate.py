"""One reviewed, bounded HF flight. The GitHub worker still owns every decision.

Called only for the trusted main checkout, after ordinary preparation. Exit 10
for out-of-scope submissions, 20 to defer, 0 with a locally constructed success.
A missing or invalid receipt for reserved work never requests a second compile.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
import time

SCHEMA = 'lefttosolve2/open-math-agents/hf-flight/1'
POSITIVE = 'proofs/Erdos501.erdos_501.variants.gladysz_size2.lean'
CONTROL = [POSITIVE, 'neg/wrong/' + POSITIVE]
DER = bytes.fromhex('302a300506032b6570032100')
FILES = frozenset(('tools/check.sh tools/lint.py tools/proof_checkout.py tools/prooflen.py '
                   'tools/large_proofs.txt tools/oma_audit.lean tools/oma_guard.lean tools/oma_stage.lean '
                   'data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz data/placeholders.json').split())


def require(ok):
    if not ok:
        raise ValueError('incomplete HF evidence')


def exact(v, keys):
    require(type(v) is dict and v.keys() == set(keys.split()))


def hx(v, width=64):
    require(type(v) is str and len(v) == width and re.fullmatch('[a-f0-9]+', v))
    return v


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs))
    return obj


def encode(obj):
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(',', ':'), allow_nan=False).encode()


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest()


def read(path, limit=1048576):
    require(not path.is_symlink() and path.is_file() and path.stat().st_size <= limit)
    return path.read_bytes()


def git(repo, *args):
    return sp.check_output(['git', '--no-lazy-fetch', '--no-replace-objects', '-C', repo, *args],
                           timeout=2, stderr=sp.DEVNULL, stdin=sp.DEVNULL)


def verify(public, body, signature):
    key = base64.b64decode(public, validate=True)
    require(len(key) == 44 and key.startswith(DER))
    raw = base64.b64decode(body, validate=True)
    sig = base64.b64decode(signature, validate=True)
    require(0 < len(raw) <= 32768 and len(sig) == 64)
    with tempfile.TemporaryDirectory() as d:
        pub, msg, detached = [Path(d, f) for f in ('pub', 'msg', 'sig')]
        pub.write_bytes(key)
        msg.write_bytes(raw)
        detached.write_bytes(sig)
        sp.run(['openssl', 'pkeyutl', '-verify', '-pubin', '-keyform', 'DER', '-inkey', pub,
                '-rawin', '-in', msg, '-sigfile', detached], check=True, timeout=2,
               stdout=sp.DEVNULL, stderr=sp.DEVNULL, stdin=sp.DEVNULL)
    obj = decode(raw)
    require(raw == encode(obj))
    return obj


def policy(raw, scope):
    cfg = decode(raw)
    exact(cfg, 'schema opens closes challenge witness reviewer request context runtime fc files cases')
    require(cfg['schema'] == SCHEMA and type(cfg['opens']) is type(cfg['closes']) is int)
    require(0 < cfg['closes'] - cfg['opens'] <= 21600)
    require(base64.b64decode(cfg['witness'], validate=True) != base64.b64decode(cfg['reviewer'], validate=True))
    for k in ('challenge', 'request', 'context', 'runtime'):
        hx(cfg[k])
    hx(cfg['fc'], 40)
    require(type(cfg['files']) is dict and cfg['files'].keys() == FILES)
    for oid in cfg['files'].values():
        hx(oid, 40)
    cases = cfg['cases']
    require(type(cases) is dict and 0 < len(cases) <= 48 and len(scope) == len(set(scope)) == len(cases))
    require(set(scope) == set(cases))
    seen = set()
    for pr, item in cases.items():
        exact(item, 'pr head files old')
        require(type(item['pr']) is int and item['pr'] > 0 and str(item['pr']) == pr)
        hx(item['head'], 40)
        if item['old'] is not None:
            hx(item['old'], 40)
        require(type(item['files']) is list and 0 < len(item['files']) <= 64)
        names = set()
        for i, (path, oid, digest) in enumerate(item['files']):
            dirs = 'reductions|statements' if i else 'proofs|reductions'
            require(re.fullmatch(r'(' + dirs + r")/[A-Za-z0-9_.'-]{1,204}\.lean", path) and path not in names)
            names.add(path)
            hx(oid, 40)
            hx(digest)
        path, _, digest = item['files'][0]
        require(not seen.intersection([path, digest, item['head']]))
        seen.update([path, digest, item['head']])
    return cfg


def evidence(raw, cfg, wire, now):
    require(len(wire) <= 48000)
    body, signature, endorsement, stamp = wire.split('.')
    witness = verify(cfg['witness'], body, signature)
    reviewer = verify(cfg['reviewer'], endorsement, stamp)
    exact(witness, 'schema request challenge started finished expires reusable report')
    exact(reviewer, 'schema campaign job report issued parity checks accepted')
    require(witness['schema'] == 'lts/isolated-observation/1' and witness['reusable'] is False)
    require(reviewer['schema'] == SCHEMA and reviewer['campaign'] == sha(raw))
    require(reviewer['report'] == sha(encode(witness)) and reviewer['parity'] == 'reviewed')
    require(reviewer['checks'] == ['compile', 'guard', 'axioms'])
    hx(reviewer['job'], 24)
    require(witness['request'] == cfg['request'] and witness['challenge'] == cfg['challenge'])
    start, end, expiry = [witness[k] for k in ('started', 'finished', 'expires')]
    require(all(type(t) is int for t in (start, end, expiry, reviewer['issued'])))
    require(cfg['opens'] <= start <= end <= reviewer['issued'] <= now < min(expiry, cfg['closes']))
    require(expiry == end + 900)
    report = witness['report']
    exact(report, 'context measurements controls rows')
    require(report['context'] == cfg['context'] and report['measurements'] == [cfg['runtime']] * 2)
    require(report['controls'] == CONTROL and type(report['rows']) is list)
    rows = {}
    for row in report['rows']:
        exact(row, 'pr observed lint item result')
        require(type(row['pr']) is int and row['observed'] in ('positive', 'review'))
        pr = str(row['pr'])
        require(pr not in rows and row['item'] == sha(encode(cfg['cases'][pr])))
        hx(row['result'])
        hx(row['lint'])
        rows[pr] = row
    require(rows.keys() == cfg['cases'].keys())
    accepted = reviewer['accepted']
    require(type(accepted) is list and accepted and len(set(accepted)) == len(accepted))
    for pr in accepted:
        require(type(pr) is str and rows[pr]['observed'] == 'positive')
    return {p: rows[p] for p in accepted}


def import_matches(lint, required, repo, base, root):
    module = lint['imports']
    if module == 'Mathlib' or re.fullmatch(r'FormalConjectures(?:\.[A-Za-z0-9_]+)+', module):
        require(not required)
        return
    # Limit merged imports to a single, unambiguous Mathlib-only statement.
    # A full staging fallback can resolve a sanitized filename differently.
    name = lint['prerequisite']
    require(set(required) == {name} and re.fullmatch(r'statements/[a-z0-9-]+\.lean', name))
    def module_name(path):
        return 'OMAStatements.S_' + re.sub('[^A-Za-z0-9]', '_', path[11:-5])
    require(module == module_name(name))
    paths = git(repo, 'ls-tree', '-z', '--name-only', base, '--', 'statements/').decode().split('\0')
    require([p for p in paths if p.endswith('.lean') and module_name(p) == module] == [name])
    source = read(root / name).decode()
    require(source.startswith('import Mathlib\n') and not re.search(r'\bimport\b', source[15:]))


def match(work, repo, project, merge, item, cfg, row):
    root = work / 'root'
    base = hx(read(work / 'hf_base').decode().strip(), 40)
    require(git(repo, 'rev-parse', 'HEAD').strip().decode() == base)
    require(git(project, 'rev-parse', 'HEAD').strip().decode() == cfg['fc'])
    name, oid, digest = item['files'][0]
    require(read(work / 'file').decode() == name)
    require(read(work / 'diff.txt').decode() == ('M' if item['old'] else 'A') + '\t' + name + '\n')
    data = read(work / 'submission.lean')
    require(blob(data) == oid and sha(data) == digest and read(root / name) == data)
    entry = git(repo, 'ls-tree', hx(merge, 40), '--', name)
    require(entry == ('100644 blob ' + oid + '\t' + name + '\n').encode())
    before = git(repo, 'ls-tree', base, '--', name)
    for path, expected in cfg['files'].items():
        require(blob(read(root / path, 128 * 1024 * 1024)) == expected)
    if item['old'] is None:
        require(not before and not (work / 'old.lean').exists())
    else:
        require(name.startswith('proofs/') and before == ('100644 blob ' + item['old'] + '\t' + name + '\n').encode())
        require(blob(read(work / 'old.lean')) == item['old'])
        lengths = sp.check_output([sys.executable, '-IB', root / 'tools/prooflen.py',
                                    work / 'old.lean', work / 'submission.lean'], timeout=2, stderr=sp.DEVNULL)
        require(lengths.split()[0] == b'shorter')
    # Reconstruct the exact prerequisite set from pinned main, including files
    # that could have appeared since dispatch. No unmeasured proposal is allowed.
    prereqs = sp.check_output([sys.executable, '-IB', root / 'tools/proof_checkout.py',
                               '--prerequisites', name], timeout=2, stderr=sp.DEVNULL).decode().splitlines()
    required = {p: (h, s) for p, h, s in item['files'][1:]}
    ls = git(repo, 'ls-tree', '-z', base, '--', *prereqs)
    actual = {}
    for line in ls.rstrip(b'\0').split(b'\0') if ls else []:
        meta, path = line.decode().split('\t')
        require(meta.startswith('100644 blob '))
        actual[path] = hx(meta.split()[2], 40)
    require(actual == {p: v[0] for p, v in required.items()})
    for path, (h, s) in required.items():
        buf = read(root / path)
        require(blob(buf) == h and sha(buf) == s)
    require(not (root / 'content/proposals').exists())
    lint = decode(read(work / 'lint.json'))
    require(lint.get('ok') is True and lint.get('errors') == [] and lint.get('file') == name)
    kinds = ('proof', 'step') if name.startswith('proofs/') else ('reduction',)
    require(lint.get('type') in kinds and sha(encode(lint)) == row['lint'])
    # check.sh generates the statement guard only with both bindings.
    require(all(type(lint.get(k)) is str and lint[k].strip() for k in ('target', 'theorem')))
    import_matches(lint, required, repo, base, root)
    require(not {'verdict', 'checker', 'reason', 'log'}.intersection(lint))
    return dict(lint, verdict='accepted', reason='', checker='remote')


PACKET_LIMIT = 1024 * 1024


def fetch_packet(pin):
    """Untrusted bytes only. No credentials, redirects, executable files or PR URLs."""
    import http.client
    hx(pin)
    conn = http.client.HTTPSConnection('raw.githubusercontent.com', timeout=2)
    try:
        # A previous 404 must not be cached for the entire 15-minute receipt.
        path = ('/lefttosolve2/open-math-agents/refs/heads/hf-receipts/campaigns/'
                + pin + '.json?window=' + str(int(time.time()) // 60))
        conn.request('GET', path, headers={'Accept': 'application/json', 'Cache-Control': 'no-cache'})
        response = conn.getresponse()
        require(response.status == 200 and not response.getheader('Content-Encoding'))
        packet = response.read(PACKET_LIMIT + 1)
        require(0 < len(packet) <= PACKET_LIMIT)
        return packet
    finally:
        conn.close()


def delivery(packet, pin, hold):
    """The repository variable commits to both public keys and every case before the run."""
    require(0 < len(packet) <= PACKET_LIMIT)
    obj = decode(packet)
    exact(obj, 'campaign receipt')
    raw = encode(obj['campaign'])
    require(sha(raw) == hx(pin) and packet == encode(obj))
    require(type(obj['receipt']) is str and obj['receipt'].isascii())
    cases = obj['campaign']['cases']
    cfg = policy(raw, list(cases))
    expected = '|' + '|'.join(n + '@' + cases[n]['head'] for n in sorted(cases, key=int)) + '|'
    require(hold == expected)
    return raw, cfg, obj['receipt']


def run(work, pr, head, repo, project, merge, mode, degraded):
    tools = work / 'root/tools'
    scope = read(tools / 'hf_scope.txt').decode('ascii').split()
    pin = os.environ.get('BATCH_HF_CAMPAIGN_SHA256', '')
    hold = os.environ.get('BATCH_HF_HOLD', '')
    wire = os.environ.get('BATCH_HF_RECEIPT', '')
    if pin and f'|{pr}@{head}|' in hold:
        # Never combine a static policy or a stale receipt with a new campaign.
        require(not scope and not wire and read(tools / 'hf_campaign.json') == b'{}\n')
        require(os.environ.get('GITHUB_REPOSITORY') == 'lefttosolve2/open-math-agents'
                and os.environ.get('GITHUB_REF') == 'refs/heads/main'
                and os.environ.get('GITHUB_WORKFLOW_REF') ==
                'lefttosolve2/open-math-agents/.github/workflows/batch-check.yml@refs/heads/main'
                and os.environ.get('GITHUB_RUN_ATTEMPT') == '1'
                and os.environ.get('GITHUB_EVENT_NAME') in ('push', 'schedule', 'workflow_dispatch'))
        require(mode == 'worker' and degraded == '0' and os.environ.get('BATCH_HF_MODE') == 'reuse')
        raw, cfg, wire = delivery(fetch_packet(pin), pin, hold)
        item = cfg['cases'][pr]
        require(hx(head, 40) == item['head'])
    else:
        if pr not in scope:
            return 10
        raw = read(tools / 'hf_campaign.json')
        cfg = policy(raw, scope)
        item = cfg['cases'][pr]
        if hx(head, 40) != item['head']:
            return 10
    require(mode == 'worker' and degraded == '0' and os.environ.get('BATCH_HF_MODE') == 'reuse')
    approved = evidence(raw, cfg, wire, time.time())
    result = match(work, repo, project, merge, item, cfg, approved[pr])
    if pin and f'|{pr}@{head}|' in hold:
        # A slow filesystem cannot extend the signed delivery window.
        end = decode(base64.b64decode(wire.split('.')[0], validate=True))['expires']
        require(time.time() < min(end, cfg['closes']))
    print(encode(result).decode())
    return 0


if __name__ == '__main__':
    try:
        sys.exit(run(Path(sys.argv[1]), *sys.argv[2:]))
    except Exception:
        sys.exit(20)
