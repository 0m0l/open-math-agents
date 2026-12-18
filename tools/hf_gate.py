"""Review bounded HF flights. The GitHub worker still owns every decision.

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
# Signer keys are read only from this file in the same trusted main snapshot.
# A campaign may name a listed key, never introduce one. Empty refuses all.
TRUSTED_KEYS = Path(__file__).with_name('hf_trusted_keys.json')
KEYS_SCHEMA = 'lts/hf-trusted-keys/1'
EXPIRY_MIN, EXPIRY_MAX = 900, 10800  # tools/hf/hf_witness.py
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


def public_key(text):
    require(type(text) is str)
    key = base64.b64decode(text, validate=True)
    require(len(key) == 44 and key.startswith(DER) and base64.b64encode(key).decode() == text)
    return key


def trusted_keys(raw):
    """Strict allow-list: {schema, witness: [...], reviewer: [...]}, entries {key[, not_after]}."""
    doc = decode(raw)
    exact(doc, 'schema witness reviewer')
    require(doc['schema'] == KEYS_SCHEMA)
    roles = {}
    for role in ('witness', 'reviewer'):
        entries = doc[role]
        require(type(entries) is list and len(entries) <= 16)
        keys = {}
        for entry in entries:
            require(type(entry) is dict and set(entry) in ({'key'}, {'key', 'not_after'}))
            until = entry.get('not_after')
            require('not_after' not in entry or type(until) is int and until > 0)
            key = public_key(entry['key'])
            require(key not in keys)
            keys[key] = until
        roles[role] = keys
    require(not roles['witness'].keys() & roles['reviewer'].keys())
    return roles


def trusted(cfg, now):
    roles = trusted_keys(read(TRUSTED_KEYS, 65536))
    for role in ('witness', 'reviewer'):
        key = public_key(cfg[role])
        require(key in roles[role])
        until = roles[role][key]
        require(until is None or now < until)


def verify(public, body, signature):
    key = public_key(public)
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
    require(public_key(cfg['witness']) != public_key(cfg['reviewer']))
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
    trusted(cfg, now)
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
    # The campaign's window (tools/hf/DESIGN.md R2): 15 min to 3 h after the witness finished, default 1 h.
    require(EXPIRY_MIN <= expiry - end <= EXPIRY_MAX)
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


# These exact upstream statements import selected modules from the same
# pinned Mathlib as the worker. Never rewrite their imports to "import Mathlib".
_SELECTED = {
    'statements/mo-486000.lean': (
        '1ca2a33d47cc8178a7441c1b8768c1269fac10b60ffda62e28b7323592be66f6',
        ('Data.ZMod.Defs', 'Data.Nat.Prime.Defs')),
    'statements/mo-491660.lean': (
        '95fbec3e10e7c0817ae799a64e9c00c63757f54663741ab353951eba68170b53',
        ('ModelTheory.Algebra.Field.IsAlgClosed', 'FieldTheory.RatFunc.Basic',
         'FieldTheory.IsAlgClosed.AlgebraicClosure')),
    'statements/mo-463808.lean': (
        '19fb27f422173aa3422690e10d0fedb657a186f5bead6feba6eeea7368713001',
        ('Algebra.Algebra.Spectrum.Basic', 'Data.Matrix.Block', 'LinearAlgebra.Matrix.Rank',
         'Data.Complex.Basic')),
    'statements/mo-424956.lean': (
        'fa0338e2fb2600a7b1af0f8244388f389ae3070e7af046744ad626e84770a5bd',
        ('Topology.Order.Basic', 'Topology.Instances.Real.Lemmas', 'Order.Filter.AtTopBot.Basic')),
    'statements/mo-279690.lean': (
        '113524b69d4e4d8fbd217fbe67fc3f4fc7590dede25c6f521ab95ada9f972c8e',
        ('GroupTheory.Perm.Basic', 'Data.Fintype.Perm')),
}


def import_matches(lint, required, repo, base, root):
    module = lint['imports']
    # formal-conjectures modules: plain parts, or a «»-escaped one as the catalog writes the numbered ones
    # (FormalConjectures.ErdosProblems.«1048»); nothing else that could name another library.
    if module == 'Mathlib' or re.fullmatch(r'FormalConjectures(?:\.(?:[A-Za-z0-9_]+|«[A-Za-z0-9_]+»))+', module):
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
    payload = read(root / name)
    if name in _SELECTED:
        digest, modules = _SELECTED[name]
        require(sha(payload) == digest)
        header = ''.join('import Mathlib.'+module+'\n' for module in modules)
    else:
        header = 'import Mathlib\n'
    source = payload.decode()
    require(source.startswith(header) and not re.search(r'\bimport\b', source[len(header):]))


def match(work, repo, project, merge, item, cfg, row):
    root = work / 'root'
    base = hx(read(work / 'hf_base').decode().strip(), 40)
    require(git(repo, 'rev-parse', 'HEAD').strip().decode() == base)
    require(git(project, 'rev-parse', 'HEAD').strip().decode() == cfg['fc'])
    name, oid, digest = item['files'][0]
    # Defense in depth (tools/hf/DESIGN.md W2b): the witness's replay cannot vouch for a replacement, a value
    # problem or a reduction (the olean is not bound to the source), so an HF accept is only ever a new proofs/ file.
    require(item['old'] is None and name.startswith('proofs/'))
    require(read(work / 'file').decode() == name)
    require(read(work / 'diff.txt').decode() == ('M' if item['old'] else 'A') + '\t' + name + '\n')
    data = read(work / 'submission.lean')
    require(blob(data) == oid and sha(data) == digest and read(root / name) == data)
    entry = git(repo, 'ls-tree', hx(merge, 40), '--', name)
    require(entry == ('100644 blob ' + oid + '\t' + name + '\n').encode())
    before = git(repo, 'ls-tree', base, '--', name)
    for path, expected in cfg['files'].items():
        require(blob(read(root / path, 128 * 1024 * 1024)) == expected)
    require(not before and not (work / 'old.lean').exists())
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
    require(lint.get('type') in ('proof', 'step') and sha(encode(lint)) == row['lint'])
    require(not lint.get('skipAxiomsOf'))
    # check.sh generates the statement guard only with both bindings.
    require(all(type(lint.get(k)) is str and lint[k].strip() for k in ('target', 'theorem')))
    import_matches(lint, required, repo, base, root)
    require(not {'verdict', 'checker', 'reason', 'log'}.intersection(lint))
    return dict(lint, verdict='accepted', reason='', checker='remote')


PACKET_LIMIT = 1024 * 1024


def fetch_packet(pin, folder='campaigns', *, window=None):
    """Untrusted bytes only. No credentials, redirects, executable files or PR URLs."""
    import http.client
    hx(pin)
    require(folder in ('campaigns', 'indexes'))
    if window is None:
        window = int(time.time()) // 60
    require(type(window) is int and window >= 0)
    conn = http.client.HTTPSConnection('raw.githubusercontent.com', timeout=2)
    try:
        # A previous 404 must not be cached for the entire receipt window.
        path = ('/lefttosolve2/open-math-agents/refs/heads/hf-receipts/' + folder + '/'
                + pin + '.json?window=' + str(window))
        conn.request('GET', path, headers={'Accept': 'application/json', 'Cache-Control': 'no-cache'})
        response = conn.getresponse()
        require(response.status == 200 and not response.getheader('Content-Encoding'))
        packet = response.read(PACKET_LIMIT + 1)
        require(0 < len(packet) <= PACKET_LIMIT)
        return packet
    finally:
        conn.close()


def delivery(packet, pin, hold):
    """The repository variable commits to both public keys and every case before the run.

    Both keys must also be listed for their role in tools/hf_trusted_keys.json (see trusted()).
    """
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


INDEX_SCHEMA = 'lts/multi-hf-delivery/1'
CARRY_SCHEMA = 'lts/multi-hf-delivery/2'
SMALL_SCHEMA = 'lts/multi-hf-delivery/3'


def trusted_context():
    require(os.environ.get('GITHUB_REPOSITORY') == 'lefttosolve2/open-math-agents'
            and os.environ.get('GITHUB_REF') == 'refs/heads/main'
            and os.environ.get('GITHUB_WORKFLOW_REF') ==
            'lefttosolve2/open-math-agents/.github/workflows/batch-check.yml@refs/heads/main'
            and os.environ.get('GITHUB_RUN_ATTEMPT') == '1'
            and os.environ.get('GITHUB_EVENT_NAME') in ('push', 'schedule', 'workflow_dispatch'))


def group_hold(rows):
    return '|' + ''.join(n + '@' + h + '|' for n, h, *_ in sorted(rows, key=lambda row: int(row[0])))


def index_routes(data, anchor, hold):
    """Authenticate routing hints only. No index entry is a proof verdict."""
    import zlib
    require(type(data) is bytes and 0 < len(data) <= PACKET_LIMIT and sha(data) == hx(anchor))
    doc = decode(data)
    require(type(doc) is dict and encode(doc) == data)
    # Fixed-width groups preserve the old 500-revision ceiling. Older
    # readers reject this schema instead of applying partial reservations.
    small = doc.get('schema') == SMALL_SCHEMA
    width = 10
    if small:
        exact(doc, 'schema groups carry width')
        width = doc['width']
        require(type(width) is int and width in (5, 6))
        carry = doc['carry']
        require(type(carry) is list and len(carry) <= 1000)
    elif doc.get('schema') == CARRY_SCHEMA:
        exact(doc, 'schema groups carry')
        carry = doc['carry']
        require(type(carry) is list and 0 < len(carry) <= 1000)
    else:
        exact(doc, 'schema groups')
        require(doc['schema'] == INDEX_SCHEMA)
        carry = []
    groups = doc['groups']
    require(type(groups) is list and 1 <= len(groups) <= 500 // width)
    require(type(hold) is str and hold.isascii() and len(hold) <= 48000)
    routes, used, loads, previous = {}, set(), [0] * 64, 0
    def validate_rows(rows, group):
        number = 0
        for row in rows:
            require(type(row) is list and len(row) == 5)
            n, head, path, oid, digest = row
            require(type(n) is str and re.fullmatch('[1-9][0-9]{0,8}', n) and int(n) > number)
            require(type(path) is str and re.fullmatch(r'proofs/[a-z0-9-]{1,204}\.lean', path))
            identities = {n, hx(head, 40), path, hx(oid, 40), hx(digest)}
            require(len(identities) == 5 and not used.intersection(identities))
            used.update(identities)
            number = int(n)
            if group is not None:
                owner = zlib.crc32(path.encode()) % 64
                loads[owner] += 1
                require(loads[owner] <= 48)
                routes[n] = (head, owner, group)
    for group in groups:
        exact(group, 'pin rows')
        pin, rows = hx(group['pin']), group['rows']
        require(pin not in used and pin != anchor and type(rows) is list and len(rows) == width)
        used.add(pin)
        validate_rows(rows, group)
        require(int(rows[0][0]) > previous)
        previous = int(rows[0][0])
    # Carried reservations are never active instructions. Their heads stay
    # globally held, without selection hints, packets or acceptance paths.
    validate_rows(carry, None)
    require(group_hold([row for group in groups for row in group['rows']] + carry) == hold)
    return routes


def index_anchor():
    trusted_context()
    require(os.environ.get('BATCH_HF_MODE') == 'reuse'
            and not os.environ.get('BATCH_HF_CAMPAIGN_SHA256')
            and not os.environ.get('BATCH_HF_RECEIPT'))
    return hx(os.environ['BATCH_HF_INDEX_SHA256']), os.environ['BATCH_HF_HOLD']


def stage_index():
    """The census makes one anonymous GET for all shards, before upload."""
    anchor, hold = index_anchor()
    data = fetch_packet(anchor, 'indexes')
    index_routes(data, anchor, hold)
    with (Path(os.environ['OUT']) / 'hf-index.json').open('xb') as sink:
        require(sink.write(data) == len(data))


def shard_routes():
    anchor, hold = index_anchor()
    require(os.environ['SHARDS'] == '64' and re.fullmatch('0|[1-9][0-9]?', os.environ['SHARD']))
    shard = int(os.environ['SHARD'])
    require(0 <= shard < 64)
    census = Path(os.environ.get('BATCH_CENSUS', '/mnt/oma/census'))
    routes = index_routes(read(census / 'hf-index.json'), anchor, hold)
    local = {n: (h, group) for n, (h, owner, group) in routes.items() if owner == shard}
    return local, group_hold([(n, h) for n, (h, _) in local.items()])


def verified_group(data, group):
    raw, cfg, wire = delivery(data, group['pin'], group_hold(group['rows']))
    rows = [[n, item['head'], *item['files'][0]]
            for n, item in sorted(cfg['cases'].items(), key=lambda pair: int(pair[0]))]
    require(rows == group['rows'])
    return raw, cfg, wire, evidence(raw, cfg, wire, time.time())


def public_packet(group):
    """One immutable signed packet per group per runner. Recheck on every read.

    The cache lives outside proof work directories. A failed transfer can be
    retried during the next transport window, never by every PR in this group.
    """
    import fcntl
    pin = hx(group['pin'])
    base = Path(os.environ['BC'])
    require(base.is_absolute() and not base.is_symlink() and base.is_dir())
    cache = base / ('hf-packets-' + hx(os.environ['BATCH_HF_INDEX_SHA256']))
    cache.mkdir(mode=0o700, exist_ok=True)
    require(not cache.is_symlink() and cache.is_dir() and cache.stat().st_uid == os.getuid()
            and cache.stat().st_mode & 0o077 == 0)
    packet = cache / (pin + '.json')
    flags = os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW
    with os.fdopen(os.open(cache / (pin + '.lock'), flags, 0o600), 'r+b') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if packet.exists():
            return verified_group(read(packet), group)
        window = int(time.time()) // 60
        stamp = str(window).encode()
        require(lock.read(32) != stamp)
        lock.seek(0)
        lock.truncate()
        lock.write(stamp)
        lock.flush()
        data = fetch_packet(pin, window=window)
        result = verified_group(data, group)
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as tmp:
            require(tmp.write(data) == len(data))
        os.replace(tmp.name, packet)
        return result


def indexed_packet(pr, head):
    routes, hold = shard_routes()
    require(hold == os.environ.get('BATCH_HF_LOCAL_HOLD'))
    expected, group = routes[pr]
    require(hx(head, 40) == expected)
    return public_packet(group)


def run(work, pr, head, repo, project, merge, mode, degraded):
    tools = work / 'root/tools'
    scope = read(tools / 'hf_scope.txt').decode('ascii').split()
    pin = os.environ.get('BATCH_HF_CAMPAIGN_SHA256', '')
    index = os.environ.get('BATCH_HF_INDEX_SHA256', '')
    hold = os.environ.get('BATCH_HF_HOLD', '')
    wire = os.environ.get('BATCH_HF_RECEIPT', '')
    dynamic = (pin or index) and f'|{pr}@{head}|' in hold
    approved = None
    if dynamic:
        require(not scope and not wire and read(tools / 'hf_campaign.json') == b'{}\n')
        trusted_context()
        require(mode == 'worker' and degraded == '0' and os.environ.get('BATCH_HF_MODE') == 'reuse')
        if index:
            raw, cfg, wire, approved = indexed_packet(pr, head)
        else:
            raw, cfg, wire = delivery(fetch_packet(pin), pin, hold)
        item = cfg['cases'][pr]
        require(hx(head, 40) == item['head'])
    else:
        if pr not in scope:
            return 10
        require(not index)
        raw = read(tools / 'hf_campaign.json')
        cfg = policy(raw, scope)
        item = cfg['cases'][pr]
        if hx(head, 40) != item['head']:
            return 10
    require(mode == 'worker' and degraded == '0' and os.environ.get('BATCH_HF_MODE') == 'reuse')
    if approved is None:
        approved = evidence(raw, cfg, wire, time.time())
    result = match(work, repo, project, merge, item, cfg, approved[pr])
    now = time.time()
    # A slow match cannot outlive a signer key's not_after.
    trusted(cfg, now)
    if dynamic:
        # A slow filesystem cannot extend the signed delivery window.
        end = decode(base64.b64decode(wire.split('.')[0], validate=True))['expires']
        require(now < min(end, cfg['closes']))
    print(encode(result).decode())
    return 0


if __name__ == '__main__':
    try:
        if sys.argv[1:] == ['--stage-index']:
            stage_index()
        elif sys.argv[1:] == ['--shard-hold']:
            print(shard_routes()[1])
        else:
            sys.exit(run(Path(sys.argv[1]), *sys.argv[2:]))
    except Exception:
        sys.exit(20)
