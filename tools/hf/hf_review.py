#!/usr/bin/env python3
"""HF reviewer: the second, independent key, and the stock re-check (tools/hf/DESIGN.md, steps R1-R7 and section 7).

Runs only in .github/workflows/hf-review.yml, which is off unless the repository variable BATCH_HF_MODE is reuse, and
tools/hf_gate.py accepts nothing while tools/hf_trusted_keys.json is empty.
It runs OFF the HF account that ran the job (D1: a GitHub Actions environment, see the workflow).

  hf_review.py review  --campaign C.json --context X.json --witness W.txt (--hf-job ID | --job-record J.json --job-id ID)
                       --records R.jsonl --rechecks N.json --keys tools/hf_trusted_keys.json --state DIR
                       [--full-campaigns 5] [--rate 0.10] [--minimum 2] [--revoked-out K.json] [--packet-out P.json]
                       (key: stdin line; --hf-job reads the job record from the HF API with $HF_TOKEN, read-only:
                       R3, job_record(); exit 5 `hf-job-mismatch` when it does not match the campaign and witness part)
      exit 0: the packet {campaign, receipt} on stdout, already verified with tools/hf_gate.py evidence()
      exit 2: re-checks missing: the sampled PR numbers on stdout (run them natively, then call again)
      exit 4: a sampled re-check disagrees, or the campaign was already seen with another witness part (a re-rolled
              job): alert JSON on stdout, nothing signed, --revoked-out gets the key list without the witness key
              (commit it, and set BATCH_HF_MODE=off at once)
      exit 5: the window closed (expires/closes) while a sampled re-check was still missing: alert JSON
              (`hf-sample-expired`), nothing signed. The sampled (pr, head, blob) stay in --state: in any later
              campaign such a head or blob is re-checked natively again before it can be signed (no re-roll by delay)
  hf_review.py resolve --native N.json --state DIR
      record native results for samples still pending in --state (exit 0, or 4 on a mismatch)
  hf_review.py recheck --records R.jsonl --native N.json --keys K.json --witness-key B64 --state DIR [--rate 0.10]
      the stock re-check after acceptance, one sample per UTC day kept in --state (urandom seed, drawn once): exits
      0/2/4, and 5 (`hf-stock-recheck-missing`) when an earlier day's sample was never completed.
  hf_review.py plan --prs '["42"]' (--campaign C.json --context X.json | --state DIR)
      what the native job checks for each sampled pr: [{pr, head, path, blob, base}]
  hf_review.py native-result --pr P --head H --blob B --verdict V.json     one native re-check as {pr: result}
  hf_review.py native-merge N1.json N2.json ...                             all of them as one --rechecks/--native
  hf_review.py state-load --branch B --history H --keys K --state DIR [--retired 'K1 K2']
  hf_review.py state-save --branch B --state DIR --seq N                    (key: stdin line)
      --state between runs, on the branch hf-review-state (signed, append-only snapshots: see state_load)
Native results (--rechecks, --native) are {pr: {verdict, lint, head, blob}}: the head and blob id the native check
ran on must be the case's. .github/workflows/hf-review.yml runs all of this (off unless BATCH_HF_MODE is reuse).
The reviewer signs only what it verified itself: the witness signature by a LISTED witness key, the HF job record
(id, final status, the request hash the campaign pinned, timestamps), every published result record behind each
row, and a sample of positives re-checked natively on GitHub with the same verdict and lint. The sample is drawn
with a secret only the reviewer holds (sample_seed), so the job cannot grind its witness body to avoid it, and the
reviewer answers for ONE witness part per campaign: the first one it verifies is bound to the campaign in its state
directory (--state: owned by the reviewer, writable by no one else), with the HF job id and the sample rate, before
any sampled PR is printed. A second witness part for the same campaign (the job re-signed with another `finished`
until no forged row is sampled) is refused with an alert. The first --full-campaigns campaigns signed from one state
directory are re-checked in full (DESIGN.md D4), then --rate of the positives, at least --minimum.
"""
import argparse
import base64
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
GATE = runpy.run_path(str(HERE.parent / 'hf_gate.py'))
W = runpy.run_path(str(HERE / 'hf_witness.py'))
encode, decode, sha, require = GATE['encode'], GATE['decode'], GATE['sha'], GATE['require']
ALLOWED = W['ALLOWED_AXIOMS']
CHECKS = ['compile', 'guard', 'axioms']


class Mismatch(Exception):
    def __init__(self, alert):
        super().__init__('re-check mismatch')
        self.alert = alert


class Alert(Exception):
    """Exit 5: something the maintainers must look at; nothing signed, the key is not revoked by itself."""
    def __init__(self, alert):
        super().__init__(alert.get('alert'))
        self.alert = alert


class Pending(Exception):
    def __init__(self, prs, seed=None):
        super().__init__('re-checks missing')
        self.prs = prs
        self.seed = seed


SAMPLE_DOMAIN = b'lts/hf-sample-key/1\0'  # not JSON: this signature can never pass as a receipt half


def sample_seed(signer, witness_part):
    """HMAC(reviewer secret, witness_part). The secret is the reviewer's Ed25519 signature over a fixed domain string:
    deterministic (RFC 8032), so a second call after the native re-checks samples the same PRs, and unknown to anyone
    without the reviewer key, so the HF job cannot try witness bodies (timestamps, free record fields) until no
    forged row is sampled."""
    return hmac.new(signer.sign(SAMPLE_DOMAIN), witness_part.encode(), hashlib.sha256).hexdigest()


def sample(prs, seed, rate, minimum=2):
    """Deterministic for one seed: ranked by sha256(seed:pr). Unpredictable only if the seed is (sample_seed)."""
    prs = sorted(set(prs), key=lambda p: sha((seed + ':' + p).encode()))
    if not prs:
        return []
    n = min(len(prs), max(minimum, math.ceil(rate * len(prs))))
    return sorted(prs[:n], key=int)


def listed(keys_raw, role, public, now):
    roles = GATE['trusted_keys'](keys_raw)
    key = GATE['public_key'](public)
    require(key in roles[role])
    until = roles[role][key]
    require(until is None or now < until)


# ---------------------------------------------------------------- R3: the HF job record, from the HF API
HF_HOST = 'huggingface.co'
HF_NAMESPACE = 'Left-To-Solve'
JOB_LIMIT = 1 << 20
_ISO = re.compile(r'(\d{4})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})(?:\.\d{1,9})?(Z|[+-]\d{2}:\d{2})')


def fetch_job(job_id, token, namespace=HF_NAMESPACE, connect=None):
    """GET https://huggingface.co/api/jobs/<namespace>/<id> with a read-only token (job.read on the namespace). One
    GET, no redirect followed (the token is never sent to another host), a bounded body. Anything but 200 is an alert:
    nothing is signed without the job record."""
    import http.client
    GATE['hx'](job_id, 24)
    require(re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,95}', namespace) is not None)
    require(type(token) is str and token.isascii() and token.isprintable() and 8 <= len(token) <= 512
            and ' ' not in token)
    conn = (connect or http.client.HTTPSConnection)(HF_HOST, timeout=30)
    try:
        conn.request('GET', '/api/jobs/%s/%s' % (namespace, job_id),
                     headers={'Authorization': 'Bearer ' + token, 'Accept': 'application/json',
                              'User-Agent': 'lts-hf-review/1'})
        resp = conn.getresponse()
        body = resp.read(JOB_LIMIT + 1)
        if resp.status != 200:
            raise Alert(dict(alert='hf-job-unreadable', job=job_id, status=resp.status,
                             action='the HF job record could not be read (token, namespace or job id): nothing signed'))
        require(0 < len(body) <= JOB_LIMIT)
        return decode(body)
    finally:
        conn.close()


def _when(v):
    """An HF API timestamp (ISO 8601, `Z` or an offset, any fraction) as integer Unix seconds (fraction dropped)."""
    import calendar
    m = _ISO.fullmatch(v) if type(v) is str else None
    require(m is not None)
    y, mo, d, h, mi, s = (int(g) for g in m.groups()[:6])
    t = calendar.timegm((y, mo, d, h, mi, s, 0, 0, 0))
    tz = m.group(7)
    if tz != 'Z':
        t -= (1 if tz[0] == '+' else -1) * (int(tz[1:3]) * 3600 + int(tz[4:6]) * 60)
    return t


def _field(doc, *names):
    for n in names:
        if type(doc) is dict and doc.get(n) is not None:
            return doc[n]
    return None


def _names(v):
    """Secret or environment names: the API gives a list of names or a {name: value} map (values never used)."""
    if v is None:
        return []
    if type(v) is dict:
        v = list(v)
    require(type(v) is list and all(type(n) is str and n for n in v) and len(set(v)) == len(v))
    return sorted(v)


def job_spec(raw):
    """The normalized job spec whose sha256 a campaign pins as `request` (DESIGN.md R3): image (by digest), flavor,
    the full argv (command + arguments) and the secret names."""
    command = _field(raw, 'command')
    arguments = _field(raw, 'arguments') or []
    require(type(command) is list and type(arguments) is list and command
            and all(type(a) is str for a in command + arguments))
    image, flavor = _field(raw, 'dockerImage', 'docker_image'), _field(raw, 'flavor')
    require(type(image) is str and image and type(flavor) is str and flavor)
    secrets = _names(_field(raw, 'secrets', 'secret_names', 'secretNames'))
    return dict(image=image, flavor=flavor, command=command + arguments, secrets=secrets)


def job_record(raw, job_id, campaign_raw, context, witness_part, now, namespace=HF_NAMESPACE, pinned_image=True):
    """R3: bind the HF API record of the job to the campaign and to what the witness part claims, and return it in
    the normalized form review() checks again ({id, status, created, ended, spec}). Refused with an alert
    (`hf-job-mismatch`, exit 5) unless: the id is the job id given, the owner is `namespace`, the stage is COMPLETED,
    the job ran a docker image pinned by digest (not a Space), with no environment variables, sha(spec) is the
    campaign's `request` and the witness part's `request`, the context hashes to the campaign's and the witness
    part's `context`, the context's commit (`base`, the main the harness checked against) is in the job command, the
    context's image is the job's, and a `lts-campaign` label, if any, names this campaign. created <= ended <= now."""
    cfg = GATE['policy'](campaign_raw, list(decode(campaign_raw)['cases']))

    def refuse(why):
        raise Alert(dict(alert='hf-job-mismatch', job=job_id, campaign=sha(campaign_raw), why=why,
                         action='the HF job record does not match the campaign or its witness part: nothing signed. '
                         'Check the job id given to the reviewer; if it is right, the witness key signed for '
                         'another job: BATCH_HF_MODE=off and investigate the HF account (DESIGN.md R3)'))
    GATE['hx'](job_id, 24)
    if type(raw) is not dict or raw.get('id') != job_id:
        refuse('id')
    owner = raw.get('owner')
    if type(owner) is not dict or owner.get('name') != namespace:
        refuse('owner')
    status = raw.get('status')
    if (status.get('stage') if type(status) is dict else status) != 'COMPLETED':
        refuse('status')
    if _field(raw, 'spaceId', 'space_id') is not None:
        refuse('space image')
    try:
        spec = job_spec(raw)
    except ValueError:
        refuse('spec fields')
    if pinned_image and not re.fullmatch(r'[^@\s]+@sha256:[0-9a-f]{64}', spec['image']):
        refuse('image not pinned by digest')
    try:
        env = _names(_field(raw, 'environment', 'environment_variable_names', 'environmentVariableNames'))
    except ValueError:
        refuse('environment')
    if env:
        refuse('environment')
    try:
        created = _when(_field(raw, 'createdAt', 'created_at'))
        ended = _when(_field(raw, 'finishedAt', 'finished_at', 'endedAt', 'ended_at')
                      or _field(status if type(status) is dict else {}, 'finishedAt', 'finished_at'))
    except ValueError:
        refuse('timestamps')
    if not created <= ended <= now:
        refuse('timestamps')
    request = sha(encode(spec))
    if request != cfg['request']:
        refuse('spec')
    # what the witness part claims; review() then verifies its signature and the same fields against the campaign
    try:
        claim = decode(base64.b64decode(witness_part.split('.')[0], validate=True))
        claimed = (claim['request'], claim['report']['context'])
    except (ValueError, KeyError, TypeError, IndexError):
        refuse('witness part')
    if claimed != (request, cfg['context']):
        refuse('witness request or context')
    if type(context) is not dict or sha(encode(context)) != cfg['context']:
        refuse('context')
    base = context.get('base')
    if type(base) is not str or re.fullmatch('[0-9a-f]{40}', base) is None or \
            re.search(r'(?<![0-9a-f])%s(?![0-9a-f])' % base, '\n'.join(spec['command'])) is None:
        refuse('commit')
    if 'image' in context and context['image'] != spec['image']:
        refuse('context image')
    labels = raw.get('labels')
    if type(labels) is dict and 'lts-campaign' in labels and labels['lts-campaign'] != sha(campaign_raw):
        refuse('campaign label')
    return dict(id=job_id, status='COMPLETED', created=created, ended=ended, spec=spec)


POSITIVE_RECORD = ('schema campaign pr path blob sha256 item lint verdict reason olean replay observed why runtime '
                   'checker kind deps statement')
FULL_CAMPAIGNS, RATE, MINIMUM = 5, 0.10, 2  # DESIGN.md D4: 100 % at the start, then 10 %, at least 2
STATE_SCHEMA = 'lts/hf-review-state/1'


def _state_dir(state):
    """The reviewer's own state: a directory owned by it (root), writable by no one else, nor are its ancestors."""
    return W['trusted_dir'](str(state))


def _fsync_dir(d):
    fd = os.open(d, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _create_once(d, name, raw):
    """Write `d/name` atomically and durably, only if it does not exist yet: fsync'd temp file, link(2) (which never
    replaces), fsync of the directory. Returns False if another call created it first."""
    fd, tmp = tempfile.mkstemp(dir=d, prefix='.tmp-')
    os.fchmod(fd, 0o600)
    try:
        with os.fdopen(fd, 'wb') as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        try:
            os.link(tmp, os.path.join(d, name))
        except FileExistsError:
            return False
        _fsync_dir(d)
        return True
    finally:
        os.unlink(tmp)


def bind(state, campaign_sha, witness_part, job_id, witness_key, full=FULL_CAMPAIGNS, rate=RATE, minimum=MINIMUM):
    """The first witness part this reviewer verifies for a campaign is the only one it will ever answer for: the
    binding {campaign, witness: sha(witness part), job, rate, minimum} is stored before any sampled PR is printed, so
    the job cannot learn the sample (exit 2) and re-sign another witness part until no forged row is drawn. The rate
    is fixed at binding time: 1.0 while fewer than `full` campaigns were signed from this state, then `rate`."""
    d = _state_dir(state)
    GATE['hx'](campaign_sha)
    name = campaign_sha + '.json'
    want = dict(schema=STATE_SCHEMA, campaign=campaign_sha, witness=sha(witness_part.encode()), job=job_id)
    for _ in range(2):
        path = os.path.join(d, name)
        if os.path.lexists(path):
            got = decode(W['safe_read'](path, 4096, False))
            GATE['exact'](got, 'schema campaign witness job rate minimum')
            require(got['schema'] == STATE_SCHEMA and got['campaign'] == campaign_sha)
            if got['witness'] != want['witness'] or got['job'] != job_id:
                raise Mismatch(dict(alert='hf-witness-reroll', campaign=campaign_sha, job=job_id, bound_job=got['job'],
                                    witness=witness_key, action='another signed witness part or job for a campaign '
                                    'already seen: revoke witness key; BATCH_HF_MODE=off; investigate the HF account'))
            require(type(got['rate']) in (int, float) and 0 < got['rate'] <= 1 and type(got['minimum']) is int)
            return got
        require(type(rate) in (int, float) and 0 < rate <= 1 and type(minimum) is int and minimum >= 1)
        signed = sum(1 for n in os.listdir(d) if n.endswith('.signed'))
        doc = dict(want, rate=1.0 if signed < full else rate, minimum=minimum)
        _create_once(d, name, encode(doc))
    raise ValueError('state not readable')


def mark_signed(state, campaign_sha):
    _create_once(_state_dir(state), campaign_sha + '.signed', b'')


def check_record(rec, row, case, cfg, campaign_sha):
    require(type(rec) is dict and rec.get('schema') == W['RESULT_SCHEMA'] and rec.get('campaign') == campaign_sha)
    require(rec.get('pr') == row['pr'] and rec.get('item') == row['item'] == sha(encode(case)))
    if row['observed'] != 'positive':
        return
    GATE['exact'](rec, POSITIVE_RECORD)
    # the replay cannot vouch for reductions, value problems or replacements (the olean is not bound to the source)
    require(rec['kind'] in ('proof', 'disproof') and case['old'] is None)
    deps = rec['deps']
    require(type(deps) is list and len(deps) == len(case['files']) - 1)
    for (dpath, _, _), dep in zip(case['files'][1:], deps):
        require(type(dep) is list and len(dep) == 2 and dep[0] == dpath)
        GATE['hx'](dep[1])
    # the statement olean the replay imported: lint's module; a merged statement is the one prebuilt dependency
    stmt = rec['statement']
    require(type(stmt) is list and len(stmt) == 2 and type(stmt[0]) is str and stmt[0])
    GATE['hx'](stmt[1])
    require(len(deps) <= 1 and all(dep[1] == stmt[1] for dep in deps))
    path, oid, digest = case['files'][0]
    require(rec.get('observed') == 'positive' and rec.get('why') == '')
    require((rec.get('path'), rec.get('blob'), rec.get('sha256')) == (path, oid, digest))
    require(rec.get('lint') == row['lint'] and rec.get('verdict') == 'accepted')
    require(rec.get('runtime') == cfg['runtime'] and rec.get('checker') == cfg['files']['tools/check.sh'])
    rep = rec.get('replay')
    require(type(rep) is dict and set(rep) == W['REPLAY_KEYS'] and rep['replayed'] is True and rep['guard'] == 'ok')
    require(type(rep['axioms']) is list and not set(rep['axioms']) - ALLOWED)
    require(type(rep['imports']) is list and rep['imports'] and all(type(m) is str for m in rep['imports']))
    require(stmt[0] in rep['imports'])  # the recorded statement is one the replay imported
    GATE['hx'](rec.get('olean'))


def compare(chosen, want, native):
    """want: {pr: {lint, blob[, head]}}. A native result is one for the same head and blob (DESIGN.md R5): a result
    for another head or blob (the PR moved, or the wrong run) is not a result for this case, so it is still missing;
    one for this head and blob that is not `accepted` with the same lint is a mismatch."""
    missing, bad = [], []
    for p in chosen:
        n, w = native.get(p), want[p]
        if type(n) is not dict or n.get('blob') != w['blob'] or ('head' in w and n.get('head') != w['head']):
            missing.append(p)
        elif n.get('verdict') != 'accepted' or n.get('lint') != w['lint']:
            bad.append(p)
    return missing, bad


# ---------------------------------------------------------------- samples kept across campaigns (DESIGN.md §7)
SAMPLE_SCHEMA = 'lts/hf-review-sample/1'


def _sample_id(pr, head, blob):
    return sha(encode([str(pr), head, blob]))


def _read_state(d, name, limit=65536):
    return decode(W['safe_read'](os.path.join(d, name), limit, False))


def samples(state):
    """Every sample this reviewer ever drew: {id: doc}, doc = {schema, pr, head, blob, lint, campaign, witness,
    done}."""
    d = _state_dir(state)
    out = {}
    for n in sorted(os.listdir(d)):
        if n.startswith('sample-') and n.endswith('.json'):
            doc = _read_state(d, n)
            GATE['exact'](doc, 'schema pr head blob lint campaign witness')
            require(doc['schema'] == SAMPLE_SCHEMA and n == 'sample-%s.json' % _sample_id(doc['pr'], doc['head'],
                                                                                         doc['blob']))
            doc = dict(doc, done=os.path.lexists(os.path.join(d, n[:-len('.json')] + '.native')))
            out[n[len('sample-'):-len('.json')]] = doc
    return out


def keep_samples(state, campaign_sha, witness_key, chosen, want):
    """Store each drawn (pr, head, blob) once, before anything about the sample is printed."""
    d = _state_dir(state)
    for p in chosen:
        w = want[p]
        doc = dict(schema=SAMPLE_SCHEMA, pr=p, head=w['head'], blob=w['blob'], lint=w['lint'], campaign=campaign_sha,
                   witness=witness_key)
        _create_once(d, 'sample-%s.json' % _sample_id(p, w['head'], w['blob']), encode(doc))


def resolve(state, native):
    """Record native results for pending samples (same pr, head and blob). An accepted result with the sampled
    lint resolves the sample; any other result for it is a mismatch (exit 4). Returns the resolved sample ids."""
    d = _state_dir(state)
    done = []
    for sid, doc in samples(state).items():
        n = native.get(doc['pr']) if type(native) is dict else None
        if doc['done'] or type(n) is not dict or (n.get('head'), n.get('blob')) != (doc['head'], doc['blob']):
            continue
        if n.get('verdict') != 'accepted' or n.get('lint') != doc['lint']:
            raise Mismatch(dict(alert='hf-recheck-mismatch', campaign=doc['campaign'], prs=[doc['pr']],
                                witness=doc['witness'], action='revoke witness key; BATCH_HF_MODE=off'))
        _create_once(d, 'sample-%s.native' % sid, encode(dict(verdict='accepted', lint=doc['lint'])))
        done.append(sid)
    return done


def review(campaign_raw, witness_part, job, records, native, signer, keys_raw, now, state, full=FULL_CAMPAIGNS,
           rate=RATE, minimum=MINIMUM):
    obj = decode(campaign_raw)
    require(encode(obj) == campaign_raw)
    cfg = GATE['policy'](campaign_raw, list(obj['cases']))
    campaign_sha = sha(campaign_raw)
    require(signer.public == cfg['reviewer'])
    listed(keys_raw, 'witness', cfg['witness'], now)
    listed(keys_raw, 'reviewer', cfg['reviewer'], now)
    body, signature = witness_part.split('.')
    witness = GATE['verify'](cfg['witness'], body, signature)
    GATE['exact'](witness, 'schema request challenge started finished expires reusable report')
    GATE['exact'](job, 'id status created ended spec')
    GATE['hx'](job['id'], 24)
    # one signed witness part per campaign, bound before anything about the sample is printed
    bound = bind(state, campaign_sha, witness_part, job['id'], cfg['witness'], full, rate, minimum)
    require(witness['schema'] == W['OBS_SCHEMA'] and witness['reusable'] is False)
    require(witness['request'] == cfg['request'] and witness['challenge'] == cfg['challenge'])
    start, end, expiry = witness['started'], witness['finished'], witness['expires']
    require(all(type(t) is int for t in (start, end, expiry)))
    require(GATE['EXPIRY_MIN'] <= expiry - end <= GATE['EXPIRY_MAX'])
    require(cfg['opens'] <= start <= end <= now)
    report = witness['report']
    require(report['context'] == cfg['context'] and report['measurements'] == [cfg['runtime']] * 2)
    require(report['controls'] == GATE['CONTROL'])
    # R3: the HF job record, read by the caller from the HF API with a read-only token, normalized.
    require(job['status'] == 'COMPLETED' and sha(encode(job['spec'])) == cfg['request'])
    require(type(job['created']) is int and type(job['ended']) is int)
    require(job['created'] <= start and end <= job['ended'] <= now)
    # R4: every row is backed by a published record with exactly that hash.
    by_hash = {sha(encode(r)): r for r in records}
    rows = {}
    for row in report['rows']:
        pr = str(row['pr'])
        require(pr in cfg['cases'] and pr not in rows and row['result'] in by_hash)
        check_record(by_hash[row['result']], row, cfg['cases'][pr], cfg, campaign_sha)
        rows[pr] = row
    require(rows.keys() == cfg['cases'].keys())
    positives = sorted((p for p, r in rows.items() if r['observed'] == 'positive'), key=int)
    require(positives)
    # R5: the pre-signature sample, seeded by a reviewer secret over the signed witness part (sample_seed), plus every
    # positive whose pr, head or blob is a sample still pending from any earlier campaign (a sampled head whose native
    # re-check was outlived, then re-submitted, is drawn again: no fresh sample by delay).
    want = {p: dict(lint=rows[p]['lint'], head=cfg['cases'][p]['head'], blob=cfg['cases'][p]['files'][0][1])
            for p in positives}
    resolve(state, native)
    pending = [doc for doc in samples(state).values() if not doc['done']]
    forced = [p for p in positives if any(doc['pr'] == p or doc['head'] == want[p]['head']
                                          or doc['blob'] == want[p]['blob'] for doc in pending)]
    chosen = sorted(set(sample(positives, sample_seed(signer, witness_part), bound['rate'], bound['minimum']))
                    | set(forced), key=int)
    keep_samples(state, campaign_sha, cfg['witness'], chosen, want)
    resolve(state, native)
    missing, bad = compare(chosen, want, native)
    if bad:
        raise Mismatch(dict(alert='hf-recheck-mismatch', campaign=campaign_sha, job=job['id'],
                            witness=cfg['witness'], prs=bad, action='revoke witness key; BATCH_HF_MODE=off'))
    if now >= min(expiry, cfg['closes']):
        if missing:
            raise Alert(dict(alert='hf-sample-expired', campaign=campaign_sha, job=job['id'], witness=cfg['witness'],
                             prs=missing, action='the window closed before these native re-checks: they stay '
                             'pending in the reviewer state and are re-checked natively before any later HF accept '
                             'of the same pr, head or blob; investigate why the re-check was late'))
        require(False)  # too late to sign, nothing pending
    if missing:
        raise Pending(missing)
    endorsement = dict(schema=GATE['SCHEMA'], campaign=campaign_sha, job=job['id'], report=sha(encode(witness)),
                       issued=int(now), parity='reviewed', checks=CHECKS, accepted=positives)
    wire = witness_part + '.' + signer.part(endorsement)
    # R7: the worker's own verifier must accept exactly these rows, or nothing is published.
    require(sorted(GATE['evidence'](campaign_raw, cfg, wire, now + 1), key=int) == positives)
    mark_signed(state, campaign_sha)
    return encode(dict(campaign=cfg, receipt=wire))


def revoke(keys_raw, public):
    """The allow-list without `public` in either role. A removed key verifies nothing from the next main snapshot."""
    doc = decode(keys_raw)
    GATE['trusted_keys'](keys_raw)
    for role in ('witness', 'reviewer'):
        doc[role] = [e for e in doc[role] if e['key'] != public]
    out = (json.dumps(doc, indent=2) + '\n').encode()
    GATE['trusted_keys'](out)
    return out


RECHECK_SCHEMA = 'lts/hf-stock-recheck/1'


def stock_recheck(records, native, keys_raw, witness_key, rate=RATE, seed='', minimum=MINIMUM, state=None,
                  day=None, today=None):
    """Section 7, after acceptance. records: published result records of accepted rows (any number of jobs).
    The seed is fresh urandom (never derived from the records, which the job wrote). With `state` (the CLI always
    passes it) the day's sample is drawn once and kept: `recheck-<day>.json` {schema, day, seed, chosen: {pr: {lint,
    blob}}}, written before it is printed, so calling again cannot draw another sample; a day whose sample was never
    completed (`recheck-<day>.done` missing) once that day is over is an alert (exit 5), not a silent skip."""
    by_pr = {str(r['pr']): r for r in records if r.get('observed') == 'positive'}
    if state is None:
        seed = seed or os.urandom(32).hex()
        chosen = sample(list(by_pr), seed, rate, minimum)
        want = {p: dict(lint=by_pr[p]['lint'], blob=by_pr[p].get('blob')) for p in chosen}
    else:
        d = _state_dir(state)
        today = today or time.strftime('%Y-%m-%d', time.gmtime())
        day = day or today
        require(re.fullmatch(r'\d{4}-\d{2}-\d{2}', day) is not None and day <= today)
        late = sorted(n[len('recheck-'):-len('.json')] for n in os.listdir(d)
                      if n.startswith('recheck-') and n.endswith('.json')
                      and not os.path.lexists(os.path.join(d, n[:-len('.json')] + '.done'))
                      and n[len('recheck-'):-len('.json')] < today and n != 'recheck-%s.json' % day)
        name = 'recheck-%s.json' % day
        if not os.path.lexists(os.path.join(d, name)):
            require(day == today)  # a past day's sample can only be completed, never drawn late
            seed = os.urandom(32).hex()
            chosen = sample(list(by_pr), seed, rate, minimum)
            _create_once(d, name, encode(dict(schema=RECHECK_SCHEMA, day=day, seed=seed, chosen={
                p: dict(lint=by_pr[p]['lint'], blob=by_pr[p].get('blob')) for p in chosen})))
        doc = _read_state(d, name, 1 << 20)
        GATE['exact'](doc, 'schema day seed chosen')
        require(doc['schema'] == RECHECK_SCHEMA and doc['day'] == day and type(doc['chosen']) is dict)
        seed, want = doc['seed'], doc['chosen']
        chosen = sorted(want, key=int)
    missing, bad = compare(chosen, want, native)
    if bad:
        raise Mismatch(dict(alert='hf-stock-recheck-mismatch', prs=bad, witness=witness_key,
                            action='revoke witness key; BATCH_HF_MODE=off; re-check every accept it signed',
                            revoked=revoke(keys_raw, witness_key).decode()))
    if state is not None:
        if missing and day < today:
            raise Alert(dict(alert='hf-stock-recheck-missing', day=day, prs=missing, witness=witness_key,
                             action='the daily stock re-check of %s was never completed: run it now' % day))
        if not missing:
            _create_once(d, 'recheck-%s.done' % day, b'')
        if late:
            raise Alert(dict(alert='hf-stock-recheck-missing', days=late, witness=witness_key,
                             action='earlier daily stock re-checks were never completed: run them with --day'))
    if missing:
        raise Pending(missing, seed)
    return chosen


# ---------------------------------------------------------------- R5: native re-checks on GitHub runners
ACCEPTED_SCHEMA = 'lts/hf-review-accepted/1'
NO_RESULT = ('fault', 'defer')  # an infrastructure outcome, not a verdict: the sample stays pending (never a mismatch)


def native_result(pr, verdict_doc, head, blob):
    """One native re-check (tools/batch_check.sh `commit` on the runner: the same lint, compile and audit as the
    native path), as review()/resolve()/stock_recheck() compare it: {pr: {verdict, lint, head, blob}}. lint is the
    sha256 of the canonical lint result, as the witness hashes lint.json: check.sh's verdict.json is lint.json plus
    verdict, reason and log. head and blob are what git says the check ran on (the caller fetched that commit and
    hashed the file). A fault or defer (out of memory, cache miss, network) is no result."""
    require(re.fullmatch(r'[1-9][0-9]{0,8}', str(pr)) is not None)
    GATE['hx'](head, 40)
    GATE['hx'](blob, 40)
    if type(verdict_doc) is not dict or type(verdict_doc.get('verdict')) is not str \
            or verdict_doc['verdict'] in NO_RESULT:
        return {}
    lint = {k: v for k, v in verdict_doc.items() if k not in ('verdict', 'reason', 'log')}
    return {str(pr): dict(verdict=verdict_doc['verdict'], lint=sha(encode(lint)), head=head, blob=blob)}


def merge_native(docs):
    """Several native-result outputs into one {pr: result}; the same pr twice must be the same result."""
    out = {}
    for doc in docs:
        require(type(doc) is dict)
        for pr, res in doc.items():
            require(type(res) is dict and out.get(pr, res) == res)
            out[pr] = res
    return out


def plan(prs, campaign_raw=None, context=None, state=None):
    """What the native job checks for each sampled pr: {pr, head, path, blob, base}. base is the main commit the
    campaign was checked against (the context's `base`): the native check stages the file on that main, so a proof
    merged since then is still a new file there. From the campaign (pre-signature sample) or from the accepted
    records kept in --state (stock re-check)."""
    out = []
    if campaign_raw is not None:
        cfg = GATE['policy'](campaign_raw, list(decode(campaign_raw)['cases']))
        require(type(context) is dict and sha(encode(context)) == cfg['context'])
        base = GATE['hx'](context.get('base'), 40)
        for p in prs:
            case = cfg['cases'][str(p)]
            path, oid, _ = case['files'][0]
            out.append(dict(pr=str(p), head=case['head'], path=path, blob=oid, base=base))
    else:
        latest = {}
        for doc in accepted_docs(state):
            for e in doc['entries']:
                if e['pr'] not in latest or latest[e['pr']][0] <= doc['signed']:
                    latest[e['pr']] = (doc['signed'], dict(pr=e['pr'], head=e['head'], path=e['path'], blob=e['blob'],
                                                           base=doc['base']))
        out = [latest[str(p)][1] for p in prs]
    return sorted(out, key=lambda e: int(e['pr']))


def remember_accepted(state, campaign_raw, context, packet, now):
    """After signing: keep the accepted rows (pr, head, path, blob, lint) in --state for the daily stock re-check."""
    obj = decode(packet)
    cfg = GATE['policy'](campaign_raw, list(decode(campaign_raw)['cases']))
    require(obj['campaign'] == cfg and type(context) is dict and sha(encode(context)) == cfg['context'])
    parts = obj['receipt'].split('.')
    require(len(parts) == 4)
    witness = decode(base64.b64decode(parts[0], validate=True))
    endorsement = decode(base64.b64decode(parts[2], validate=True))
    rows = {str(r['pr']): r for r in witness['report']['rows']}
    entries = []
    for p in endorsement['accepted']:
        path, oid, _ = cfg['cases'][p]['files'][0]
        entries.append(dict(pr=p, head=cfg['cases'][p]['head'], path=path, blob=oid, lint=rows[p]['lint']))
    campaign_sha = sha(campaign_raw)
    _create_once(_state_dir(state), 'accepted-%s.json' % campaign_sha, encode(dict(
        schema=ACCEPTED_SCHEMA, campaign=campaign_sha, witness=cfg['witness'], base=GATE['hx'](context['base'], 40),
        signed=int(now), entries=entries)))


def accepted_docs(state):
    d = _state_dir(state)
    out = []
    for n in sorted(os.listdir(d)):
        if n.startswith('accepted-') and n.endswith('.json'):
            doc = _read_state(d, n, 1 << 20)
            GATE['exact'](doc, 'schema campaign witness base signed entries')
            require(doc['schema'] == ACCEPTED_SCHEMA and n == 'accepted-%s.json' % doc['campaign'])
            out.append(doc)
    return out


def recent_accepted(state, now, hours=24):
    """The HF accepts signed from this state in the last `hours`: (records for stock_recheck, the latest witness
    key), or ([], None)."""
    docs = sorted((doc for doc in accepted_docs(state) if doc['signed'] >= now - hours * 3600),
                  key=lambda doc: doc['signed'])
    records = [dict(pr=e['pr'], observed='positive', lint=e['lint'], blob=e['blob']) for doc in docs
               for e in doc['entries']]
    return records, (docs[-1]['witness'] if docs else None)


# ---------------------------------------------------------------- the state directory, kept on a branch
# The runner is thrown away after each job, so --state lives between runs on the branch `hf-review-state` (DESIGN.md
# R0, R5, section 7): state/<file> (the files of --state), manifest.json ({name: sha256}) and snapshot.json, the
# reviewer key's signature over {schema, seq, key, manifest: sha256(manifest.json)}. Loading checks every snapshot
# of the branch's first-parent history: snapshot n has seq n and a valid signature by a reviewer key (listed now, or
# retired and given explicitly), each manifest contains the previous one unchanged (the state only grows: a binding,
# a sample or its native result can never be removed or replaced), and the head is signed by a key listed now and
# matches the files. A commit that is not the reviewer's (an edit, a revert to an older snapshot, a junk file) makes
# every later load refuse, so a writer of the repository can only stop the reviewer, never weaken it. The branch must
# refuse force pushes and deletion (a ruleset), or an old history could be pushed back.
SNAPSHOT_SCHEMA = 'lts/hf-review-state-snapshot/1'
STATE_NAME = re.compile(r'[A-Za-z0-9][A-Za-z0-9._-]{0,127}')


def manifest(state):
    d = _state_dir(state)
    out = {}
    for n in sorted(os.listdir(d)):
        require(STATE_NAME.fullmatch(n) is not None)
        out[n] = sha(W['safe_read'](os.path.join(d, n), 8 << 20, False))
    return out


def _snapshot(part):
    body, signature = part.strip().split('.')
    doc = decode(base64.b64decode(body, validate=True))
    GATE['exact'](doc, 'schema seq key manifest')
    require(doc['schema'] == SNAPSHOT_SCHEMA and type(doc['seq']) is int and doc['seq'] >= 1)
    GATE['hx'](doc['manifest'])
    require(GATE['verify'](doc['key'], body, signature) == doc)
    return doc


def state_load(branch, history, keys_raw, state, retired=()):
    """Verify the branch (checked-out head `branch`, and `history`: one directory per first-parent commit, oldest
    first, each with that commit's snapshot.json and manifest.json) and copy its files into the empty --state.
    Returns the head's seq (0 for no branch yet)."""
    d = _state_dir(state)
    require(not os.listdir(d))
    roles = GATE['trusted_keys'](keys_raw)
    listed_now = set(roles['reviewer'])
    allowed = listed_now | {GATE['public_key'](k) for k in retired}
    hist = sorted(Path(history).iterdir()) if history and Path(history).exists() else []
    branch = Path(branch)
    if not hist:
        require(not (branch / 'snapshot.json').exists() and not (branch / 'state').exists())
        return 0
    prev, doc, man_raw = {}, None, None
    for i, h in enumerate(hist, 1):
        doc = _snapshot((h / 'snapshot.json').read_text())
        require(doc['seq'] == i and GATE['public_key'](doc['key']) in allowed)
        man_raw = (h / 'manifest.json').read_bytes()
        require(sha(man_raw) == doc['manifest'])
        man = decode(man_raw)
        require(type(man) is dict and all(man.get(k) == v for k, v in prev.items()))
        prev = man
    require(GATE['public_key'](doc['key']) in listed_now)
    require((branch / 'snapshot.json').read_text() == (hist[-1] / 'snapshot.json').read_text())
    require((branch / 'manifest.json').read_bytes() == man_raw)
    files = sorted(os.listdir(branch / 'state')) if (branch / 'state').exists() else []
    require(files == sorted(prev))
    for n in files:
        require(STATE_NAME.fullmatch(n) is not None)
        raw = W['safe_read'](str(branch / 'state' / n), 8 << 20, False)
        require(sha(raw) == prev[n])
        _create_once(d, n, raw)
    require(manifest(state) == prev)
    return doc['seq']


def state_save(state, branch, signer, seq):
    """Write --state into `branch` (the head state_load verified, at `seq`) as snapshot seq + 1, signed. Returns the
    new seq, or `seq` when nothing changed (then nothing is written)."""
    import shutil
    branch = Path(branch)
    man = manifest(state)
    if seq:
        old = decode((branch / 'manifest.json').read_bytes())
        require(_snapshot((branch / 'snapshot.json').read_text())['seq'] == seq)
        require(all(man.get(k) == v for k, v in old.items()))  # append-only, here too
        if man == old:
            return seq  # nothing new: no snapshot, no commit
    else:
        require(not (branch / 'snapshot.json').exists())
    if (branch / 'state').exists():
        shutil.rmtree(branch / 'state')
    (branch / 'state').mkdir()
    d = _state_dir(state)
    for n in man:
        (branch / 'state' / n).write_bytes(W['safe_read'](os.path.join(d, n), 8 << 20, False))
    man_raw = encode(man)
    (branch / 'manifest.json').write_bytes(man_raw)
    (branch / 'snapshot.json').write_text(signer.part(dict(schema=SNAPSHOT_SCHEMA, seq=seq + 1, key=signer.public,
                                                           manifest=sha(man_raw))) + '\n')
    return seq + 1


def _jsonl(path):
    return [decode(line) for line in Path(path).read_bytes().splitlines() if line.strip()]


def _key_line():
    """The reviewer key: one base64 line on stdin (never argv or a file)."""
    return W['Signer'](sys.stdin.readline())


def main(argv):
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('review')
    for k in ('campaign', 'context', 'witness', 'records', 'rechecks', 'keys'):
        r.add_argument('--' + k, required=True)
    job = r.add_mutually_exclusive_group(required=True)
    job.add_argument('--hf-job', help='HF job id: its record is read from the HF API with $HF_TOKEN (read-only)')
    job.add_argument('--job-record', help='the HF API record of the job, as fetched (JSON)')
    r.add_argument('--job-id', help='with --job-record: the job id it must be')
    r.add_argument('--namespace', default=HF_NAMESPACE)
    r.add_argument('--allow-unpinned-image', action='store_true', help='tests only: an image tag, not a digest')
    r.add_argument('--state', required=True)
    r.add_argument('--full-campaigns', type=int, default=FULL_CAMPAIGNS)
    r.add_argument('--rate', type=float, default=RATE)
    r.add_argument('--minimum', type=int, default=MINIMUM)
    r.add_argument('--revoked-out')
    r.add_argument('--packet-out', help='also write the packet (exact bytes, no newline) here')
    s = sub.add_parser('recheck')
    for k in ('native', 'keys', 'state'):
        s.add_argument('--' + k, required=True)
    s.add_argument('--records', help='default: the accepts signed from --state in the last 24 h')
    s.add_argument('--witness-key', help='default: the witness key of the latest of those accepts')
    s.add_argument('--rate', type=float, default=RATE)
    s.add_argument('--day', help='complete an earlier UTC day (YYYY-MM-DD) already drawn')
    v = sub.add_parser('resolve')
    for k in ('native', 'state'):
        v.add_argument('--' + k, required=True)
    n = sub.add_parser('native-result')
    for k in ('pr', 'head', 'blob', 'verdict'):
        n.add_argument('--' + k, required=True)
    m = sub.add_parser('native-merge')
    m.add_argument('files', nargs='*')
    pl = sub.add_parser('plan')
    pl.add_argument('--prs', required=True, help='JSON list of pull request numbers')
    pl.add_argument('--campaign')
    pl.add_argument('--context')
    pl.add_argument('--state')
    sl = sub.add_parser('state-load')
    for k in ('branch', 'history', 'keys', 'state'):
        sl.add_argument('--' + k, required=True)
    sl.add_argument('--retired', default='', help='retired reviewer public keys, space-separated')
    ss = sub.add_parser('state-save')
    for k in ('branch', 'state'):
        ss.add_argument('--' + k, required=True)
    ss.add_argument('--seq', type=int, required=True)
    a = ap.parse_args(argv)
    try:
        if a.cmd == 'review':
            signer = _key_line()
            keys = Path(a.keys).read_bytes()
            campaign_raw, part = Path(a.campaign).read_bytes(), Path(a.witness).read_text().strip()
            context = decode(Path(a.context).read_bytes())
            now = int(time.time())
            if a.hf_job:
                job_id = a.hf_job
                raw_job = fetch_job(job_id, os.environ.get('HF_TOKEN', ''), a.namespace)
            else:
                job_id = a.job_id
                raw_job = decode(Path(a.job_record).read_bytes())
            job_doc = job_record(raw_job, job_id, campaign_raw, context, part, now, a.namespace,
                                 not a.allow_unpinned_image)
            packet = review(campaign_raw, part, job_doc, _jsonl(a.records), decode(Path(a.rechecks).read_bytes()),
                            signer, keys, now, a.state, a.full_campaigns, a.rate, a.minimum)
            remember_accepted(a.state, campaign_raw, context, packet, now)
            if a.packet_out:
                Path(a.packet_out).write_bytes(packet)
            sys.stdout.buffer.write(packet + b'\n')
        elif a.cmd == 'resolve':
            print(json.dumps(dict(ok=True, resolved=resolve(a.state, decode(Path(a.native).read_bytes())),
                                  pending=sorted(d['pr'] for d in samples(a.state).values() if not d['done']))))
        elif a.cmd == 'recheck':
            if a.records:
                records, witness_key = _jsonl(a.records), a.witness_key
            else:
                records, witness_key = recent_accepted(a.state, int(time.time()))
                witness_key = a.witness_key or witness_key
            if witness_key is None:  # nothing accepted in the last 24 h: nothing to draw, earlier days still alert
                witness_key = ''
            chosen = stock_recheck(records, decode(Path(a.native).read_bytes()), Path(a.keys).read_bytes(),
                                   witness_key, a.rate, state=a.state, day=a.day)
            print(json.dumps(dict(ok=True, rechecked=chosen)))
        elif a.cmd == 'native-result':
            print(json.dumps(native_result(a.pr, decode(Path(a.verdict).read_bytes()) if Path(a.verdict).stat().st_size
                                           else None, a.head, a.blob)))
        elif a.cmd == 'native-merge':
            print(json.dumps(merge_native([decode(Path(f).read_bytes()) for f in a.files]), sort_keys=True))
        elif a.cmd == 'plan':
            prs = decode(a.prs)
            require(type(prs) is list and all(type(p) in (str, int) for p in prs))
            if a.campaign:
                out = plan(prs, Path(a.campaign).read_bytes(), decode(Path(a.context).read_bytes()))
            else:
                out = plan(prs, state=a.state)
            print(json.dumps(out))
        elif a.cmd == 'state-load':
            seq = state_load(a.branch, a.history, Path(a.keys).read_bytes(), a.state, a.retired.split())
            print(json.dumps(dict(ok=True, seq=seq)))
        elif a.cmd == 'state-save':
            print(json.dumps(dict(ok=True, seq=state_save(a.state, a.branch, _key_line(), a.seq))))
        return 0
    except Pending as e:
        print(json.dumps(dict(pending=e.prs, seed=e.seed) if e.seed else dict(pending=e.prs)))
        return 2
    except Mismatch as e:
        if a.cmd == 'review' and a.revoked_out and e.alert.get('witness'):
            Path(a.revoked_out).write_bytes(revoke(Path(a.keys).read_bytes(), e.alert['witness']))
        print(json.dumps(e.alert))
        return 4
    except Alert as e:
        print(json.dumps(e.alert))
        return 5


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv[1:]))
    except SystemExit:
        raise
    except Exception as e:  # fail closed: nothing signed
        sys.stderr.write('hf_review: refusing to sign: %s: %s\n' % (type(e).__name__, str(e)[:300]))
        sys.exit(3)
