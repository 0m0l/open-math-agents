#!/usr/bin/env python3
"""HF Jobs witness: the only process of a checker job that holds the witness signing key (see tools/hf/DESIGN.md).

Inert in the repository: nothing on GitHub runs it, and tools/hf_gate.py accepts nothing while
tools/hf_trusted_keys.json lists no key. It exists so that the code a listed witness key runs is reviewed with it.

The batch harness (lts_batch_check.py, root, trusted) starts this file as a separate process before any check:

    python3 -I hf_witness.py serve --campaign C.json --context X.json --runtime R.json --replay P.json

and writes the key (base64 of the 32-byte Ed25519 seed, from the HF Job secret LTS_WITNESS_KEY, removed from the
harness's own os.environ first) as the first line of this process's stdin. The key never touches the disk, an argv
or an environment, and no process that elaborates contributor Lean is ever given it: those run under
lts_sandbox.py on uids 50000-65000; the witness's own replays run on 45000-49999; this process stays root,
non-dumpable, outside both ranges.

Then, one JSON request per line, one JSON answer per line:
    {"op": "control", "name": <CONTROL[i]>, "obs": OBS}   the job's two controls, before any case
    {"op": "observe", "pr": "<n>", "obs": OBS}            one campaign case, after its sandboxed check ended
    {"op": "finish"}                                      -> {"ok": true, "wire": "<body>.<signature>", "records": [...]}
OBS = {"body": <the harness's staged copy of the file>, "lint": <lint.json>, "verdict": <check.sh verdict.json>,
       "olean": <the .olean check.sh wrote with OMA_OLEAN_OUT>, "deps": [{"source": S, "olean": O}, ...]}.
"deps" lists, in the order of the case's files[1:], the merged statements the harness prebuilt from main before
any contributor code ran and before this process started (DESIGN.md H3): the source, and the olean exactly as Lean
resolves the statement's module in the search path. It may be left out when files[1:] is empty. The witness reads
these itself (no symlink in any component of the path, no FIFO, bounded size; one link, except for the hash-pinned
body, which the harness may hardlink), re-derives every hash, copies the .olean once from the descriptor it hashed
into a witness-owned read-only file, and runs its OWN replay of that copy: the toolchain's `lean --run
hf_replay.lean` (no lake), under lts_sandbox.py on a fresh uid, with a command line and environment it builds itself
from replay.json = {"python", "toolchain", "search_path", ["timeout", "nproc"]} (DESIGN.md H6). A check.sh verdict
alone never makes a row positive.

Any inconsistency in the job's own inputs (wrong bytes for a pinned case, a moved runtime, a control that behaves
wrongly, a clock outside the campaign window) is fatal: the witness exits 3 and signs nothing.
"""
import base64
import ctypes
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess as sp
import sys
import tempfile
import time

OBS_SCHEMA = 'lts/isolated-observation/1'
RESULT_SCHEMA = 'lts/hf-result/1'
REPLAY_SCHEMA = 'lts/hf-replay/1'
POSITIVE = 'proofs/Erdos501.erdos_501.variants.gladysz_size2.lean'
CONTROL = [POSITIVE, 'neg/wrong/' + POSITIVE]  # as tools/hf_gate.py CONTROL
ALLOWED_AXIOMS = frozenset(('propext', 'Classical.choice', 'Quot.sound'))  # as tools/check.sh
# tools/hf_gate.py: EXPIRY_MIN <= expires - finished <= EXPIRY_MAX. The window is the campaign's (context.expiry,
# pinned by the context hash), default EXPIRY: it must cover the reviewer's pre-signature native re-checks (a Mathlib
# proof can take most of an hour on a GitHub runner) and the worker's use of the packet (DESIGN.md R2).
EXPIRY, EXPIRY_MIN, EXPIRY_MAX = 3600, 900, 10800
MEASURE_LIMIT = 1 << 30  # a runtime file larger than 1 GiB is refused
DER = bytes.fromhex('302a300506032b6570032100')    # SubjectPublicKeyInfo prefix, Ed25519
PKCS8 = bytes.fromhex('302e020100300506032b657004220420')
WITNESS_UIDS = range(45000, 50000)  # the witness's replays; the harness's checks use 50000-65000
LIMITS = dict(body=4 << 20, lint=1 << 20, verdict=8 << 20, olean=512 << 20, replay=65536)
# Kinds the replay cannot vouch for: the olean is not bound to the source, so a reduction's H1..Hk, a value
# problem's OMA.answer or a shorter replacement could come from another compiled file. Native check only.
NATIVE_ONLY = ('reduction', 'value')


class WitnessError(Exception):
    """Fatal: sign nothing."""


def require(ok, why='witness check failed'):
    if not ok:
        raise WitnessError(why)


def encode(obj):  # byte-identical to tools/hf_gate.py encode()
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(',', ':'), allow_nan=False).encode()


def _unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), 'duplicate JSON key')
    return obj


def decode(raw):
    return json.loads(raw, object_pairs_hook=_unique)


def _no_constant(name):
    raise WitnessError('non-finite JSON number: %s' % name)


def _finite(text):
    v = float(text)
    require(v == v and v not in (float('inf'), float('-inf')), 'non-finite JSON number')
    return v


def decode_untrusted(raw):
    """JSON a sandboxed process wrote: no NaN/Infinity (encode() could not hash it), no duplicate keys, bounded depth.
    Any failure is a WitnessError, which the caller turns into a non-positive row, never a crash of the job."""
    try:
        return json.loads(raw, object_pairs_hook=_unique, parse_constant=_no_constant, parse_float=_finite)
    except (ValueError, RecursionError, UnicodeDecodeError) as e:
        raise WitnessError('bad JSON: %s' % type(e).__name__)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest()


def hx(v, width=64):
    require(type(v) is str and len(v) == width and re.fullmatch('[a-f0-9]+', v) is not None, 'bad hex')
    return v


def b64(raw):
    return base64.b64encode(raw).decode()


# ---------------------------------------------------------------- files written by sandboxed processes

def open_nofollow(path, flags=os.O_RDONLY | os.O_NONBLOCK):
    """Open `path` one component at a time from `/`, each with O_NOFOLLOW (openat): a symlink anywhere in the path,
    not only in its last component, is refused. The path must be absolute and normalized (no `.`, `..`, `//`)."""
    require(type(path) is str and path.startswith('/') and os.path.normpath(path) == path and '\0' not in path
            and path != '/', 'path must be absolute and normalized: %r' % (path,))
    parts = path.split('/')[1:]
    walk = os.O_PATH | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    try:
        fd = os.open('/', walk)
        try:
            for part in parts[:-1]:
                nxt = os.open(part, walk, dir_fd=fd)
                os.close(fd)
                fd = nxt
            return os.open(parts[-1], flags | os.O_NOFOLLOW | os.O_CLOEXEC, dir_fd=fd)
        finally:
            os.close(fd)
    except OSError as e:
        raise WitnessError('cannot open %s: %s' % (path, e.strerror))


def _open_regular(path, limit, one_link=True):
    fd = open_nofollow(path)
    st = os.fstat(fd)
    if not stat.S_ISREG(st.st_mode) or (one_link and st.st_nlink != 1) or st.st_size > limit:
        os.close(fd)
        raise WitnessError('not a bounded regular file: %s' % path)
    return fd


def safe_read(path, limit, one_link=True):
    """One read from one descriptor. one_link=False only for bytes the caller then checks against a pinned hash
    (the harness stages a submission with a hard link, as tools/batch_check.sh does)."""
    fd = _open_regular(path, limit, one_link)
    with os.fdopen(fd, 'rb') as f:
        data = f.read(limit + 1)
    require(len(data) <= limit, 'file grew: %s' % path)
    return data


def copy_in(path, limit, into):
    """Copy a file a sandboxed process wrote, once, from the descriptor that was checked, into a new file of the
    witness's own directory `into`; hash what was copied. Returns (sha256, copy path). The copy is read-only and
    owned by the witness, so nothing can swap it between the hash and the replay (no A-B-A on the original)."""
    src = _open_regular(path, limit)
    fd, dst = tempfile.mkstemp(dir=into, suffix='.olean')
    h, n = hashlib.sha256(), 0
    try:
        with os.fdopen(src, 'rb') as f, os.fdopen(fd, 'wb') as out:
            for chunk in iter(lambda: f.read(1 << 20), b''):
                n += len(chunk)
                require(n <= limit, 'file grew: %s' % path)
                h.update(chunk)
                out.write(chunk)
            os.fchmod(out.fileno(), 0o444)
    except BaseException:
        os.unlink(dst)
        raise
    return h.hexdigest(), dst


def safe_sha256(path, limit, one_link=True):
    fd = _open_regular(path, limit, one_link)
    h, n = hashlib.sha256(), 0
    with os.fdopen(fd, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            n += len(chunk)
            require(n <= limit, 'file grew: %s' % path)
            h.update(chunk)
    return h.hexdigest()


def measure(spec):
    """Runtime digest: sha256 of every listed file (toolchain binaries, checker, sandbox, this file, the replay
    program) plus fixed values (image digest, cache index, Mathlib rev). The campaign pins the result as `runtime`."""
    require(type(spec) is dict and set(spec) == {'files', 'values'}, 'bad runtime spec')
    files, values = spec['files'], spec['values']
    require(type(files) is dict and type(values) is dict and files, 'bad runtime spec')
    digests = {}
    for label, path in sorted(files.items()):
        # the file the path names now (python3 is usually a link to python3.X), then opened without following any
        # link in any component, bounded, regular, one read: what is hashed is what trusted_file() checks
        require(type(path) is str and os.path.isabs(path), 'runtime path must be absolute')
        digests[label] = safe_sha256(os.path.realpath(path), MEASURE_LIMIT, one_link=False)
    require(all(type(v) is str for v in values.values()), 'bad runtime value')
    return sha(encode({'files': digests, 'values': values}))


def _owners():
    return {0, os.geteuid()}


def _trusted_ancestors(real):
    owners = _owners()
    up = os.path.dirname(real)
    while True:
        a = os.lstat(up)
        # a sticky world-writable ancestor (/tmp) cannot rename an entry it does not own
        require(a.st_uid in owners and (a.st_mode & 0o022 == 0 or a.st_mode & stat.S_ISVTX), 'writable ancestor %s' % up)
        if up == os.path.dirname(up):
            break
        up = os.path.dirname(up)


def trusted_file(path):
    """A file the replay executes or reads as code (python, lts_sandbox.py, lean, hf_replay.lean): a regular file
    owned by root (or the witness), writable by no one else, and so is every ancestor directory. Checked at the start,
    before every replay and at the end; a sandbox uid can never change owner or mode of a root file, so with the
    measurement this closes an A-B-A swap between the two runtime measurements. Returns the real path."""
    require(type(path) is str and os.path.isabs(path), 'executable path must be absolute')
    try:
        real = os.path.realpath(path)
        st = os.lstat(real)
        require(stat.S_ISREG(st.st_mode) and st.st_uid in _owners() and st.st_mode & 0o022 == 0,
                'not a read-only root file: %s' % path)
        _trusted_ancestors(real)
    except OSError as e:
        raise WitnessError('cannot check %s: %s' % (path, e.strerror))
    return real


def trusted_dir(root):
    """The replay's search path (DESIGN.md H3): `root`, each of its ancestors and everything under it is owned by
    root (or by the witness) and writable by no one else, so no sandbox uid can add, replace or rename a module the
    replay imports. A link may only point inside `root`. Returns the real path."""
    require(type(root) is str and os.path.isabs(root), 'search path entry must be absolute')
    real = os.path.realpath(root)
    owners = _owners()
    st = os.lstat(real)
    require(stat.S_ISDIR(st.st_mode), 'search path entry is not a directory: %s' % root)
    _trusted_ancestors(real)
    for d, dirs, files in os.walk(real, followlinks=False):
        for name in [''] + dirs + files:
            p = os.path.join(d, name) if name else d
            st = os.lstat(p)
            # a symlink's own mode bits are always 0777 on Linux and mean nothing: only its owner and target matter
            # (it can only be replaced through its directory, which is checked too)
            require(st.st_uid in owners and (stat.S_ISLNK(st.st_mode) or st.st_mode & 0o022 == 0),
                    'not read-only to the sandbox: %s' % p)
            if stat.S_ISLNK(st.st_mode):
                target = os.path.realpath(p)
                require(target == real or target.startswith(real + os.sep), 'link out of the search path: %s' % p)
    return real


def inside(path, roots):
    real = os.path.realpath(path)
    return any(real == r or real.startswith(r + os.sep) for r in roots)


def module_file(module):
    """`A.B.«501»` -> `A/B/501.olean`, as Lean finds a module in a search path entry."""
    require(type(module) is str and NAME.fullmatch(module) is not None, 'bad module name')
    parts = [p[1:-1] if p.startswith('«') else p for p in re.findall(r'«[^«»]+»|[^.«»]+', module)]
    require(parts and all(p not in ('.', '..') and '/' not in p for p in parts), 'bad module name')
    return os.path.join(*parts) + '.olean'


def statement_module(path):
    """tools/hf_gate.py import_matches(): the module of a merged statement file."""
    require(type(path) is str and re.fullmatch(r'statements/[A-Za-z0-9_.\'-]+\.lean', path) is not None,
            'not a statement file')
    return 'OMAStatements.S_' + re.sub('[^A-Za-z0-9]', '_', path[len('statements/'):-len('.lean')])


def merged_module(path):
    """The module tools/oma_stage.lean stages a merged file as: statements/x.lean -> OMAStatements.S_x,
    reductions/x.lean -> OMAReductions.R_x; None for anything else (never raises: files[1:] is campaign data)."""
    m = re.fullmatch(r"(statements|reductions)/([A-Za-z0-9_.'-]+)\.lean", path) if type(path) is str else None
    if m is None:
        return None
    lib, prefix = ('OMAStatements', 'S_') if m.group(1) == 'statements' else ('OMAReductions', 'R_')
    return lib + '.' + prefix + re.sub('[^A-Za-z0-9]', '_', m.group(2))


def allowed_import(module, lint_import):
    """tools/lint.py: the first import is the target's module, further ones are Mathlib modules; Init is implicit."""
    return module in ('Init', lint_import) or module == 'Mathlib' or module.startswith('Mathlib.')


# ---------------------------------------------------------------- Ed25519, key in memory only

def harden():
    """No core dumps, no ptrace/proc-mem by anyone without CAP_SYS_PTRACE, never on a sandbox uid."""
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    libc = ctypes.CDLL(None, use_errno=True)
    require(libc.prctl(4, 0, 0, 0, 0) == 0, 'PR_SET_DUMPABLE')  # PR_SET_DUMPABLE = 4
    require(os.getuid() not in range(45000, 65001), 'witness on a sandbox uid')


class Signer:
    """Holds one Ed25519 seed in memory. `cryptography` when importable, else the openssl CLI over a pipe."""

    def __init__(self, seed_b64, force_openssl=False):
        seed = base64.b64decode(seed_b64.strip(), validate=True)
        require(len(seed) == 32, 'witness key must be a 32-byte Ed25519 seed')
        der = PKCS8 + seed
        self._pem = (b'-----BEGIN PRIVATE KEY-----\n' + base64.encodebytes(der) + b'-----END PRIVATE KEY-----\n')
        self._key = None
        if not force_openssl:
            try:
                from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
                self._key = Ed25519PrivateKey.from_private_bytes(seed)
            except ImportError:
                self._key = None
        if self._key is not None:
            from cryptography.hazmat.primitives import serialization
            pub = self._key.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
            self.public = b64(DER + pub)
        else:
            out = sp.run(['openssl', 'pkey', '-pubout', '-outform', 'DER'], input=self._pem, capture_output=True,
                         check=True, timeout=10).stdout
            require(len(out) == 44 and out.startswith(DER), 'openssl public key')
            self.public = b64(out)
        del seed, der

    def sign(self, raw):
        if self._key is not None:
            return self._key.sign(raw)
        with tempfile.TemporaryDirectory() as d:
            msg = os.path.join(d, 'msg')
            with open(msg, 'wb') as f:
                f.write(raw)
            sig = sp.run(['openssl', 'pkeyutl', '-sign', '-inkey', '/dev/stdin', '-rawin', '-in', msg],
                         input=self._pem, capture_output=True, check=True, timeout=10).stdout
        require(len(sig) == 64, 'openssl signature')
        return sig

    def part(self, obj):
        """`<base64 canonical JSON>.<base64 signature>`: one half of the wire tools/hf_gate.py evidence() splits."""
        raw = encode(obj)
        return b64(raw) + '.' + b64(self.sign(raw))


# ---------------------------------------------------------------- what makes a row positive

PART = r"(?:«[^«»\n\r]+»|(?!\d)[\w\u2080-\u209c\u1d62-\u1d6a\u2c7c][\w'!?\u2080-\u209c\u1d62-\u1d6a\u2c7c]*)"
NAME = re.compile(r"%s(?:\.%s)*" % (PART, PART))


def absolute(n):
    n = n[len('_root_.'):] if n.startswith('_root_.') else n
    require(NAME.fullmatch(n) is not None, 'bad Lean name')
    return n


def guard_spec(lint):
    """The `#oma_guard` arguments tools/check.sh builds from lint (same rules), plus the axiom audit's theorem and
    skip list. The replay recomputes both checks from the replayed environment, not from check.sh's messages."""
    t, th, ty = lint.get('target') or '', lint.get('theorem') or '', lint.get('type')
    require(type(t) is str and type(th) is str and t and th and ty != 'statement', 'no guard')
    target = ('@' + absolute(t[len('type_of% @'):])) if t.startswith('type_of% @') else absolute(t)
    th = absolute(th)
    skip = lint.get('skipAxiomsOf') or []
    require(type(skip) is list and all(type(s) is str for s in skip), 'bad skip list')
    if ty == 'reduction':
        require(th.endswith('.main'), 'reduction theorem')
        ns = th[:-len('.main')]
        hyps = lint.get('hypotheses') or []
        require(type(hyps) is list, 'bad hypotheses')
        spec = ['reduction', th, target] + ['%s.H%d' % (ns, i) for i in range(1, len(hyps) + 1)]
    elif skip:
        spec = ['value', th, target, absolute(skip[0])]
    elif th.endswith('.disproof'):
        spec = ['disproof', th, target]
    else:
        spec = ['proof', th, target]
    return spec, th, [absolute(s) for s in skip]


REPLAY_KEYS = {'schema', 'replayed', 'constants', 'theorem', 'guard', 'axioms', 'imports', 'search_path'}


def judge(path, lint, verdict, replay, olean, old=None):
    """(positive, why). Positive needs all three: lint, check.sh, and the witness's own replay; and a kind the replay
    can vouch for (NATIVE_ONLY, and no shorter-proof replacement: `old` set)."""
    kinds = ('proof', 'step') if path.startswith('proofs/') else ('reduction',)
    if type(lint) is not dict or lint.get('ok') is not True or lint.get('errors') != [] or lint.get('file') != path:
        return False, 'lint'
    if lint.get('type') not in kinds or {'verdict', 'checker', 'reason', 'log'} & set(lint):
        return False, 'lint fields'
    try:
        spec, theorem, _ = guard_spec(lint)
    except WitnessError:
        return False, 'guard spec'
    if spec[0] in NATIVE_ONLY:
        return False, 'native only: ' + spec[0]
    if old is not None:
        return False, 'native only: replacement'
    if type(lint.get('imports')) is not str:
        return False, 'lint imports'
    if type(verdict) is not dict or verdict.get('verdict') != 'accepted':
        return False, 'check.sh did not accept'
    if not str(verdict.get('reason', '')).startswith('kernel accepted'):
        return False, 'check.sh reason'
    if any(verdict.get(k) != v for k, v in lint.items()):
        return False, 'check.sh used another lint'
    if not olean:
        return False, 'no olean'
    if type(replay) is not dict or set(replay) != REPLAY_KEYS:
        return False, 'no replay'
    if replay['schema'] != REPLAY_SCHEMA or replay['replayed'] is not True:
        return False, 'replay'
    if type(replay['constants']) is not int or replay['constants'] < 1:
        return False, 'replay constants'
    if replay['theorem'] != theorem or replay['guard'] != 'ok':
        return False, 'replay guard'
    axioms = replay['axioms']
    if type(axioms) is not list or not all(type(a) is str for a in axioms) or set(axioms) - ALLOWED_AXIOMS:
        return False, 'replay axioms'
    imports = replay['imports']
    if type(imports) is not list or not imports or not all(type(m) is str and allowed_import(m, lint['imports'])
                                                           for m in imports):
        return False, 'replay imports'
    # the statement module recorded for the row (lint's `imports`) must be one the replay actually imported
    if lint['imports'] not in imports:
        return False, 'replay did not import the lint statement'
    return True, ''


def replay_rejects(replay):
    """A negative control must be refused by the replay itself, not only by check.sh: it replayed, and its guard
    or its axioms fail."""
    if type(replay) is not dict or set(replay) != REPLAY_KEYS or replay.get('replayed') is not True:
        return False
    axioms = replay['axioms']
    if type(axioms) is not list or not all(type(a) is str for a in axioms):
        return False
    return replay['guard'] != 'ok' or bool(set(axioms) - ALLOWED_AXIOMS)


def kill_uid(uid):
    for _ in range(5):
        found = False
        for p in os.listdir('/proc'):
            if not p.isdigit():
                continue
            try:
                if os.stat('/proc/' + p).st_uid == uid:
                    found = True
                    os.kill(int(p), signal.SIGKILL)
            except (FileNotFoundError, ProcessLookupError):
                pass
        if not found:
            return
        time.sleep(0.05)


REPLAY_CONFIG = {'python', 'toolchain', 'search_path', 'timeout', 'nproc'}  # nothing else: no argv, env, cwd, sandbox
REPLAY_PATH = '/usr/bin:/bin'


def replay_command(lean, replay_lean, olean, imports, spec, theorem, skip):
    """The replay, without lake: the toolchain's own `lean` runs hf_replay.lean. Nothing is read from the working
    directory (no lakefile.lean, lake-manifest.json or .lake config); modules come only from LEAN_PATH and the
    toolchain's lib/lean (replay_env)."""
    return [lean, '--run', replay_lean, olean, imports, *spec, '--', theorem, *skip]


def replay_env(toolchain, roots, home):
    """The whole environment of the replay: the checked search path, the toolchain as sysroot, nothing inherited."""
    return {'LEAN_PATH': os.pathsep.join(roots), 'LEAN_SYSROOT': toolchain, 'HOME': home, 'TMPDIR': home,
            'PATH': REPLAY_PATH, 'LANG': 'C.UTF-8'}


def bounded_run(argv, env, cwd, timeout, keep):
    """Run the replay with stdin closed and stderr discarded; keep only the last `keep` bytes of its stdout (a hostile
    olean cannot make the witness buffer without bound). Returns (exit code or None on timeout, tail of stdout)."""
    import threading
    p = sp.Popen(argv, env=env, cwd=cwd, stdin=sp.DEVNULL, stdout=sp.PIPE, stderr=sp.DEVNULL, close_fds=True)
    tail = bytearray()

    def pump():
        for chunk in iter(lambda: p.stdout.read(1 << 16), b''):
            tail.extend(chunk)
            if len(tail) > keep:
                del tail[:len(tail) - keep]

    t = threading.Thread(target=pump, daemon=True)
    t.start()
    try:
        rc = p.wait(timeout=timeout)
    except sp.TimeoutExpired:
        p.kill()
        p.wait()
        rc = None
    t.join(5)
    p.stdout.close()
    return rc, bytes(tail)


class Witness:
    def __init__(self, signer, campaign_raw, context, runtime_spec, replay, clock=time.time):
        self.signer, self.clock, self.replay_cfg = signer, clock, replay
        cfg = decode(campaign_raw)
        require(type(cfg) is dict and encode(cfg) == campaign_raw, 'campaign not canonical')
        self.cfg, self.campaign_sha = cfg, sha(campaign_raw)
        require(cfg.get('witness') == signer.public, 'the campaign names another witness key')
        require(cfg.get('reviewer') != signer.public, 'witness key reused as reviewer')
        for k in ('challenge', 'request', 'context', 'runtime'):
            hx(cfg.get(k))
        require(sha(encode(context)) == cfg['context'], 'job context differs from the campaign')
        # both control files are pinned through the campaign's context hash: {name: [blob id, sha256]}
        pins = context.get('controls') if type(context) is dict else None
        require(type(pins) is dict and set(pins) == set(CONTROL), 'context does not pin the controls')
        for v in pins.values():
            require(type(v) is list and len(v) == 2, 'bad control pin')
            hx(v[0], 40), hx(v[1])
        self.control_pins = pins
        # DESIGN.md H3 / §8 item 4: the sha256 of every statement olean a case may import (lint's `imports`: a merged
        # statement prebuilt from main, a FormalConjectures problem module, Mathlib), built once by the trusted
        # campaign builder on GitHub (tools/hf/campaign.py) and pinned through the context hash. A statement olean
        # with no pin, or another hash, never makes a positive row (`statement pin`).
        oleans = context.get('oleans')
        require(type(oleans) is dict and len(oleans) <= 256, 'context does not pin the statement oleans')
        for module, digest in oleans.items():
            require(type(module) is str and NAME.fullmatch(module) is not None, 'bad pinned module')
            hx(digest)
        self.olean_pins = dict(oleans)
        # DESIGN.md H6: the replay is always sandboxed, and its whole command line is built here, not configured
        require(type(replay) is dict and set(replay) <= REPLAY_CONFIG and {'python', 'toolchain', 'search_path'}
                <= set(replay), 'replay config: only python, toolchain, search_path, timeout, nproc')
        roots = replay['search_path']
        require(type(roots) is list and roots and all(type(r) is str for r in roots), 'replay search path')
        require(type(replay.get('timeout', 900)) is int and 0 < replay.get('timeout', 900) <= 3600, 'replay timeout')
        require(type(replay.get('nproc', 64)) is int and 0 < replay.get('nproc', 64) <= 4096, 'replay nproc')
        self.expiry = context.get('expiry', EXPIRY)
        require(type(self.expiry) is int and EXPIRY_MIN <= self.expiry <= EXPIRY_MAX, 'context expiry')
        require(type(runtime_spec) is dict and type(runtime_spec.get('files')) is dict, 'bad runtime spec')
        measured = runtime_spec['files']
        require({'python3', 'lean', 'lts_sandbox.py', 'hf_replay.lean'} <= set(measured),
                'the runtime must measure python3, lean, lts_sandbox.py and hf_replay.lean')
        self.runtime_spec = runtime_spec
        self.measurements = [measure(runtime_spec)]
        require(self.measurements[0] == cfg['runtime'], 'runtime differs from the campaign')
        self.roots = [trusted_dir(r) for r in roots]
        self._check_executables()
        self.stage = tempfile.mkdtemp(prefix='witness-')
        os.chmod(self.stage, 0o711)  # replay uids may read a copy by its name, never list or change it
        # merged statements (H3) are prebuilt before the witness starts: measured now, before any contributor code
        self.prebuilt, self.statements = {}, {}
        for case in cfg['cases'].values():
            for path, _, _ in case['files'][1:]:
                module = merged_module(path)
                self.prebuilt[path] = self._statement(module) if module else None
        self.started = int(clock())
        require(cfg['opens'] <= self.started < cfg['closes'], 'outside the campaign window')
        self.rows, self.records, self.controls = {}, {}, {}
        self._uid = iter(WITNESS_UIDS)

    def _check_executables(self):
        """Every file the replay executes or loads as code, and the toolchain directory, are root-owned and
        read-only to every sandbox uid (with their ancestors), and are the files the runtime measured."""
        files = self.runtime_spec['files']
        self.toolchain = trusted_dir(self.replay_cfg['toolchain'])
        self.python = trusted_file(self.replay_cfg['python'])
        require(trusted_file(files['python3']) == self.python, 'replay python is not the measured python3')
        self.sandbox = trusted_file(files['lts_sandbox.py'])
        self.replay_lean = trusted_file(files['hf_replay.lean'])
        self.lean = trusted_file(files['lean'])
        require(self.lean == os.path.join(self.toolchain, 'bin', 'lean'), 'measured lean is not the toolchain lean')
        lib = os.path.join(self.toolchain, 'lib', 'lean')
        self.search = [r for r in self.roots if r != lib] + [lib]  # Lean adds the toolchain's itself: once, last
        return [self.toolchain, self.python, self.sandbox, self.replay_lean, self.lean]

    def resolve(self, module):
        """The file Lean would load for `module`: the first search path entry that has it (LEAN_PATH order, then the
        toolchain), as a regular file reached without symlinks."""
        rel = module_file(module)
        for root in self.search:
            p = os.path.join(root, rel)
            try:
                st = os.lstat(p)
            except OSError:
                continue
            return p if stat.S_ISREG(st.st_mode) and os.path.realpath(p) == p else None
        return None

    def _statement(self, module):
        """[module, path, sha256] of the olean the replay imports for `module`, hashed once (then at the end)."""
        if module not in self.statements:
            path = self.resolve(module)
            self.statements[module] = [module, path, safe_sha256(path, LIMITS['olean'], False)] if path else None
        return self.statements[module]

    # the replay: a fixed trusted program over the olean, in its own fresh sandbox uid
    def run_replay(self, olean, lint):
        spec, theorem, skip = guard_spec(lint)
        imports = lint.get('imports')
        require(type(imports) is str and NAME.fullmatch(imports) is not None, 'bad lint imports')
        require(self._check_executables()[1:] == [self.python, self.sandbox, self.replay_lean, self.lean],
                'replay executables moved')
        uid = next(self._uid)
        home = tempfile.mkdtemp(prefix='replay-')
        cwd = tempfile.mkdtemp(prefix='replay-cwd-')  # empty, witness-owned: no lakefile, manifest or .lake
        os.chmod(cwd, 0o755)
        try:
            os.chown(home, uid, uid)
            ro = [cwd, self.stage, os.path.dirname(self.replay_lean), self.toolchain] + self.roots
            argv = [self.python, '-I', self.sandbox, '--uid', str(uid), '--nproc', str(self.replay_cfg.get('nproc', 64)),
                    '--rw', home] + [a for d in ro for a in ('--ro', d)] + ['--']
            argv += replay_command(self.lean, self.replay_lean, olean, imports, spec, theorem, skip)
            rc, stdout = bounded_run(argv, replay_env(self.toolchain, self.roots, home), cwd,
                                     self.replay_cfg.get('timeout', 900), 4 * LIMITS['replay'])
        finally:
            kill_uid(uid)
            sp.run(['rm', '-rf', '--one-file-system', home, cwd], check=False)
        out = stdout.strip().split(b'\n')[-1] if rc == 0 else b''
        if not out or len(out) > LIMITS['replay']:
            return None
        try:
            obj = decode_untrusted(out)
        except WitnessError:
            return None
        if type(obj) is not dict:
            return None
        # every directory the replay could import from must be one checked by trusted_dir()
        paths = obj.get('search_path')
        if type(paths) is not list or not all(type(p) is str and inside(p, self.search) for p in paths):
            return None
        return obj

    def _deps(self, obs, files):
        """H3: the merged statements of files[1:], prebuilt from main before any contributor code ran. Each source
        must be the pinned bytes; each olean must be the very file the replay loads for that statement's module (the
        first one in the checked search path), with the sha256 measured when the witness started.
        Returns [[path, olean sha256 or None], ...] for the record (None: not a prebuilt statement)."""
        deps = obs.get('deps', [])
        require(type(deps) is list and len(deps) == len(files) - 1, 'deps do not match the case files')
        out = []
        for (path, oid, digest), dep in zip(files[1:], deps):
            require(type(dep) is dict and set(dep) == {'source', 'olean'}, 'bad dep')
            src = safe_read(dep['source'], LIMITS['body'], one_link=False)
            require(blob(src) == oid and sha(src) == digest, 'prebuilt source differs from the pinned case: ' + path)
            pre = self.prebuilt.get(path)
            if pre is None:
                out.append([path, None])
                continue
            require(dep['olean'] == pre[1], 'dep olean is not the module the replay imports: ' + path)
            require(safe_sha256(dep['olean'], LIMITS['olean'], False) == pre[2], 'prebuilt olean changed: ' + path)
            out.append([path, pre[2]])
        return out

    def _statement_ok(self, lint, files, deps):
        """The statement the replay imports (lint's `imports`): recorded as [module, sha256], and, as
        tools/hf_gate.py import_matches() requires, either Mathlib / FormalConjectures.* with no prerequisite, or the
        one prebuilt OMAStatements module of the case's single statement file."""
        module = lint.get('imports') if type(lint) is dict else None
        try:
            got = self._statement(module) if type(module) is str else None
        except WitnessError:
            got = None
        record = [got[0], got[2]] if got else None
        if got is None:
            return record, 'statement olean'
        # the trusted builder's hash (H3): the olean the replay imports must be the one built from main on GitHub
        pinned = 'statement pin' if self.olean_pins.get(module) != got[2] else ''
        if module == 'Mathlib' or module.startswith('FormalConjectures.'):
            return record, pinned if not deps else 'statement deps'
        # a merged reduction (a step's target) or several prerequisites: native only, as hf_gate.import_matches()
        try:
            single = len(files) == 2 and statement_module(files[1][0]) == module
        except WitnessError:
            single = False
        if single and deps == [[files[1][0], got[2]]]:
            return record, pinned
        return record, 'statement deps'

    def _observe(self, path, obs, case=None, force_replay=False):
        require(type(obs) is dict and set(obs) - {'deps'} == {'body', 'lint', 'verdict', 'olean'}, 'bad observation')
        body = safe_read(obs['body'], LIMITS['body'], one_link=False)  # hash-pinned below; may be hardlinked
        if case is not None:
            _, oid, digest = case['files'][0]
            require(blob(body) == oid and sha(body) == digest, 'staged bytes differ from the pinned case')
        files = case['files'] if case is not None else [None]
        deps = self._deps(obs, files)
        try:
            return self._judge_case(path, obs, case, files, deps, body, force_replay)
        except Exception as e:  # anything else about one case is that case's review row, never a campaign abort
            return False, 'witness error: %s' % type(e).__name__, body, None, None, None, None, deps, None

    def _judge_case(self, path, obs, case, files, deps, body, force_replay):
        try:  # written by the sandbox: anything unreadable is a non-positive row, never a crash of the job
            lint = decode_untrusted(safe_read(obs['lint'], LIMITS['lint']))
        except (WitnessError, OSError):
            lint = None
        try:
            verdict = decode_untrusted(safe_read(obs['verdict'], LIMITS['verdict']))
        except (WitnessError, OSError):
            verdict = None
        if type(lint) is not dict:
            lint = None
        if type(verdict) is not dict:
            verdict = None
        try:
            olean, copy = copy_in(obs['olean'], LIMITS['olean'], self.stage)
        except (WitnessError, OSError):
            olean, copy = None, None
        replay = None
        try:
            accepted = verdict is not None and verdict.get('verdict') == 'accepted'
            if olean and lint is not None and (accepted or force_replay):
                try:
                    replay = self.run_replay(copy, lint)
                except WitnessError:
                    replay = None
                # the witness's own copy must not change while (or after) it was replayed
                try:
                    if safe_sha256(copy, LIMITS['olean']) != olean:
                        replay = None
                except (WitnessError, OSError):
                    replay = None
        finally:
            if copy:
                os.unlink(copy)
        positive, why = judge(path, lint, verdict, replay, olean, case['old'] if case is not None else None)
        statement, bad = self._statement_ok(lint, files, deps) if case is not None else (None, '')
        if positive and bad:
            positive, why = False, bad
        return positive, why, body, lint, verdict, replay, olean, deps, statement

    def control(self, name, obs):
        """Both controls are the pinned files. The positive one must be positive. The negative one must be refused
        by check.sh AND by the witness's own replay of its olean (replayed, guard or axioms failing), so every job
        shows that the replay itself rejects, not only check.sh."""
        require(name in CONTROL and name not in self.controls and not self.rows, 'bad control order')
        path = POSITIVE
        want = name == POSITIVE
        positive, why, body, lint, verdict, replay, olean, _, _ = self._observe(path, obs, force_replay=not want)
        oid, digest = self.control_pins[name]
        require(blob(body) == oid and sha(body) == digest, 'control %s is not the pinned file' % name)
        require(positive == want, 'control %s gave %s (%s)' % (name, positive, why))
        if not want:
            require(verdict is not None and verdict.get('verdict') not in (None, 'accepted'),
                    'negative control not rejected by check.sh')
            require(olean is not None and replay_rejects(replay), 'negative control not rejected by the replay')
        self.controls[name] = sha(body)
        return positive

    def observe(self, pr, obs):
        require(len(self.controls) == 2, 'controls first')
        cases = self.cfg['cases']
        require(type(pr) is str and pr in cases and pr not in self.rows, 'unknown or repeated case')
        case = cases[pr]
        path = case['files'][0][0]
        positive, why, body, lint, verdict, replay, olean, deps, statement = self._observe(path, obs, case)
        lint_hash = sha(encode(lint)) if lint is not None else '0' * 64
        try:
            kind = guard_spec(lint)[0][0] if lint is not None else None
        except WitnessError:
            kind = None
        verdict = verdict or {}
        record = dict(schema=RESULT_SCHEMA, campaign=self.campaign_sha, pr=int(pr), path=path,
                      blob=case['files'][0][1], sha256=case['files'][0][2], item=sha(encode(case)), lint=lint_hash,
                      verdict=str(verdict.get('verdict'))[:64], reason=str(verdict.get('reason'))[:300],
                      olean=olean, replay=replay, observed='positive' if positive else 'review', why=why,
                      runtime=self.cfg['runtime'], checker=self.cfg['files']['tools/check.sh'], kind=kind, deps=deps,
                      statement=statement)
        self.records[pr] = record
        self.rows[pr] = dict(pr=int(pr), observed=record['observed'], lint=lint_hash, item=record['item'],
                             result=sha(encode(record)))
        return positive

    def finish(self):
        require(set(self.controls) == set(CONTROL), 'controls missing')
        for pr, case in self.cfg['cases'].items():
            if pr not in self.rows:  # never checked (deadline, fault): present, never positive
                record = dict(schema=RESULT_SCHEMA, campaign=self.campaign_sha, pr=int(pr), path=case['files'][0][0],
                              item=sha(encode(case)), observed='missing')
                self.records[pr] = record
                self.rows[pr] = dict(pr=int(pr), observed='review', lint='0' * 64, item=record['item'],
                                     result=sha(encode(record)))
        self.measurements.append(measure(self.runtime_spec))
        require(self.measurements == [self.cfg['runtime']] * 2, 'runtime moved during the job')
        require([trusted_dir(r) for r in self.replay_cfg['search_path']] == self.roots, 'search path moved')
        before = [self.python, self.sandbox, self.replay_lean, self.lean]
        require(self._check_executables()[1:] == before, 'replay executables moved')
        for module, got in self.statements.items():  # every statement olean a row was judged with is unchanged
            require(got is None or (self.resolve(module) == got[1]
                                    and safe_sha256(got[1], LIMITS['olean'], False) == got[2]), 'statement olean moved')
        os.rmdir(self.stage)
        finished = int(self.clock())
        require(self.started <= finished < self.cfg['closes'], 'finished outside the campaign window')
        doc = dict(schema=OBS_SCHEMA, request=self.cfg['request'], challenge=self.cfg['challenge'],
                   started=self.started, finished=finished, expires=finished + self.expiry, reusable=False,
                   report=dict(context=self.cfg['context'], measurements=self.measurements, controls=CONTROL,
                               rows=[self.rows[p] for p in sorted(self.rows, key=int)]))
        records = [self.records[p] for p in sorted(self.records, key=int)]
        return self.signer.part(doc), records


# ---------------------------------------------------------------- process boundary

def serve(argv, stdin=None, stdout=None):
    import argparse
    ap = argparse.ArgumentParser(prog='hf_witness.py serve')
    for name in ('campaign', 'context', 'runtime', 'replay'):
        ap.add_argument('--' + name, required=True)
    args = ap.parse_args(argv)
    stdin = stdin or sys.stdin.buffer
    stdout = stdout or sys.stdout
    harden()
    key_line = stdin.readline()
    signer = Signer(key_line.decode('ascii'))
    del key_line
    with open(args.campaign, 'rb') as f:
        campaign = f.read()
    w = Witness(signer, campaign, decode(open(args.context, 'rb').read()), decode(open(args.runtime, 'rb').read()),
                decode(open(args.replay, 'rb').read()))
    for line in stdin:
        req = decode(line)
        op = req.get('op')
        if op == 'control':
            ans = dict(ok=True, positive=w.control(req['name'], req['obs']))
        elif op == 'observe':
            ans = dict(ok=True, positive=w.observe(req['pr'], req['obs']))
        elif op == 'finish':
            wire, records = w.finish()
            stdout.write(json.dumps(dict(ok=True, wire=wire, records=records)) + '\n')
            stdout.flush()
            return 0
        else:
            raise WitnessError('unknown op')
        stdout.write(json.dumps(ans) + '\n')
        stdout.flush()
    raise WitnessError('no finish')


class WitnessClient:
    """For the harness: start the witness, hand it the key once over the pipe, then talk JSON lines."""

    def __init__(self, argv, key_b64):
        self.p = sp.Popen(argv, stdin=sp.PIPE, stdout=sp.PIPE, env={'PATH': '/usr/local/bin:/usr/bin:/bin'},
                          close_fds=True)
        self.p.stdin.write(key_b64.encode('ascii') + b'\n')
        self.p.stdin.flush()

    def call(self, **req):
        self.p.stdin.write(encode(req) + b'\n')
        self.p.stdin.flush()
        line = self.p.stdout.readline()
        if not line:
            raise WitnessError('witness exited (%s)' % self.p.wait())
        return json.loads(line)

    def close(self):
        try:
            self.p.stdin.close()
        finally:
            self.p.wait(timeout=30)
            self.p.stdout.close()


if __name__ == '__main__':
    if sys.argv[1:2] != ['serve']:
        sys.exit('usage: hf_witness.py serve --campaign C --context X --runtime R --replay P')
    try:
        sys.exit(serve(sys.argv[2:]))
    except Exception as e:  # fail closed: no wire on any error
        sys.stderr.write('hf_witness: refusing to sign: %s: %s\n' % (type(e).__name__, str(e)[:300]))
        sys.exit(3)
