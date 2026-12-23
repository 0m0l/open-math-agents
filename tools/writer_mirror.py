"""Opt-in, content-verified publisher inputs. Mirror inputs fail closed.

The mirror is a bundle distribution, never a Git remote. Publication refs live
under refs/oma-publisher/; bundle imports cannot rewind a successful local push.
Live publication tips can fall back to authenticated GitHub REST reads.
"""
import hashlib
import fcntl
from contextlib import contextmanager
import json
import math
import os
from pathlib import Path
import re
import random
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory, NamedTemporaryFile
import time
from datetime import datetime
from urllib.parse import urljoin, urlparse
import urllib.request
import urllib.error

OID = re.compile(r'[0-9a-f]{40}')
DIGEST = re.compile(r'[0-9a-f]{64}')
PREFIX = 'refs/oma-publisher/'
REFS = ('refs/heads/main', 'refs/heads/merger-writer-receipts', 'refs/heads/merger-writer-owner')
MAX_AGE = 6 * 3600
USER_AGENT = 'oma-publisher/1 (+lefttosolve)'
TURN_BYTES = 150_000_000
TIMEOUT_BASE_BYTES = 40_000_000


def enabled():
    return os.environ.get('OMA_PUBLISHER_MIRROR') == '1'


def turn_timeout(seconds, byte_count=0):
    """Mirror transfer budget, preserving the original seconds per 40 MB.

    A zero (uncapped) turn still gets the default allowance; callers with a
    known larger input can supply its size. Legacy timeouts stay unchanged.
    """
    if not enabled():
        return seconds
    value = os.environ.get('OMA_PUBLISHER_TURN_BYTES', '')
    cap = int(value) if re.fullmatch(r'[0-9]{1,12}', value) else TURN_BYTES
    size = max(TIMEOUT_BASE_BYTES, cap or TURN_BYTES, byte_count)
    return (seconds * size + TIMEOUT_BASE_BYTES - 1) // TIMEOUT_BASE_BYTES


class Hold(RuntimeError):
    """Unavailable or untrusted input; leave every offer undecided."""


class DownloadFailure(Hold):
    """Safe classification for persisted backoff; never retain URLs or headers."""
    def __init__(self, kind):
        super().__init__('input download unavailable')
        self.kind = kind


class GitFailure(subprocess.CalledProcessError):
    """Keep transport diagnostics in memory for classification, never in logs."""
    def __str__(self):
        return 'publisher Git command failed'


def rate_limited(returncode, stdout=None, stderr=None, *, status=None):
    """One opt-in classifier, before parsing or discarding any read attempt.

    Successful content is not a diagnostic unless it is an API/HTML error body.
    HTTP 403 alone is a permission error; require rate-specific evidence.
    """
    if not enabled():
        return False
    def text(value):
        return value.decode('utf-8', 'replace') if isinstance(value, bytes) else str(value or '')
    body, diagnostic = text(stdout), text(stderr)
    if not (returncode or status and status >= 400 or diagnostic
            or re.search(r'"(?:errors|message)"\s*:|^\s*<(?:html\b|!doctype html\b)', body, re.IGNORECASE)):
        return False
    return bool(status == 429 or re.search(
        r'(?:HTTP(?:/\d(?:\.\d)?)?|returned error:)\s*429\b|'
        r'(?:^|>)\s*429\b|x-ratelimit-remaining\s*:\s*0\s*$|'
        r'rate[ _-]+limit|secondary[ _-]+(?:rate[ _-]+)?limit|'
        r'abuse[ _-]+(?:detection|limit)|too many requests|retry[ -]after',
        diagnostic + '\n' + body, re.IGNORECASE | re.MULTILINE))


def check_rate(result):
    if rate_limited(result.returncode, result.stdout, result.stderr):
        raise GitFailure(result.returncode or 1, result.args, result.stdout, result.stderr)


def http_rate_limited(error):
    """Bounded HTTP diagnostics, never retained in an exception or log."""
    if not enabled():
        return False
    try:
        diagnostic = '\n'.join(f'{name}: {value}' for name, value in (error.headers or {}).items())
        diagnostic += '\n' + str(error.reason or '')
        if rate_limited(1, stderr=diagnostic, status=error.code):
            return True
        return rate_limited(1, error.read(65536), diagnostic, status=error.code)
    except (OSError, ValueError):
        return False
    finally:
        error.close()


def git(repo, *args, data=None, timeout=180):
    # Retain diagnostics only in memory for backoff; callers log fixed messages.
    result = subprocess.run(['git', '--no-lazy-fetch', '-c', 'gc.auto=0', '-c', 'maintenance.auto=false',
                             '-C', str(repo), *map(str, args)],
                            input=data, capture_output=True, timeout=timeout)
    if args and args[0] in ('fetch', 'ls-remote'):
        check_rate(result)
    if result.returncode:
        raise GitFailure(result.returncode, result.args, result.stdout, result.stderr)
    return result.stdout.decode().strip()


@contextmanager
def owned_checkout(repo):
    """The lock is inherited by Git children: a killed parent cannot orphan a
    still-running writer and let its successor remove that child's Git locks.
    Every Git lock in this private checkout is recovered under that ownership.
    Advisory flock files are stable inodes and must never be unlinked.
    """
    repo = Path(repo)
    repo.parent.mkdir(parents=True, exist_ok=True)
    with (repo.parent / 'publisher-process.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Hold('private publisher checkout is still owned') from None
        # flock ownership also serializes separate publisher processes. Children
        # launched through Git inherit this fd via the process-wide Popen adapter.
        original = subprocess.Popen
        class OwnedProcess(original):
            def __init__(self, args, *other, **kwargs):
                command = args if isinstance(args, (list, tuple)) else []
                self.owns_git_group = False
                if 'git' in command:
                    kwargs['pass_fds'] = tuple(set(kwargs.get('pass_fds', ())) | {lock.fileno()})
                    kwargs.setdefault('start_new_session', True)
                    self.owns_git_group = kwargs['start_new_session']
                super().__init__(args, *other, **kwargs)

            def kill(self):
                if self.owns_git_group:
                    try:
                        os.killpg(self.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                else:
                    super().kill()
        subprocess.Popen = OwnedProcess
        try:
            for path in checkout_locks(repo):
                path.unlink(missing_ok=True)
            yield
        finally:
            subprocess.Popen = original


def checkout_locks(repo):
    """Git's root, ref, reflog and object metadata locks; never follow symlinks."""
    gitdir = Path(repo) / '.git'
    if gitdir.is_symlink():
        raise Hold('unexpected private checkout directory')
    pending = [(gitdir, False), (gitdir / 'refs', True), (gitdir / 'logs', True),
               (gitdir / 'objects/pack', False), (gitdir / 'objects/info', True)]
    locks, seen = [], 0
    while pending:
        directory, recursive = pending.pop()
        if directory.is_symlink():
            raise Hold('unexpected private checkout directory')
        if not directory.exists():
            continue
        with os.scandir(directory) as entries:
            for entry in entries:
                seen += 1
                if seen > 200000:
                    raise Hold('private checkout metadata exceeds its bound')
                if entry.name.endswith('.lock') and Path(entry.path) != gitdir / 'oma-handoff.lock':
                    if entry.is_symlink() or not entry.is_file(follow_symlinks=False):
                        raise Hold('unexpected private checkout lock')
                    locks.append(Path(entry.path))
                elif recursive and entry.is_symlink():
                    raise Hold('unexpected private checkout directory')
                elif recursive and entry.is_dir(follow_symlinks=False):
                    pending.append((Path(entry.path), True))
    return locks


def inherit_auth(base, repo):
    """Reuse checkout's scoped HTTP headers in memory, refreshed each process.
    No credential is copied into the persistent mirror or printed. Git children
    inherit the environment; the base checkout remains the credential owner.
    """
    origin = git(base, 'config', '--get', 'remote.origin.url')
    if git(repo, 'config', '--get', 'remote.origin.url') != origin:
        raise Hold('publication origin differs from trusted checkout')
    parsed = urlparse(origin)
    if parsed.username or parsed.password:
        raise Hold('publication origin must not embed credentials')
    if parsed.scheme != 'https':
        return
    result = subprocess.run(['git', '-C', str(base), 'config', '--null', '--get-regexp',
                             r'^http\..*\.extraheader$'], capture_output=True, timeout=5)
    if result.returncode not in (0, 1):
        raise Hold('checkout authentication unavailable')
    count = int(os.environ.get('GIT_CONFIG_COUNT', '0'))
    for record in result.stdout.decode().split('\0'):
        if not record:
            continue
        key, value = record.split('\n', 1)
        scope = urlparse(key[len('http.'):-len('.extraheader')])
        if scope.scheme == 'https' and scope.netloc == parsed.netloc:
            os.environ[f'GIT_CONFIG_KEY_{count}'] = key
            os.environ[f'GIT_CONFIG_VALUE_{count}'] = value
            count += 1
    os.environ['GIT_CONFIG_COUNT'] = str(count)
    os.environ['GIT_TERMINAL_PROMPT'] = '0'


def stamp(value):
    try:
        result = float(value) if isinstance(value, (int, float)) else datetime.fromisoformat(
            value.replace('Z', '+00:00')).timestamp()
        if not math.isfinite(result):
            raise ValueError()
        return result
    except (TypeError, ValueError, AttributeError, OverflowError):
        raise Hold('invalid input timestamp') from None


def fresh(value, max_age):
    age = time.time() - stamp(value)
    if not -60 <= age <= max_age:
        raise Hold('stale or future input timestamp')


def source(value):
    if not value:
        raise Hold('input location is not configured')
    parsed = urlparse(value)
    if parsed.scheme == 'https' and parsed.hostname and not parsed.username and not parsed.password:
        return value
    if parsed.scheme == 'file' and parsed.netloc in ('', 'localhost'):
        return value
    if not parsed.scheme:
        return Path(value).resolve().as_uri()
    raise Hold('input location must be HTTPS or local')


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def download(url, target, limit, digest=None, *, seconds=900):
    url = source(url)
    token = os.environ.get('OMA_MIRROR_TOKEN', '')
    # A token belongs only to the configured mirror's HTTPS authority.
    base = urlparse(os.environ.get('OMA_MIRROR_URL', ''))
    auth = token and urlparse(url).scheme == 'https' and urlparse(url).netloc == base.netloc
    request = urllib.request.Request(url, headers={'Authorization': f'Bearer {token}'} if auth else {})
    if enabled():
        request.add_header('User-Agent', USER_AGENT)
    count, sha, started = 0, hashlib.sha256(), time.monotonic()
    try:
        with urllib.request.build_opener(NoRedirect).open(request, timeout=min(30, seconds)) as response, open(target, 'wb') as out:
            read = getattr(response, 'read1', response.read)
            while True:
                chunk = read(1024 * 1024)
                if not chunk:
                    break
                count += len(chunk)
                if count > limit or time.monotonic() - started > seconds:
                    raise Hold('input download exceeded its bound')
                sha.update(chunk)
                out.write(chunk)
            length = response.headers.get('Content-Length')
            if length is not None and int(length) != count:
                raise Hold('incomplete input download')
        if digest is not None and sha.hexdigest() != digest:
            raise Hold('input checksum mismatch')
    except Hold:
        raise
    except Exception as error:
        if enabled():
            code = error.code if isinstance(error, urllib.error.HTTPError) else None
            kind = ('rate' if code and http_rate_limited(error) else 'server' if code and code >= 500 else
                    'error' if code else 'network')
            if isinstance(error, urllib.error.HTTPError):
                error.close()
            raise DownloadFailure(kind) from None
        raise Hold('input download unavailable') from None


def read_json(url):
    # Use the configured publisher directory for all temporary state.
    with NamedTemporaryFile() as tmp:
        download(url, tmp.name, 32_000_000, seconds=15)
        try:
            result = json.loads(Path(tmp.name).read_bytes())
        except (ValueError, OSError):
            raise Hold('invalid input JSON') from None
    if not isinstance(result, dict):
        raise Hold('invalid input document')
    return result


class HeadIndex:
    def __init__(self, document):
        self.document = document
        self.check_fresh()
        if (type(document.get('version')) is not int or document.get('version') != 1
                or type(document.get('complete')) is not bool
                or not OID.fullmatch(str(document.get('main_tip', '')))
                or not isinstance(document.get('prs'), list)):
            raise Hold('invalid head index')
        started = stamp(document.get('list_started_at'))
        observed = stamp(document.get('heads_observed_at'))
        watermark = stamp(document.get('watermark'))
        generated = stamp(document.get('generated_at'))
        if not watermark <= started <= observed <= generated:
            raise Hold('invalid head index observation order')
        self.prs = {}
        for row in document['prs']:
            if (not isinstance(row, dict) or type(row.get('number')) is not int or row['number'] <= 0
                    or row['number'] in self.prs
                    or row.get('state') not in ('ok', 'missing', 'moved', 'nohead', 'unread')):
                raise Hold('invalid head index row')
            if row['state'] == 'ok' and (
                    not OID.fullmatch(str(row.get('head_sha', '')))
                    or not isinstance(row.get('base_ref'), str)
                    or ('files_count' in row and (
                        type(row['files_count']) is not int or row['files_count'] < 0))
                    or not isinstance(row.get('author'), str)):
                raise Hold('invalid head index row')
            if row['state'] == 'ok':
                stamp(row.get('updated_at'))
            self.prs[row['number']] = row

    @classmethod
    def load(cls):
        return cls(read_json(source(os.environ.get('OMA_HEAD_INDEX_URL', ''))))

    def check_fresh(self):
        try:
            age = int(os.environ.get('OMA_HEAD_INDEX_MAX_AGE', '600'))
            if not 1 <= age <= MAX_AGE:
                raise ValueError()
        except ValueError:
            raise Hold('invalid head index maximum age') from None
        fresh(self.document.get('heads_observed_at'), age)
        fresh(self.document.get('generated_at'), age)

    def usable(self, member, main=None):
        self.check_fresh()
        row = self.prs.get(member.pr)
        # main_tip is the distributor's observation, not a publication lease.
        # Live GraphQL and the push lease independently bind the current main.
        return bool(self.document['complete'] and row and row['state'] == 'ok'
                    and row['head_sha'] == member.head and row['base_ref'] == 'main'
                    and stamp(row['updated_at']) <= stamp(self.document['watermark']))

    def eligible(self, members, held, main=None):
        # This is only a planning hint. Missing, moved, stale, or incomplete
        # evidence HOLDS; it never proves that an offer should be returned.
        return [m for m in members if m.pr not in held and self.usable(m, main)]


def advertised_heads(repo, numbers):
    """Bind each SHA to its PR's own ref, independently of heads.json."""
    refs = {f'refs/pull/{int(n)}/head': int(n) for n in numbers if int(n) > 0}
    if not refs:
        return {}
    answer = {}
    for line in git(repo, 'ls-remote', '--refs', 'origin', *sorted(refs), timeout=25).splitlines():
        fields = line.split('\t')
        if len(fields) != 2 or fields[1] not in refs or not OID.fullmatch(fields[0]):
            raise Hold('invalid PR advertisement')
        oid, ref = fields
        if refs[ref] in answer:
            raise Hold('duplicate PR advertisement')
        answer[refs[ref]] = oid
    return answer


def publication_refs(repo):
    """Retry non-rate Git failures, then REST; throttling returns to the persisted backoff."""
    error = None
    for attempt in range(3):
        try:
            return git(repo, 'ls-remote', '--refs', 'origin', *REFS, timeout=8)
        except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as failure:
            error = failure
            if rate_limited(getattr(failure, 'returncode', 1), failure.stdout, failure.stderr):
                raise
            diagnostic = failure.stderr or b''
            if isinstance(diagnostic, bytes):
                diagnostic = diagnostic.decode('utf-8', 'replace')
            if not enabled() and re.search(r'(?:returned error:|HTTP)\s*(?:429|403)\b|too many requests|rate limit|abuse detection',
                         diagnostic, re.IGNORECASE):
                raise
            if attempt < 2:
                time.sleep(random.uniform(.5, 1.5) * (attempt + 1))
    try:
        origin = git(repo, 'config', '--get', 'remote.origin.url')
        match = re.fullmatch(r'https://github\.com/([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+?)(?:\.git)?/?', origin)
        if not match:
            raise Hold('REST repository unavailable')
        lines = []
        for ref in REFS:
            headers = ['-H', 'User-Agent: ' + USER_AGENT] if enabled() else []
            result = subprocess.run(['gh', 'api', '--method', 'GET', *headers,
                                     f'repos/{match[1]}/git/ref/{ref.removeprefix("refs/")}'],
                                    capture_output=True, timeout=8)
            if rate_limited(result.returncode, result.stdout, result.stderr):
                raise DownloadFailure('rate')
            if result.returncode:
                # Only an explicit 404 may stand for an absent optional ref.
                if ref != REFS[0] and b'HTTP 404' in result.stderr:
                    continue
                raise Hold('REST publication refs unavailable')
            body = json.loads(result.stdout)
            oid = body.get('object', {}).get('sha')
            if (body.get('ref') != ref or body.get('object', {}).get('type') != 'commit'
                    or not OID.fullmatch(str(oid))):
                raise Hold('invalid REST publication ref')
            lines.append(f'{oid}\t{ref}')
        return '\n'.join(lines)
    except DownloadFailure:
        raise  # Do not replace REST throttling with the earlier non-rate Git failure.
    except (OSError, ValueError, TypeError, AttributeError, Hold, subprocess.SubprocessError) as failure:
        if rate_limited(getattr(failure, 'returncode', 1), getattr(failure, 'stdout', None),
                        getattr(failure, 'stderr', None)):
            raise DownloadFailure('rate') from None
        raise error from None  # Keep the original classification, never provider diagnostics.


class Mirror:
    def __init__(self, repo):
        self.repo = Path(repo)
        self.manifest = None
        self.verified = {}
        self.main_fetch_used = False

    def begin_attempt(self):
        self.main_fetch_used = False

    def check_storage(self):
        from writer_handoff import check_repo_capacity
        check_repo_capacity(self.repo)

    def check_fresh(self):
        if self.manifest is None:
            raise Hold('mirror has not been read')
        fresh(self.manifest.get('fetched_at'), MAX_AGE)

    def refresh(self, origin=None):
        self.check_storage()
        self.manifest = None  # A failed refresh cannot authorize preparation from an old snapshot.
        base_url = source(os.environ.get('OMA_MIRROR_URL', '')).rstrip('/') + '/'
        manifest = read_json(urljoin(base_url, 'manifest.json'))
        fresh(manifest.get('fetched_at'), MAX_AGE)
        base, chain = manifest.get('base'), manifest.get('chain')
        if not isinstance(base, dict) or not isinstance(chain, list) or len(chain) > 127:
            raise Hold('invalid bundle manifest')
        tip = base.get('tip')
        if not OID.fullmatch(str(tip)):
            raise Hold('invalid mirror base tip')
        for entry in chain:
            if not isinstance(entry, dict) or entry.get('from') != tip or not OID.fullmatch(str(entry.get('to'))):
                raise Hold('discontinuous mirror chain')
            tip = entry['to']
        entries = [base, *chain]
        for entry in entries:
            if not DIGEST.fullmatch(str(entry.get('sha256'))) or not isinstance(entry.get('url'), str):
                raise Hold('invalid bundle descriptor')
            if urlparse(base_url).scheme == 'https' and urlparse(urljoin(base_url, entry['url'])).scheme != 'https':
                raise Hold('HTTPS bundle source cannot use local artifacts')
        self.repo.parent.mkdir(parents=True, exist_ok=True)
        cache = self.repo.parent / 'mirror-bundles'
        cache.mkdir(exist_ok=True)
        active = {entry['sha256'] + '.bundle' for entry in entries}
        for old in cache.iterdir():
            if old.is_file() and old.name not in active:
                old.unlink()
                self.verified.pop(old, None)
        if sum(p.stat().st_size for p in cache.iterdir() if p.is_file()) > 20_000_000_000:
            raise Hold('bundle cache capacity reached')
        for marker in (self.repo / '.git').glob('oma-bundle-*'):
            if marker.name.removeprefix('oma-bundle-') + '.bundle' not in active:
                marker.unlink()
        paths = []
        for entry in entries:
            path = cache / (entry['sha256'] + '.bundle')
            if not path.exists():
                with NamedTemporaryFile(dir=cache, delete=False) as tmp:
                    temporary = Path(tmp.name)
                try:
                    used = sum(p.stat().st_size for p in cache.iterdir() if p.is_file())
                    download(urljoin(base_url, entry['url']), temporary,
                             max(0, 20_000_000_000 - used), entry['sha256'])
                    os.replace(temporary, path)
                finally:
                    temporary.unlink(missing_ok=True)
            # Verify cached files too; no corrupt local cache can seed a repo.
            stat = path.stat()
            fingerprint = (stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
            if self.verified.get(path) != fingerprint:
                with path.open('rb') as handle:
                    digest = hashlib.file_digest(handle, 'sha256').hexdigest()
                if digest != entry['sha256']:
                    path.unlink(missing_ok=True)
                    raise Hold('cached bundle checksum mismatch')
                advertised = git(cache, 'bundle', 'list-heads', path).splitlines()
                advertised_tip = entry.get('to', entry.get('tip'))
                if not any(line.split()[0] == advertised_tip for line in advertised):
                    raise Hold('bundle does not advertise its manifest tip')
                self.verified[path] = fingerprint
            paths.append(path)
        if not (self.repo / '.git').exists():
            if origin is None:
                raise Hold('publication origin not configured')
            parsed = urlparse(origin)
            if parsed.username or parsed.password:
                raise Hold('publication origin must not embed credentials')
            with TemporaryDirectory(dir=self.repo.parent) as tmp:
                stage = Path(tmp) / 'repo'
                git(self.repo.parent, 'clone', '--quiet', '--no-checkout', paths[0], stage, timeout=900)
                git(stage, 'remote', 'set-url', 'origin', origin)
                for entry, path in zip(entries, paths):
                    git(stage, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', path,
                        '+refs/heads/*:refs/oma-bundle/*', timeout=900)
                    (stage / '.git' / ('oma-bundle-' + entry['sha256'])).touch()
                git(stage, 'cat-file', '-e', tip + '^{commit}')
                git(stage, 'sparse-checkout', 'set', '--no-cone', '/*', '!/proofs/')
                git(stage, 'switch', '--quiet', '--detach', tip)
                os.replace(stage, self.repo)
        # Import into an isolated namespace, never overwrite our publication refs.
        for entry, path in zip(entries, paths):
            marker = self.repo / '.git' / ('oma-bundle-' + entry['sha256'])
            if not marker.exists():
                git(self.repo, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', path,
                    '+refs/heads/*:refs/oma-bundle/*', timeout=900)
                marker.touch()
        git(self.repo, 'cat-file', '-e', tip + '^{commit}')
        if enabled():
            try:
                git(self.repo, 'rev-parse', '--verify', 'HEAD')
            except GitFailure:
                # Control-off recovery can initialize only Git + origin while
                # bundles are unavailable. Finish that checkout on re-enable.
                git(self.repo, 'sparse-checkout', 'set', '--no-cone', '/*', '!/proofs/')
                git(self.repo, 'switch', '--quiet', '--detach', tip)
        if git(self.repo, 'rev-parse', '--is-shallow-repository') != 'false':
            # R1 could import shallow PR boundaries. Clear them only when the
            # imported bundle actually supplies every reachable object/parent.
            # A failed verification leaves the boundary file untouched.
            git(self.repo, '--shallow-file', '', 'rev-list', '--objects', '--quiet', '--all',
                '--missing=error', timeout=120)
            (self.repo / '.git' / 'shallow').unlink(missing_ok=True)
        self.manifest = manifest
        self.check_storage()

    def tips(self):
        values = dict.fromkeys(REFS)
        for line in git(self.repo, 'for-each-ref', '--format=%(objectname) %(refname)', PREFIX).splitlines():
            oid, ref = line.split()
            original = 'refs/heads/' + ref.removeprefix(PREFIX)
            if original in values:
                values[original] = oid
        return values

    def remember(self, tips):
        updates = ''.join((f'update {PREFIX}{ref.rsplit("/", 1)[1]} {oid}\n' if oid else
                           f'delete {PREFIX}{ref.rsplit("/", 1)[1]}\n') for ref, oid in tips.items())
        git(self.repo, 'update-ref', '--stdin', data=('start\n' + updates + 'prepare\ncommit\n').encode())

    def sync(self, expected, read_all=False, *, fetch=True):
        """One advertisement; at most one main repair in this push attempt.
        Recovery/waiting callers pass fetch=False and only observe refs.
        """
        refs = REFS
        observed = dict.fromkeys(refs)
        raw = (publication_refs(self.repo) if enabled() else
               git(self.repo, 'ls-remote', '--refs', 'origin', *refs, timeout=25))
        for line in raw.splitlines():
            oid, ref = line.split('\t')
            if ref not in observed or observed[ref] or not OID.fullmatch(oid):
                raise Hold('invalid publication refs')
            observed[ref] = oid
        if not observed[REFS[0]]:
            raise Hold('main is missing')
        # Save live evidence before caching refs or returning to any settlement
        # path, even during soak or when the observed objects are not local yet.
        if enabled():
            from writer_finalize import record_push
            record_push(self.repo, observed[REFS[0]])
        missing = [oid for oid in observed.values() if oid and not present(self.repo, [oid])]
        if missing:
            if not fetch:
                return observed
            if observed[REFS[0]] == expected.get(REFS[0]):
                raise Hold('publication objects missing without a foreign main write')
            if self.main_fetch_used:
                raise Hold('main repair already used in this push attempt')
            self.main_fetch_used = True
            git(self.repo, 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head', 'origin', *missing, timeout=120)
            self.check_storage()
        self.remember(observed)
        return observed


def present(repo, oids):
    if not oids:
        return True
    records = git(repo, 'cat-file', '--batch-check=%(objectname) %(objecttype)',
                  data=('\n'.join(oids) + '\n').encode()).splitlines()
    return len(records) == len(oids) and all(not r.endswith(' missing') for r in records)


def offer_pack(repo, lane, head, request_file):
    if not enabled() or lane not in ('batch', 'site'):
        return
    from writer_handoff import offer_pack as offer
    return offer(repo, lane, head, request_file)


def hydrate_packs(repo, rows):
    if not enabled():
        return
    from writer_handoff import hydrate_packs as hydrate
    return hydrate(repo, rows)


if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    try:
        offer_pack(*sys.argv[1:])
    except Exception:
        print('publisher mirror: object handoff unavailable', file=sys.stderr)
        sys.exit(1)
