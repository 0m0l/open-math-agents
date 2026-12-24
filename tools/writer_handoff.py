"""Bounded lane object handoff for the opt-in publisher mirror.

The producer and reader use the same pack admission rules. Capacity exhaustion
holds new work; cleanup never guesses whether an offered digest is still live.
"""
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import signal
import shutil
import struct
import subprocess
from tempfile import NamedTemporaryFile, TemporaryDirectory
import time
from urllib.parse import urlparse, unquote

from writer_mirror import Hold, download, enabled, source, turn_timeout

OID = re.compile(r'[0-9a-f]{40}')
DIGEST = re.compile(r'[0-9a-f]{64}')
MAX_PACK_BYTES = 500_000_000
MAX_PACK_OBJECTS = 100_000
MAX_EXPANDED_BYTES = 2_000_000_000
MAX_SPOOL_BYTES = 4_000_000_000
MAX_SPOOL_FILES = 4096
MAX_REPO_BYTES = 40_000_000_000
MAX_REPO_FILES = 200_000
MAX_REPO_PACKS = 2048
SPOOL_GRACE = 3600
# Review's real-repo index-pack measurement: 160s on 18 cores, 370-405s
# projected on four cores. Allow >2x that budget for an occasional large merge;
# pack-objects writes its own index, avoiding that second inflation pass.
COMPACT_SECONDS = 900
COMPACT_RETRY_SECONDS = 3600
GIT_TEMP_GRACE = 3600


class ObjectTimeout(Hold):
    pass


@contextmanager
def locked(path):
    with open(path, 'a+b') as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise Hold('lane object storage is busy') from None
        yield


def _command(repo, *args):
    return ['git', '--no-lazy-fetch', '-c', 'core.bigFileThreshold=16m', '-c', 'gc.auto=0',
            '-c', 'maintenance.auto=false', '-C', str(repo), *map(str, args)]


def _stream(repo, args, consume, *, stdin=None, timeout=180):
    """Drain bounded chunks without retaining stdout/stderr or remote diagnostics."""
    env = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_TERMINAL_PROMPT='0')
    process = subprocess.Popen(_command(repo, *args), stdin=stdin or subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                               env=env, start_new_session=True)
    deadline = time.monotonic() + timeout
    try:
        with selectors.DefaultSelector() as selector:
            selector.register(process.stdout, selectors.EVENT_READ)
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    raise ObjectTimeout('lane object operation timed out')
                if not selector.select(min(remaining, 1)):
                    continue
                chunk = os.read(process.stdout.fileno(), 65536)
                if not chunk:
                    break
                consume(chunk)
        if process.wait(timeout=max(.01, deadline - time.monotonic())):
            raise Hold('lane objects are not locally available')
    except BaseException:
        if process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except PermissionError:
                process.kill()
        process.wait()
        raise
    finally:
        process.stdout.close()


def _lines(repo, args, consume, *, stdin=None, timeout=180):
    remainder = b''

    def chunk(data):
        nonlocal remainder
        lines = (remainder + data).split(b'\n')
        remainder = lines.pop()
        for line in lines:
            if len(line) > 4096:
                raise Hold('invalid lane object record')
            consume(line.decode('ascii'))
        if len(remainder) > 4096:
            raise Hold('invalid lane object record')

    _stream(repo, args, chunk, stdin=stdin, timeout=timeout)
    if remainder:
        consume(remainder.decode('ascii'))


def _inventory(directory, *, recursive=False, file_limit=MAX_REPO_FILES):
    total = count = packs = 0
    if not directory.exists():
        return total, count, packs
    pending, directories = [directory], 1
    while pending:
        with os.scandir(pending.pop()) as entries:
            for entry in entries:
                if entry.is_symlink():
                    raise Hold('unsafe object storage entry')
                if entry.is_dir(follow_symlinks=False):
                    if recursive:
                        pending.append(Path(entry.path))
                        directories += 1
                        if directories > 512:
                            raise Hold('object storage directory capacity reached')
                    continue
                if not entry.is_file(follow_symlinks=False):
                    continue
                total += entry.stat(follow_symlinks=False).st_size
                count += 1
                packs += entry.name.endswith('.pack')
                if count > file_limit:
                    raise Hold('object storage file capacity reached')
    return total, count, packs


def _clean_orphans(directory, pattern='oma-handoff-*-tmp*'):
    # Only our private temporary names; caller holds the directory handoff lock.
    for path in Path(directory).glob(pattern):
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path)
        else:
            path.unlink()


def _clean_git_temps(objects):
    """Reclaim stale Git scratch files under private checkout ownership."""
    if objects.is_symlink():
        raise Hold('unsafe object storage entry')
    if not objects.exists():
        return
    cutoff = time.time() - GIT_TEMP_GRACE
    with os.scandir(objects) as directories:
        for directory in directories:
            if not directory.is_dir(follow_symlinks=False):
                continue
            if re.fullmatch(r'[0-9a-f]{2}', directory.name):
                prefix = 'tmp_obj_'
            elif directory.name == 'pack':
                prefix = 'tmp_pack_'
            else:
                continue
            with os.scandir(directory.path) as entries:
                for entry in entries:
                    if (entry.name.startswith(prefix) and entry.is_file(follow_symlinks=False)
                            and entry.stat(follow_symlinks=False).st_mtime < cutoff):
                        Path(entry.path).unlink(missing_ok=True)


def check_repo_capacity(repo, extra_bytes=0, extra_files=0, extra_packs=0):
    """No deletion of reachable, pending, or recovery objects on capacity pressure."""
    if enabled():
        _clean_git_temps(Path(repo) / '.git/objects')
    if enabled() and (Path(repo) / '.git/oma-compaction').exists():
        # A killed pack-objects leaves its scratch pack in the object store,
        # even when its output prefix is elsewhere. Ownership excludes Git children.
        _clean_orphans(Path(repo) / '.git/objects/pack', 'tmp_pack_*')
    # Leave bounded room to recover a checkout that crossed the file cap before
    # maintenance ran. Admission still enforces the original cap after packing.
    total, count, packs = _inventory(Path(repo) / '.git' / 'objects', recursive=True,
                                   file_limit=MAX_REPO_FILES * (2 if enabled() else 1))
    if enabled() and ((Path(repo) / '.git/oma-compaction').exists()
                      or (packs > 1 and packs + extra_packs >= min(128, MAX_REPO_PACKS))
                      or count + extra_files >= min(10000, MAX_REPO_FILES // 2)
                      or (total > 0 and total + extra_bytes > MAX_REPO_BYTES)):
        retry = Path(repo) / '.git/oma-compaction-retry'
        if not retry.exists() or time.time() - retry.stat().st_mtime >= COMPACT_RETRY_SECONDS:
            # Persist before starting: even a killed publisher must not retry a
            # costly maintenance job on every publication pass/restart.
            retry.touch()
            try:
                compact_packs(repo)
            except (ObjectTimeout, subprocess.TimeoutExpired):
                pass  # Maintenance is optional; actual capacity limits still apply.
            else:
                retry.unlink(missing_ok=True)
        total, count, packs = _inventory(Path(repo) / '.git' / 'objects', recursive=True)
    if (total + extra_bytes > MAX_REPO_BYTES or count + extra_files > MAX_REPO_FILES
            or packs + extra_packs > MAX_REPO_PACKS):
        raise Hold('publisher object storage capacity reached')


def compact_packs(repo):
    """Preserve ALL objects, including unreferenced pending/recovery objects.

    Called only in the private publisher checkout. No reachability pruning or
    graph traversal: a batch's unchecked historical blobs may be absent locally.
    Pack loose objects and a geometric group of small packs. A large base joins
    only when accumulated smaller packs reach half its size. Completed packing
    and partial installation survive a restart under checkout ownership.
    """
    if not enabled():
        return
    gitdir = Path(repo) / '.git'
    _clean_git_temps(gitdir / 'objects')
    packdir = gitdir / 'objects/pack'
    # Capacity checks can run inside hydrate_packs with a live download here.
    _clean_orphans(gitdir, 'oma-handoff-compact-tmp*')
    deadline = time.monotonic() + COMPACT_SECONDS

    def remaining():
        seconds = deadline - time.monotonic()
        if seconds <= 0:
            raise ObjectTimeout('publisher compaction timed out')
        return seconds

    directory = gitdir / 'oma-compaction'
    if not directory.exists():
        old = sorted(packdir.glob('pack-*.pack'), key=lambda p: p.stat().st_size)
        size = sum(path.stat().st_size for path in old)
        while len(old) > 1 and old[-1].stat().st_size > (size - old[-1].stat().st_size) * 2:
            size -= old.pop().stat().st_size
        if len(old) < 2:
            old = []  # Never rewrite the base just to add a few loose objects.
        with TemporaryDirectory(dir=gitdir, prefix='oma-handoff-compact-tmp') as temporary:
            work = Path(temporary)
            count = 0
            with (work / 'objects').open('wb') as oids:
                def record(oid):
                    nonlocal count
                    count += 1
                    if not OID.fullmatch(oid) or count > 10_000_000:
                        raise Hold('publisher compaction exceeds its object bound')
                    oids.write((oid + '\n').encode())
                for path in (gitdir / 'objects').glob('[0-9a-f][0-9a-f]/*'):
                    oid = path.parent.name + path.name
                    if OID.fullmatch(oid) and not path.is_symlink() and path.is_file():
                        record(oid)
                for path in old:
                    with path.with_suffix('.idx').open('rb') as index:
                        _lines(repo, ['show-index'], lambda line: record(line.split()[1]),
                               stdin=index, timeout=remaining())
                oids.flush()
                os.fsync(oids.fileno())
            if not count:
                return
            (work / 'old.json').write_text(json.dumps([path.name for path in old]))
            with (work / 'old.json').open('rb') as handle:
                os.fsync(handle.fileno())
            os.replace(work, directory)
    old = [packdir / name for name in json.loads((directory / 'old.json').read_text())]
    indexes = list(directory.glob('pack-*.idx'))
    if not indexes:
        # Git may have been killed mid-pack; no final index means no checkpoint.
        for path in directory.glob('tmp_pack_*'):
            path.unlink()
        try:
            with (directory / 'objects').open('rb') as oids:
                _lines(repo, ['-c', 'pack.deltaCacheSize=64m', 'pack-objects',
                              '--threads=1', '--window=10', '--depth=50', '--window-memory=64m',
                              directory / 'pack'], lambda line: None, stdin=oids, timeout=remaining())
        finally:
            _clean_orphans(packdir, 'tmp_pack_*')
        indexes = list(directory.glob('pack-*.idx'))
    if len(indexes) != 1 or not OID.fullmatch(indexes[0].stem.removeprefix('pack-')):
        raise Hold('publisher compaction index unavailable')
    index = indexes[0]
    packed = index.with_suffix('.pack')
    if packed.stat().st_size > MAX_REPO_BYTES:
        raise Hold('publisher compaction exceeds its byte bound')
    pack_id = index.stem.removeprefix('pack-')
    for path in (packed, index):
        with path.open('rb') as handle:
            os.fsync(handle.fileno())
        # Keep the checkpoint until installation, marker rewrites and deletion
        # finish. Hardlinks add no second pack-sized copy and survive a crash.
        temporary = packdir / ('oma-handoff-install-tmp' + path.suffix)
        temporary.unlink(missing_ok=True)
        os.link(path, temporary)
        os.replace(temporary, packdir / path.name)
        temporary.unlink(missing_ok=True)  # rename of two links to one inode is a no-op.
    # Derived indexes must not keep pointing at the retired pack names.
    (packdir / 'multi-pack-index').unlink(missing_ok=True)
    chain = packdir / 'multi-pack-index.d'
    if chain.exists():
        shutil.rmtree(chain)
    directory_fd = os.open(packdir, os.O_RDONLY)
    try:
        os.fsync(directory_fd)
    finally:
        os.close(directory_fd)
    _stream(repo, ['prune-packed'], lambda chunk: None, timeout=remaining())
    covered = {path.stem.removeprefix('pack-') for path in old}
    for marker in gitdir.glob('oma-pack-*'):
        if marker.read_text().strip() in covered:
            previous = marker.stat()
            marker.write_text(pack_id + '\n')
            os.utime(marker, ns=(previous.st_atime_ns, previous.st_mtime_ns))
    for path in old:
        if path.stem != 'pack-' + pack_id:
            for suffix in ('.pack', '.idx', '.rev', '.bitmap', '.mtimes', '.keep', '.promisor'):
                path.with_suffix(suffix).unlink(missing_ok=True)
    shutil.rmtree(directory)


def validate_pack(repo, path):
    """Identical structural, compressed, expanded and object-count limits at both ends."""
    path = Path(path)
    size = path.stat().st_size
    with path.open('rb') as handle:
        header = handle.read(12)
    if len(header) != 12:
        raise Hold('invalid offered pack header')
    magic, version, count = struct.unpack('>4sII', header)
    if (magic != b'PACK' or version not in (2, 3) or not 0 < count <= MAX_PACK_OBJECTS
            or not 32 <= size <= MAX_PACK_BYTES):
        raise Hold('offered pack exceeds admission bounds')
    with TemporaryDirectory(dir=path.parent, prefix='oma-handoff-verify-tmp') as directory:
        index = Path(directory) / 'pack.idx'
        result = bytearray()

        def output(chunk):
            result.extend(chunk)
            if len(result) > 128:
                raise Hold('invalid pack index response')

        _stream(repo, ['index-pack', '-o', index, path], output, timeout=turn_timeout(180, size))
        pack_id = result.decode('ascii').strip()
        if not OID.fullmatch(pack_id):
            raise Hold('invalid pack index response')
        # verify-pack expects matching filenames. Hardlinks avoid a second large copy.
        os.link(path, Path(directory) / 'pack.pack')
        expanded = seen = 0

        def record(line):
            nonlocal expanded, seen
            fields = line.split()
            if fields and OID.fullmatch(fields[0]):
                if len(fields) < 5 or fields[1] not in ('commit', 'tree', 'blob', 'tag'):
                    raise Hold('invalid offered pack object')
                seen += 1
                expanded += int(fields[2])
                if seen > MAX_PACK_OBJECTS or expanded > MAX_EXPANDED_BYTES:
                    raise Hold('offered pack exceeds expanded bounds')

        _lines(repo, ['verify-pack', '-v', index], record, timeout=turn_timeout(180, size))
        if seen != count:
            raise Hold('invalid offered pack object count')
    return pack_id, count


def upload_pack(path, digest):
    """Publish to the configured inbox, then read back before admitting a row.

    R2 uses the standard S3 CLI/credential environment; no credentials or
    provider diagnostics are written or logged. An explicit local inbox is
    supported for shared storage and offline fixtures, never an implicit spool.
    """
    location = source(os.environ.get('OMA_LANE_OBJECT_URL', '')).rstrip('/')
    parsed = urlparse(location)
    try:
        if parsed.scheme == 'file':
            inbox = Path(unquote(parsed.path))
            inbox.mkdir(parents=True, exist_ok=True)
            destination = inbox / (digest + '.pack')
            if destination.resolve() != Path(path).resolve():
                with NamedTemporaryFile(dir=inbox, prefix='oma-upload-', delete=False) as out:
                    temporary = Path(out.name)
                    try:
                        with open(path, 'rb') as inp:
                            shutil.copyfileobj(inp, out, 1024 * 1024)
                        out.flush()
                        os.fsync(out.fileno())
                        os.replace(temporary, destination)
                    finally:
                        temporary.unlink(missing_ok=True)
        else:
            endpoint = os.environ.get('OMA_LANE_OBJECT_ENDPOINT', '')
            bucket = os.environ.get('OMA_LANE_OBJECT_BUCKET', '')
            prefix = os.environ.get('OMA_LANE_OBJECT_PREFIX', 'publisher-inbox').strip('/')
            authority = urlparse(endpoint)
            if (authority.scheme != 'https' or not authority.hostname or authority.username
                    or authority.password or authority.query or authority.fragment
                    or not re.fullmatch(r'[a-z0-9][a-z0-9.-]{1,62}', bucket)
                    or not re.fullmatch(r'[A-Za-z0-9_/-]{1,200}', prefix)
                    or '..' in prefix):
                raise Hold('lane upload is not configured')
            result = subprocess.run(
                ['aws', '--endpoint-url', endpoint, 's3', 'cp', str(path),
                 f's3://{bucket}/{prefix}/{digest}.pack', '--only-show-errors'],
                stdin=subprocess.DEVNULL, capture_output=True, timeout=turn_timeout(300, Path(path).stat().st_size),
                env={**os.environ, 'AWS_MAX_ATTEMPTS': '2', 'AWS_PAGER': ''})
            if result.returncode:
                raise Hold('lane upload unavailable')
        with NamedTemporaryFile(dir=Path(path).parent, prefix='oma-handoff-readback-tmp') as check:
            download(location + '/' + digest + '.pack', check.name, MAX_PACK_BYTES, digest,
                     seconds=turn_timeout(30, Path(path).stat().st_size))
    except Hold:
        raise
    except (OSError, subprocess.SubprocessError):
        raise Hold('lane upload unavailable') from None


def offer_pack(repo, lane, head, request_file):
    if not enabled() or lane not in ('batch', 'site'):
        return
    directory = os.environ.get('OMA_LANE_OBJECT_DIR')
    if not directory:
        raise Hold('lane object spool is not configured')
    request_file = Path(request_file)
    if request_file.stat().st_size > 4_000_000:
        raise Hold('offered request exceeds its bound')
    request = json.loads(request_file.read_text())
    objects = set()

    def add(oid):
        if not isinstance(oid, str) or not OID.fullmatch(oid):
            raise Hold('invalid offered object')
        objects.add(oid)
        if len(objects) > MAX_PACK_OBJECTS:
            raise Hold('offered object count exceeds its bound')

    for row in request['files']:
        add(row['blob'])
    if lane == 'batch':
        if not OID.fullmatch(str(head)) or not OID.fullmatch(str(request.get('checked_base', ''))):
            raise Hold('invalid offered batch history')
        # A partial clone may lack intermediate/skipped blobs. In that case hand
        # over only checked blobs and let the publisher's existing bounded named
        # head fetch obtain the history. Importing a commit/tree skeleton would
        # incorrectly make that fetch think the head was already complete.
        checked, incomplete = set(objects), False

        def history(oid):
            nonlocal incomplete
            if oid.startswith('?') and OID.fullmatch(oid[1:]):
                incomplete = True
            else:
                add(oid)

        _lines(repo, ['rev-list', '--objects', '--missing=print', '--no-object-names',
                      head, '^' + request['checked_base']], history)
        if incomplete:
            objects = checked
    if not objects:
        raise Hold('offered objects are empty')
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    with locked(directory / '.handoff.lock'):
        # Orphans are never admitted: the lock spans generation through request update.
        _clean_orphans(directory)
        total, count, _ = _inventory(directory, file_limit=MAX_SPOOL_FILES)
        if count + 4 > MAX_SPOOL_FILES or total >= MAX_SPOOL_BYTES:
            raise Hold('lane spool capacity reached')
        with NamedTemporaryFile(dir=directory, prefix='oma-handoff-pack-tmp', suffix='.tmp') as packed, \
                NamedTemporaryFile(dir=directory, prefix='oma-handoff-oids-tmp') as oids:
            oids.write(('\n'.join(sorted(objects)) + '\n').encode())
            oids.flush()
            oids.seek(0)
            seen = expanded = 0

            def present(line):
                nonlocal seen, expanded
                seen += 1
                if line.endswith(' missing') or seen > len(objects):
                    raise Hold('offered object is not locally available')
                expanded += int(line.split()[-1])

            _lines(repo, ['cat-file', '--batch-check=%(objectname) %(objecttype) %(objectsize)'], present, stdin=oids,
                   timeout=turn_timeout(180))
            if seen != len(objects):
                raise Hold('offered object is not locally available')
            oids.seek(0)
            size = 0
            limit = min(MAX_PACK_BYTES, MAX_SPOOL_BYTES - total - len(objects) * 73 - 4096)

            def save(chunk):
                nonlocal size
                size += len(chunk)
                if size > limit:
                    raise Hold('offered pack exceeds admission bounds')
                packed.write(chunk)

            _stream(repo, ['pack-objects', '--stdout', '--threads=1', '--window-memory=32m'],
                    save, stdin=oids, timeout=turn_timeout(300, expanded))
            packed.flush()
            validate_pack(repo, packed.name)
            with open(packed.name, 'rb') as handle:
                digest = hashlib.file_digest(handle, 'sha256').hexdigest()
            target = directory / (digest + '.pack')
            if not target.exists():
                os.link(packed.name, target)
            else:
                # A previously uploaded but corrupted digest is never re-offered.
                with target.open('rb') as handle:
                    if hashlib.file_digest(handle, 'sha256').hexdigest() != digest:
                        raise Hold('existing offered pack checksum mismatch')
            os.utime(target, None)
            upload_pack(target, digest)
            request['object_pack'] = digest
            with NamedTemporaryFile(dir=request_file.parent, mode='w', delete=False) as temporary:
                temporary_path = Path(temporary.name)
                try:
                    temporary.write(json.dumps(request) + '\n')
                    temporary.flush()
                    os.fsync(temporary.fileno())
                    os.replace(temporary_path, request_file)
                finally:
                    temporary_path.unlink(missing_ok=True)


def hydrate_packs(repo, rows):
    if not enabled():
        return
    digests = {row.get('landing', {}).get('object_pack') for row in rows} - {None}
    if any(not isinstance(value, str) or not DIGEST.fullmatch(value) for value in digests):
        raise Hold('invalid offered pack digest')
    gitdir = Path(repo) / '.git'
    with locked(gitdir / 'oma-handoff.lock'):
        _clean_orphans(gitdir)
        for digest in sorted(digests):
            marker = gitdir / ('oma-pack-' + digest)
            if marker.exists():
                with marker.open() as handle:
                    pack_id = handle.read(128).strip()
                if (OID.fullmatch(pack_id) and (gitdir / 'objects/pack' / ('pack-' + pack_id + '.pack')).is_file()
                        and (gitdir / 'objects/pack' / ('pack-' + pack_id + '.idx')).is_file()):
                    continue
            base = os.environ.get('OMA_LANE_OBJECT_URL') or os.environ.get('OMA_LANE_OBJECT_DIR', '')
            url = source(base).rstrip('/') + '/' + digest + '.pack'
            # Reserve a bounded download/index workspace before reading the pack.
            check_repo_capacity(repo, MAX_PACK_BYTES + MAX_PACK_OBJECTS * 32 + 4096, 2, 1)
            with NamedTemporaryFile(dir=gitdir, prefix='oma-handoff-download-tmp') as temporary:
                download(url, temporary.name, MAX_PACK_BYTES, digest, seconds=turn_timeout(30))
                pack_id, count = validate_pack(repo, temporary.name)
                target = gitdir / 'objects/pack' / ('pack-' + pack_id + '.pack')
                if not target.exists():
                    check_repo_capacity(repo, Path(temporary.name).stat().st_size + 4096 + count * 32, 2, 1)
                    with open(temporary.name, 'rb') as handle:
                        _stream(repo, ['index-pack', '--stdin'], lambda chunk: None, stdin=handle,
                                timeout=turn_timeout(180, Path(temporary.name).stat().st_size))
            marker.write_text(pack_id + '\n')


def prune_spool(protected_digests, *, complete=False, now=None, repo=None):
    """Retire only using a complete authoritative set of all pending offers.

    The grace covers producers between writing a pack and admitting their offer.
    Callers must not use a frontier, lane subset, or failed database read here.
    """
    if not enabled() or not complete:
        return 0
    protected = set(protected_digests)
    if any(not isinstance(value, str) or not DIGEST.fullmatch(value) for value in protected):
        raise Hold('invalid protected pack set')
    directory = os.environ.get('OMA_LANE_OBJECT_DIR')
    removed = 0
    now = time.time() if now is None else now
    if directory and Path(directory).is_dir():
        with locked(Path(directory) / '.handoff.lock'):
            for path in Path(directory).glob('*.pack'):
                if (DIGEST.fullmatch(path.stem) and path.stem not in protected
                        and now - path.stat().st_mtime > SPOOL_GRACE):
                    path.unlink()
                    removed += 1
                    if removed >= 256:
                        break
    if repo is not None:
        # These are hydration hints only; never delete repository objects here.
        for marker in (Path(repo) / '.git').glob('oma-pack-*'):
            if marker.name.removeprefix('oma-pack-') not in protected and now - marker.stat().st_mtime > SPOOL_GRACE:
                marker.unlink()
                removed += 1
                if removed >= 512:
                    break
    return removed
